import MM0.Mmc.Check
import MM0.Mmc.Parser
import MM0.Mmc.Prove

/-! The compiler object, which is a procedure that is called with the name of a command. -/

namespace MM0.Mmc

/-- Fail if a name cannot be used for a new item. -/
private def checkName (p : Program n) (x : Atom) (sp : FileSpan) : Elab Unit := do
  if isPrimitive x then Parser.fail sp "this name is reserved for a primitive operator"
  if let some (prev, _) := p.find? x then
    throwE (.error sp.span "an item by this name has already been declared"
      (related := [(prev, "previously declared here")]))

/-- Parse and check an item, and add it to a program. -/
private def add (st : State) (full : FileSpan) (raw : Parser.RawItem) : Elab State := do
  let p := st.program
  let names ← match raw with
    | .proc _ _ x sp .. => pure [(x, sp)]
    | .decl _ _ lhs _ => Parser.patternNames full lhs
    | .type _ _ header _ => pure [← Parser.typeName full header]
  for (x, sp) in names do checkName p x sp
  /- Procedures and constants can be used after an error, and also inside of themselves -/
  let declare (isConst : Bool) := names.foldl (fun p (x, sp) => p.item x sp (.failed isConst)) p
  let declared := match raw with
    | .proc .. => declare false
    | .decl isConst .. => declare isConst
    | .type .. => p
  let some item ← reporting none (some <$> Parser.item declared full raw) | return { st with program := declared }
  let (item, ok, code) ← Check.run declared (Check.item full.span item)
  let hasErrors := st.hasErrors || !ok
  let name := (names.head?.map (·.1)).getD "_"
  return match item with
    | .inl sig => { program := p.proc full { name, sig, code }, hasErrors }
    | .inr item => { program := p.item name full item, hasErrors }

variable (sp : Span)

/-- Add lists of items to a program. The items with errors are skipped, after reporting the errors. -/
private def addItems (st : State) (vs : List Val) : Elab State := do
  if vs.isEmpty then return st
  let base ← fileSpan sp
  let mut st := { st with finished := none }
  for v in vs do
    for group in (← v.elements).1 do
      for raw in ← reporting [] (Parser.items base false group) do
        st ← reporting st do
          let (full, raw) ← raw
          add st full raw
  return st

/-- Finish a program, unless that has already been done. The new state starts with an empty program. -/
private def finish (state : IO.Ref State) : Elab (Array Routine × List Routine) := do
  let st ← state.get
  let program ← match st.finished with
    | some p => pure p
    | none =>
      if st.hasErrors then throwAt sp "Compilation failed due to previous errors"
      pure ⟨_, st.program⟩
  state.set { program := .nil, finished := some program }
  match link program.2 with
  | .ok routines => return routines
  | .error msg => throwAt sp msg

/-- Call the compiler. -/
def call (state : IO.Ref State) (args : List Val) : Elab Val := do
  let add (vs : List Val) : Elab Unit := do state.set (← addItems sp (← state.get) vs)
  let cmd :: args := args | throwAt sp "expected at least 1 argument"
  match ← cmd.atom? with
  | some "+" => add args; return .undef
  | some "->string" =>
    add args
    let (routines, _) ← finish sp state
    return .string (elf (routines.iter.flatMap (·.bytes.iter)).toList)
  | some "finish" =>
    let some name ← (args.head?.getD .undef).atom? | throwAt sp "mmc-finish: syntax error"
    add args.tail
    let (routines, verified) ← finish sp state
    declare sp name routines verified
    return .undef
  | _ => throwAt sp s!"mmc-compiler: unknown subcommand '{← display cmd}'"

end MM0.Mmc
