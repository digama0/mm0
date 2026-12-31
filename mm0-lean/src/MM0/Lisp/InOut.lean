import MM0.Lisp.Parser
import MM0.Elab.Proof

/-! The `output string` command, which evaluates a term to a string. -/

namespace MM0

open Std (HashMap)

namespace InOut

/-! ### The terms that make up strings -/

private def hasType (t : Term) (args : List Atom) (ret : Atom) : Bool :=
  t.ret == ret && t.deps == 0 && t.args.types == args.map (.reg · 0)

/-- The arguments of a definition that it concatenates, if it does nothing else. -/
private def flatten (heap : Vector (List Nat) n) : ExprNode n → Option (List Nat)
  | .ref i => some heap[i]
  | .app "s0" [] => some []
  | .app "s1" [e] => flatten heap e
  | .app "sadd" [e₁, e₂] => return (← flatten heap e₁) ++ (← flatten heap e₂)
  | _ => none

/-- Check that the terms that make up strings have the right types. -/
private def stringTerms (env : Env) : Except String (HashMap Atom StringTerm) := do
  for s in ["string", "hex", "char"] do
    unless env.sorts.contains s do throw s!"sort '{s}' not found"
  let digits := (List.finRange 16).map fun (n : Fin 16) => (s!"x{Nat.digitChar n}", [], "hex", StringTerm.digit n)
  let terms := [
    ("s0", [], "string", .empty), ("s1", ["char"], "string", .char),
    ("sadd", ["string", "string"], "string", .concat), ("ch", ["hex", "hex"], "char", .concat)] ++ digits
  for (x, args, ret, _) in terms do
    let some t := env.term? x | throw s!"term '{x}' not found"
    if t.isDef then throw s!"def '{x}' should be a term"
    unless hasType t args ret do
      throw s!"term '{x}' has incorrect type, expected: {String.join (args.map (· ++ " > "))}{ret}"
  let table := HashMap.ofList (terms.map fun (x, _, _, t) => (x, t))
  return if isCons then table.insert "scons" .concat else table
where
  /-- `scons` is optional, and has to be defined as the concatenation of its arguments. -/
  isCons : Bool := Option.isSome do
    let t ← env.term? "scons"
    let .def _ (some v) := t.kind | none
    let heap ← v.heap.evalM (.ofFn fun i => [i.val]) fun _ _ => flatten
    guard (hasType t ["char", "string"] "string" && (← flatten heap v.head) == [0, 1])

/-! ### Evaluation -/

/-- A part of a string, which can be half of a character. -/
private inductive Part where
  | hex (h : UInt8)
  | str (s : ByteArray)
  deriving Inhabited

private structure State where
  /-- The first half of a character that has not been finished. -/
  half : Option UInt8 := none
  out : ByteArray := .empty

private abbrev Output := StateT State (Except String)

private instance : Inhabited (Output α) := ⟨throw ""⟩

private def Part.write (p : Part) : Output Unit := modify fun st =>
  match p, st.half with
  | str s, _ => { st with out := st.out ++ s }
  | hex h, none => { st with half := h }
  | hex h, some hi => { half := none, out := st.out.push (hi <<< 4 ||| h) }

/-- Get the output of an action, instead of writing it. -/
private def part (m : Output Unit) : Except String Part := do
  let ((), st) ← m.run {}
  return st.half.elim (.str st.out) .hex

private partial def write (env : Env) (terms : HashMap Atom StringTerm) (heap : Vector Part n) :
    ExprNode n → Output Unit
  | .dummy .. => throw "Found dummy variable in string definition"
  | .ref i => heap[i].write
  | .app t es => match terms[t]?, env.term? t with
    | some (.digit h), _ => (Part.hex (.ofNat h)).write
    | some _, _ => es.forM (write env terms heap)
    | none, some { kind := .def _ (some v), .. } => do
      let args := (← es.mapM fun e => part (write env terms heap e)).toArray
      let heap ← v.heap.evalM (.ofFn (args[·]!)) fun _ _ heap e => part (write env terms heap e)
      write env terms heap v.head
    | _, _ => throw "Unknown definition"

private def _root_.MM0.OutputString.write (o : OutputString) (env : Env) (terms : HashMap Atom StringTerm) :
    Output Unit := do
  let heap ← o.heap.evalM #v[] fun _ _ heap e => part (InOut.write env terms heap e)
  o.exprs.forM (InOut.write env terms heap)

/-! ### Commands -/

/-- Get the terms for strings, which are only checked once. -/
private def getStringTerms (sp : Span) : Elab (HashMap Atom StringTerm) := do
  if let some ts ← (← read).strings.get then return ts
  let ts ← match stringTerms (← getEnv) with
    | .ok ts => pure ts
    | .error msg => throwAt sp msg
  (← read).strings.set ts
  return ts

/-- Convert strings to expressions, where each one comes with the position for errors. -/
private def elabStrings (span : FileSpan) (es : List (Elab (Span × Val))) : Elab OutputString := do
  let vals ← es.mapM fun m => do
    let (sp, v) ← m
    let s ← inferSort sp v
    if s != "string" then throwAt sp s!"type error: expected string, got {s}"
    return v
  let b ← Builder.new span (← getLocal) .nil
  let nodes ← vals.mapM b.addExpr
  let r ← b.exprs
  return { span, heap := r.heap, exprs := nodes.map r.node }

/-- Elaborate an output command, given a function to evaluate the arguments. -/
def elabOutput (eval : SExpr → Elab Val) (sp : Span) (kind : Name) (es : List SExpr) : Elab Unit := do
  if kind.text != "string" then throwAt kind.span "unsupported output kind"
  discard <| getStringTerms sp
  let o ← elabStrings (← fileSpan sp) <| es.map fun e =>
    return (sp, ← elabTerm e.span true (← eval e) (.reg "string"))
  modifyEnv fun env => { env with stmts := env.stmts.push (.output o) }

def elabInput (kind : Name) : Elab Unit := throwAt kind.span "unsupported input kind"

/-- Evaluate strings at compile time. -/
def evalString (span : FileSpan) (es : List Val) : Elab ByteArray := do
  let terms ← getStringTerms span.span
  let o ← elabStrings span <| es.map fun e => do
    let sp ← spanOf span e
    return (sp, ← elabTerm sp false e (.reg "string"))
  match (o.write (← getEnv) terms).run {} with
  | .ok ((), st) => return st.out
  | .error msg => throwAt span.span msg

/-- Get the result of all of the output commands, or an error and what was written before it. -/
def runOutput (env : Env) : ByteArray × Option (FileSpan × String) := Id.run do
  let mut st : State := {}
  for s in env.stmts do
    if let .output o := s then
      match (do (o.write env (← stringTerms env)).run st) with
      | .ok ((), st') => st := st'
      | .error msg => return (st.out, some (o.span, msg))
  return (st.out, none)

end InOut

end MM0
