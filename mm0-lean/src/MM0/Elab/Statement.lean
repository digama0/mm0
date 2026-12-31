import MM0.Elab.Decl
import MM0.Elab.Notation
import MM0.Elab.Import

/-! Elaborating files, one statement at a time. -/

namespace MM0

/-- The result of elaborating an imported file. -/
inductive ImportResult where
  | imported (env : Env)
  /-- The files that import each other, with the last one first. -/
  | cycle (files : List FileRef)
  deriving Inhabited

/-- A file that is being elaborated, and an action that waits until it is finished. -/
structure Loading where
  file : FileRef
  wait : BaseIO ImportResult

namespace Elaborator

private def importFile (sp : Span) (l : Loading) : Elab (Option (List FileRef)) := do
  resetTimeout
  match ← l.wait with
  | .imported env => importEnv sp env; return none
  | .cycle files =>
    report (.error sp s!"import cycle: {" -> ".intercalate ((l.file :: files).map (·.name))}")
    return some files

/-- The name of a declaration, which is given to `annotate`. -/
private partial def stmtName (s : Stmt) : Val :=
  match s.kind with
  | .annot _ s => stmtName s
  | .decl { name, .. } | .sort name _ => .atom name.text
  | _ => .bool false

/-- Elaborate a statement, with the documentation that was before it. -/
private partial def stmt (s : Stmt) (full : Span := s.span) (doc : String := "") : Elab Unit := do
  let doc? := if doc.isEmpty then none else some doc
  resetTimeout
  match s.kind with
  | .sort x mods =>
    let s := { name := x.text, span := ← fileSpan x.span, full, doc := doc?, mods }
    if let some r := (← getEnv).sortConflict? s then throwE (r.toDiagnostic x.span)
    modifyEnv (·.declareSort s)
  | .decl d => elabDecl full d doc?
  | .delimiter ls rs => modifyParser (·.addDelimiters ls rs)
  | .simpleNota n => elabSimpleNota n
  | .coercion x source target => elabCoercion x source target
  | .notation n => elabGenNota n
  | .output kind es => InOut.elabOutput evalLisp full kind es
  | .input kind _ => InOut.elabInput kind
  | .import .. => return
  | .do es =>
    warnMM0 full "do blocks not allowed"
    for e in es, i in 0...* do
      let v ← evalLisp e (isGlobal := true) (doc := if i == 0 then doc else "")
      if ← v.isDef then report (.info e.span (← display v))
  | .annot e s =>
    warnMM0 e.span "annotations not allowed"
    let v ← evalLisp e
    stmt s full doc
    let some f ← getGlobal "annotate" | throwAt e.span "define 'annotate' before using annotations"
    discard <| callFunction e.span f [v, stmtName s]
  | .doc text s => stmt s s.span (if doc.isEmpty then text else s!"{doc}\n{text}")

end Elaborator

/-- Elaborate a file, given a function that starts to elaborate the file at a path. The result has the
errors in the order that they were found, the environment, and the first import cycle. -/
def elaborate (ctx : Context) (load : ByteArray → IO Loading) (ast : AST) :
    BaseIO (Array Diagnostic × ImportResult) := do
  let m : Elab (Option (List FileRef)) := do
    -- All imports are started before waiting for the first one
    let mut loading : Std.HashMap Span Loading := ∅
    for s in ast.stmts.iter.flatMap (·.nested.iter) do
      if let .import sp path := s.kind then
        match ← (load path).toBaseIO with
        | .ok l => loading := loading.insert sp l
        | .error e => report (.error sp (toString e))
    let mut cycle := none
    for s in ast.stmts do
      -- The language server stops when the file has changed, and does not use the result
      if ← IO.checkCanceled then return cycle
      match s.kind with
      | .import sp _ => if let some l := loading[sp]? then cycle := cycle <|> (← Elaborator.importFile sp l)
      | _ => reporting () (Elaborator.stmt s)
    return cycle
  let cycle := match ← (m ctx).toBaseIO with
    | .ok cycle => cycle
    | .error _ => none
  return (← ctx.errors.get, cycle.elim (.imported (← ctx.env.get)) .cycle)

end MM0
