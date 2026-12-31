import MM0.Elab.Proof
import MM0.Env.Verify

/-! Adding declarations to the environment, including those that come from lisp values. -/

namespace MM0

/-- Check a declaration and add it to the environment. Declarations that are named `_` are only
checked. Without notations, expressions are not shown in errors. -/
def addDecl (sp : Span) (d : Decl) (notations : Bool := true) : Elab Unit := do
  if let some r := (← getEnv).declConflict? d then throwE (r.toDiagnostic sp)
  let isAnon := d.name == "_"
  if (← getEnv).decls.contains d.name then return
  let pretty ← if notations then some <$> getPretty else pure none
  let r ← d.verify (← getEnv) pretty
  match r.error? with
  | none | some .unproved => pure ()
  | some e =>
    if let (.tooManyVars, false) := (e, isAnon) then report (.error sp tooManyBoundVars)
    else throwAt sp s!"{if isAnon then "" else s!"while adding {d.name}: "}{e}"
  unless isAnon do modifyEnv fun env => { env.insertDecl d with core := r.core }

namespace AddDecl

/-! ### Reading lisp values -/

/-- A theorem whose proof is the result of a lisp function that has not been called yet. -/
structure AwaitingProof where
  thm : Thm
  isPublic : Bool
  builder : Builder thm.arity
  /-- The local context to restore. -/
  outer : LocalContext
  /-- The nodes of the hypotheses. -/
  hyps : List Nat

variable (decl : FileSpan)

private def expectSort (e : Val) : Elab Atom := do
  let s ← expectAtom decl e
  return (← lookupSort (← spanOf decl e) s!"unknown sort '{s}'" s).name

private def syntaxError (msg : String) (e : Val) : Elab α := do throwOn decl e s!"{msg}: {← display e}"

/-- Add the dummy variables of a definition or proof to a local context. -/
private def addDummies (lc : LocalContext) (e : Val) : Elab LocalContext := do
  match ← e.unwrap with
  | .atomMap m => m.toList.foldlM (fun lc (x, s) => dummy lc x s) lc
  | v => (← v.elements).1.foldlM (init := lc) fun lc d => do
    let (x :: s :: _, _) ← d.elements | throwOn decl d "invalid dummy arguments"
    dummy lc (← expectAtom decl x) s
where
  dummy (lc : LocalContext) (x : Atom) (s : Val) : Elab LocalContext := do
    let s ← expectSort decl s
    return if x == "_" then lc else lc.addVar x { dummy := true, type := .bound s true }

private def dependencies (args : Args) (xs : Val) : Elab (List Atom) := do
  (← xs.elements).1.mapM fun v => do
    let x ← expectAtom decl v
    unless args.deps.vars.contains x do throwOn decl v s!"undeclared variable '{x}'"
    return x

/-- Convert a list of binders, and get the resulting local context. -/
private def binders (e : Val) : Elab (Args × LocalContext) :=
  withLocal {} do (← e.elements).1.foldlM binder .empty
where
  binder (args : Args) (bi : Val) : Elab Args := do
    let (x :: s :: rest, _) ← bi.elements | syntaxError decl "binder syntax error" bi
    let x' ← expectAtom decl x
    let name := if x' == "_" then none else some x'
    let s ← expectSort decl s
    let type ← match rest with
      | [] => pure (InferSort.bound s false)
      | ds :: _ => pure (.reg s (← dependencies decl args ds) false)
    let some args := args.push name type | throwAt decl.span tooManyBoundVars
    discard <| pushVar (← spanOf decl x) name { dummy := false, type }
    return args

private def visibility (ofModifiers? : Modifiers → Option α) (e : Val) : Elab α := do
  let mods : Modifiers ← match ← e.atom? with
    | some "pub" => pure {.pub}
    | some "abstract" => pure {.abstract}
    | some "local" => pure {.local}
    | _ => if ← e.isNil then pure ∅ else throwOn decl e s!"expected visibility, got {← display e}"
  let some vis := ofModifiers? mods | throwOn decl e "invalid modifiers for this keyword"
  return vis

/-- Get the name of a new declaration, and its position. -/
private def newName (kind : String) (x : Val) : Elab (FileSpan × Atom) := do
  let pos := (← x.pos?).getD decl
  let some x ← x.atom? | throwAt pos.span "expected an atom"
  if (← getEnv).decls.contains x then throwAt decl.span s!"duplicate {kind} declaration '{x}'"
  return (pos, x)

/-- Report an error in the value of a declaration, which is still added. -/
private def recover (x : Atom) (m : Elab α) : Elab (Option α) := do
  match ← tryE m with
  | .ok a => return some a
  | .error e => report (.error e.span s!"while adding {x}: {e.message}"); return none

/-! ### Terms -/

/-- Add a term or definition from the arguments of `add-term!`. -/
def addTerm (es : List Val) : Elab Unit := do
  let (x, args, ret, value) ← match es with
    | [x, args, ret] => pure (x, args, ret, none)
    | [x, args, ret, vis, ds, v] => pure (x, args, ret, some (← visibility decl DefAccess.ofModifiers? vis, ds, v))
    | _ => throwAt decl.span "expected 3 or 6 arguments"
  let (span, name) ← newName decl "term/def" x
  let (args, lc) ← binders decl args
  let (ret, deps) ← if (← ret.atom?).isSome then pure (← expectSort decl ret, 0) else do
    let (s :: ds :: _, _) ← ret.elements | syntaxError decl "syntax error" ret
    pure (← expectSort decl s, args.deps.of (← dependencies decl args ds))
  let kind : TermKind args.arity ← match value with
    | none => pure .term
    | some (access, ds, v) => .def access <$> recover name do
      let b ← Builder.new decl (← addDummies decl lc ds) args.ctx
      b.expr (← b.addExpr v)
  addDecl decl.span <| .term {
    name, span, full := decl.span, args := args.ctx, ret, deps := .ofNat _ deps, kind }

/-! ### Theorems -/

/-- Add a theorem, given a list of the dummy variables and the proof. -/
def finishThm (a : AwaitingProof) (pf : Val) : Elab Unit := do
  let lc ← getLocal
  setLocal a.outer
  let proof ← recover a.thm.name do
    let some [ds, p] ← pf.list? | throwOn decl pf "bad proof format, expected (ds proof)"
    let b ← a.builder.withContext decl (← addDummies decl lc ds)
    b.proof _ a.hyps (← b.addProof p)
  addDecl decl.span (.thm { a.thm with kind := .theorem a.isPublic proof })

/-- Add an axiom or theorem from the arguments of `add-thm!`. If the proof is a function, then return
it. In that case the local context is the one of the theorem, until `finishThm` is called. -/
def addThm (es : List Val) : Elab (Option (AwaitingProof × Val)) := do
  let (x, args, hyps, ret, pf) ← match es with
    | [x, args, hyps, ret] => pure (x, args, hyps, ret, none)
    | [x, args, hyps, ret, vis, pf] => pure (x, args, hyps, ret, some (← visibility decl Modifiers.isPublic? vis, pf))
    | _ => throwAt decl.span "expected 4 or 6 arguments"
  let (span, name) ← newName decl "axiom/theorem" x
  let (args, lc) ← binders decl args
  let inPublic := pf.all (·.1)
  let statement (e : Val) : Elab Val := do elabTerm (← spanOf decl e) inPublic e .provable
  let ((hyps, ret), lc) ← withLocal lc do
    let hyps ← (← hyps.elements).1.mapM fun h => do
      let (h :: type :: _, _) ← h.elements | syntaxError decl "syntax error" hyps
      let h ← expectAtom decl h
      return (if h == "_" then none else some h, ← statement type)
    return (hyps, ← statement ret)
  if let some e := (← finalizeVars true false)[0]? then throwE e
  let b ← Builder.new decl lc args.ctx
  let hypNodes ← hyps.mapM (b.addExpr ·.2)
  let retNode ← b.addExpr ret
  let r ← b.exprs
  let thm : Thm := {
    name, span, full := decl.span, args := args.ctx, heap := r.heap
    hyps := List.zipWith (fun (h, _) i => (h, r.node i)) hyps hypNodes
    ret := r.node retNode, kind := .axiom }
  let some (isPublic, pf) := pf | addDecl decl.span (.thm thm); return none
  unless (← getOptions).checkProofs do
    addDecl decl.span (.thm { thm with kind := .theorem isPublic none })
    return none
  let named := (hyps.zip hypNodes.zipIdx).filterMap fun ((h, type), e, i) => h.map fun h => (h, type, e, i)
  let hypNodes ← named.mapM fun (h, _, e, i) => b.addHyp h i e
  let awaiting : AwaitingProof := { thm, isPublic, builder := b, outer := ← getLocal, hyps := hypNodes }
  setLocal (named.foldl (fun lc (h, type, _) => lc.addProof h type (.atom h)) lc)
  if ← pf.isProc then
    setGoals [.annot decl (.goal ret)]
    return some (awaiting, pf)
  finishThm decl awaiting pf
  return none

end AddDecl

end MM0
