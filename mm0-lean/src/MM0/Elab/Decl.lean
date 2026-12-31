import MM0.Elab.AddDecl
import MM0.Lisp.Eval

/-! Elaborating term, definition, axiom and theorem statements. -/

namespace MM0

open Std (HashMap)

namespace ElabDecl

/-- The statement that is being elaborated. -/
private structure Ctx where
  stmt : DeclStmt
  full : Span
  doc : Option String
  mm0Mode : Bool
  /-- Was there an error, so that the declaration cannot be added? -/
  failed : IO.Ref Bool

/-- A hypothesis, and the binder that it comes from. -/
private structure Hyp where
  binder : Binder
  name : Option Atom
  type : Val

namespace Ctx

variable (c : Ctx)

/-- The position of the name. -/
private def span : Span := c.stmt.name.span

/-- Can this be used by the corresponding MM0 file? -/
private def isPublic : Bool := !c.mm0Mode && match c.stmt.kind with
  | .def access => access == .public
  | .theorem isPublic => isPublic
  | _ => true

/-- Report an error, and do not add the declaration. -/
private def fail (e : Diagnostic) : Elab Unit := do
  c.failed.set true
  report e

/-! ### Binders -/

private def strictSort (s : Atom) : String := s!"strict sort '{s}' does not admit bound variables"

private def depType (kind : LocalKind) (ty : DepType) : Elab LocalVar := do
  let sort := ty.sort.text
  discard <| lookupSort ty.sort.span "sort not found" sort
  if kind.isBound then
    if let d :: ds := ty.deps then
      c.fail (.error (d.span.to (ds.getLastD d).span) "dependencies not allowed in curly binders or dummy variables")
    return { dummy := kind == .dummy, type := .bound sort false }
  ty.deps.forM fun ⟨sp, y⟩ => do
    let v := ((← getLocal).vars[y]?).getD (.undeclared sp)
    match v.type, v.dummy with
    | .unknown src _ _ cs, _ => modifyLocal (·.addVar y { v with type := .unknown src true false cs })
    | .reg .., _ => c.fail (.error sp "regular variables cannot depend on other regular variables")
    | _, true => c.fail (.error sp "regular variables cannot depend on dummy variables")
    | _, false => pure ()
  return { dummy := false, type := .reg sort (ty.deps.map (·.text)) false }

/-- Elaborate a statement in a provable sort. -/
private def formula (f : Formula) : Elab Val := do elabTerm f c.isPublic (← evalFormula f) .provable

private def addVar (bi : Binder) (x : Option Atom) (v : LocalVar) : Elab Unit := do
  let sp := bi.nameSpan
  let env ← getEnv
  if let .bound s _ := v.type then
    if env.sortIs s .strict then c.fail (.error sp (strictSort s))
    else if v.dummy && env.sortIs s .free then
      c.fail (.error sp s!"free sort '{s}' does not admit dummy variables")
  if ← pushVar sp x v then c.fail (.error sp "variable occurs twice in binder list")

/-- Elaborate a binder. Variables are added to the context, and hypotheses are returned. -/
private def binder (bi : Binder) : Elab (Option Hyp) := do
  let name := if bi.kind == .anon then none else bi.name.map (·.text)
  match bi.type with
  | some (.formula f) => return some { binder := bi, name, type := ← c.formula f }
  | some (.dep ty) => c.addVar bi name (← c.depType bi.kind ty)
  | none =>
    let sp := bi.nameSpan
    let dummy := bi.kind == .dummy
    warnMM0 sp "variable missing sort"
    let r ← newMVar .unknown (some (← fileSpan sp))
    c.addVar bi name { dummy, type := .unknown sp bi.kind.isBound dummy { unknown := r.ref? } }
  return none

/-- Elaborate all binders, where the declaration is not added if there is an error. -/
private def binders : Elab (List Hyp) :=
  c.stmt.binders.filterMapM fun bi => do
    match ← tryE (c.binder bi) with
    | .ok h => return h
    | .error e => c.fail e; return none

/-- Get the types of the arguments, once all types are known. -/
private def elabArgs : Elab Args := do
  let lc ← getLocal
  let env ← getEnv
  lc.args.foldlM (init := .empty) fun args a => do
    let (sp, x, type) := match a with
      | .named sp x => (sp, some x, (lc.vars[x]?).map (·.type))
      | .anon sp type => (sp, none, some type)
    let some type := type | throwAt sp "variable not found"
    let some args := args.push x type | throwAt sp tooManyBoundVars
    if let .bound s _ := type then if env.sortIs s .strict then throwAt sp (strictSort s)
    return args

/-! ### Terms and definitions -/

/-- The type of a term, with the position of the sort. -/
private structure Ret where
  span : Span
  sort : Atom
  deps : List Atom

private def ret? : Elab (Option Ret) := do
  match c.stmt.type with
  | none => warnMM0 c.span "return type required"; return none
  | some (.formula f) => throwAt f "sort expected"
  | some (.dep ty) =>
    discard <| c.depType .anon ty
    let ⟨span, sort⟩ := ty.sort
    if (← getEnv).sortIs sort .pure then
      c.fail (.error span s!"pure sort '{sort}' cannot have term constructors")
    return some { span, sort, deps := ty.deps.map (·.text) }

/-- Elaborate the value of a definition, and check it against the type. The result has the sort and
the dependencies of the definition. -/
private def elabValue (args : Args) (ret : Option Ret) (sp : Span) (v : Val) :
    Elab (Atom × Deps × Expr args.arity) := do
  let sort ← inferSort sp v
  let lc ← getLocal
  let some vars := args.deps.pushDummies lc | throwAt sp tooManyBoundVars
  let deps ← vars.ofExpr (← getEnv) v
  let b ← Builder.new (← fileSpan sp) lc args.ctx
  let e ← b.expr (← b.addExpr v)
  /- The bound variables in a set that have some property. -/
  let names (ds : Deps) (p : LocalVar → Bool) : List Atom :=
    ((sortedEntries vars.vars).filter fun (x, d) =>
      d.meets ds && lc.vars[x]?.any fun v => v.type.isBound && p v).map (·.1)
  let braces (xs : List Atom) : String := s!"\{{", ".intercalate xs}}"
  match ret with
  | none =>
    let dummies := names deps (·.dummy)
    unless dummies.isEmpty do throwAt sp s!"dummy variables {braces dummies} are unbound"
    return (sort, deps, e)
  | some ret =>
    if sort != ret.sort then throwAt ret.span s!"type error: expected {sort}, got {ret.sort}"
    let allowed := vars.of ret.deps
    let missing := deps.minus allowed
    if missing != 0 then
      throwAt ret.span s!"variables {braces (names missing fun _ => true)} missing from dependencies"
    return (sort, allowed, e)

/-- Elaborate a term, or a definition if it has an access modifier. -/
private def term (access? : Option DefAccess) (hyps : List Hyp) : Elab Unit := do
  let d := c.stmt
  for h in hyps do c.fail (.error h.binder.span "term/def declarations have no hypotheses")
  let ret ← c.ret?
  match d.value with
  | some v => if access?.isNone then c.fail (.error v.span "term declarations have no definition")
  | none => if access?.isSome && !c.mm0Mode then report (.warning c.span "def declaration missing value")
  let val ← d.value.bindM fun e => reporting none do
    unless e.kind matches .formula _ do warnMM0 e.span "expected formula"
    let v ← evalLisp e
    return some (e.span, ← elabTerm e.span c.isPublic v (ret.elim .unknown (.reg ·.sort)))
  (← finalizeVars true val.isSome).forM c.fail
  if ← c.failed.get then return
  let args ← elabArgs
  let (ret, deps, value) ← match val, ret with
    | some (sp, v), ret =>
      let (sort, deps, e) ← elabValue args ret sp v
      pure (sort, deps, some e)
    | none, some ret => pure (ret.sort, args.deps.of ret.deps, none)
    | none, none => throwAt c.full "expected type or value"
  addDecl c.span <| .term {
    name := d.name.text, span := ← fileSpan c.span, full := c.full, doc := c.doc
    args := args.ctx, ret, deps := .ofNat _ deps, kind := access?.elim .term (.def · value) }

/-! ### Axioms and theorems -/

/-- Elaborate a proof, given the numbers of the statements of the hypotheses. -/
private def proof (b : Builder n) (hyps : List (Hyp × Nat)) (k : Nat) (ret : Val) (e : SExpr) :
    Elab (Option (Proof n k)) := do
  let checkUnused := (← getOptions).unusedVars
  let hyps ← hyps.zipIdx.filterMapM fun ((h, type), i) => h.name.mapM fun x => do
    let node ← b.addHyp x i type
    modifyLocal (·.addProof x h.type (.atom x))
    return (h.binder.span, checkUnused && !x.startsWith "_", node)
  let goal := (← newRef (.annot (← fileSpan e.span) (.goal ret))).val
  modifyLocal ({ · with goals := #[goal] })
  evalProof e
  let decl ← fileSpan c.span
  let goals ← takeGoals
  for g in goals do report (.error (← spanOf decl g) (← prettyGoal g))
  unless goals.isEmpty do return none
  let b ← b.withContext decl (← getLocal)
  let p ← b.addProof goal
  for (sp, checkUnused, node) in hyps do
    if checkUnused && !(← b.isShared node) then report (.warning sp "Unused hypothesis")
  b.proof k (hyps.map (·.2.2)) p

/-- Elaborate a theorem that is public or not, or an axiom. -/
private def thm (isPublic? : Option Bool) (hyps : List Hyp) : Elab Unit := do
  let d := c.stmt
  let isAxiom := isPublic?.isNone
  if d.value.isNone then
    for bi in d.binders do
      if bi.kind == .dummy then report (.warning bi.nameSpan "useless dummy variable")
  let ret ← match d.type with
    | none => throwAt c.full "return type required"
    | some (.dep ty) => throwAt ty.sort.span "expression expected"
    | some (.formula f) => c.formula f
  match d.value with
  | some v =>
    if isAxiom then c.fail (.error v.span "axiom declarations have no definition")
    else warnMM0 v.span "theorems should not have proofs"
  | none => unless isAxiom || c.mm0Mode do report (.warning c.span "theorem declaration missing value")
  (← finalizeVars false true).forM c.fail
  if ← c.failed.get then return
  let args ← elabArgs
  let span ← fileSpan c.span
  let lc ← getLocal
  let b ← Builder.new span lc args.ctx
  let hypNodes ← hyps.mapM fun h => do
    if h.name.any lc.vars.contains then throwAt h.binder.span "hypothesis shadows local variable"
    b.addExpr h.type
  let retNode ← b.addExpr ret
  let r ← b.exprs
  let thm : Thm := {
    name := d.name.text, span, full := c.full, doc := c.doc, args := args.ctx, heap := r.heap
    hyps := List.zipWith (fun h i => (h.name, r.node i)) hyps hypNodes
    ret := r.node retNode, kind := .axiom }
  let proof ← match d.value with
    | some e =>
      if (← getOptions).checkProofs then reporting none (c.proof b (hyps.zip hypNodes) _ ret e) else pure none
    | none => pure none
  addDecl c.span (.thm { thm with kind := isPublic?.elim .axiom (.theorem · proof) })

end Ctx

end ElabDecl

/-- Elaborate a declaration, given the position of the statement and the documentation. -/
def elabDecl (full : Span) (stmt : DeclStmt) (doc : Option String) : Elab Unit := do
  let c : ElabDecl.Ctx := { stmt, full, doc, mm0Mode := (← read).mm0Mode, failed := ← IO.mkRef false }
  if stmt.kind.modifier?.isSome then warnMM0 c.span "decl modifiers not allowed"
  setLocal {}
  let hyps ← c.binders
  if stmt.name.text == "_" then warnMM0 c.span "declaration name required"
  match stmt.kind with
  | .term => c.term none hyps
  | .def access => c.term access hyps
  | .axiom => c.thm none hyps
  | .theorem isPublic => c.thm isPublic hyps
  setLocal {}

end MM0
