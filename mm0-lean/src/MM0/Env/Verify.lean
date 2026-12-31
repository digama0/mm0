import MM0.Env.Check

/-! Checking proofs, and whole declarations before they are added to the environment.

The proof checker returns a proof in the core language: if it accepts a theorem, then `Core.Proves` holds
for the statement. These proofs only exist while Lean checks this file, and not in the compiled program. -/

namespace MM0

open Std (HashMap)
open Core (Conv ConvArgs Ctx Provable Proves BVar RVar DummySort)

namespace Verify

/-! ### Printing expressions -/

mutual

/-- An expression as a lisp value, given the names of the variables with the last one first. -/
private def exprToLisp (names : Array Atom) {Γ : Ctx sorts b} {s : SortDecl} : CExpr Γ s → Val
  | .bvar x => .atom (names[x.index]?.getD "_")
  | .rvar x => .atom (names[x.index]?.getD "_")
  | .app t es => .list (.atom t.name :: argsToLisp names es [])

private def argsToLisp (names : Array Atom) {Γ : Ctx sorts b} {k : Nat} {Δ : Ctx sorts k} :
    CArgs Γ Δ → List Val → List Val
  | .nil, acc => acc
  | .bound es x, acc => argsToLisp names es (.atom (names[x.index]?.getD "_") :: acc)
  | .reg es e, acc => argsToLisp names es (exprToLisp names e :: acc)

end

/-! ### Instances of formulas -/

/-- If an expression is the result of a substitution in a formula, then return it as a formula. -/
private def instance? {Γ : Ctx sorts b} {Δ : Ctx sorts k} (σ : CArgs Γ Δ) (A : CFormula Δ)
    {s : SortDecl} (e : CExpr Γ s) : Option { B : CFormula Γ // B = A.subst σ } :=
  if hs : s = A.sort.sort then
    match A.expr.isSubst σ (hs ▸ e) with
    | isTrue h => some ⟨⟨A.sort, hs ▸ e⟩, by rw [Core.Formula.subst, h]⟩
    | isFalse _ => none
  else none

private def isInstance? {Γ : Ctx sorts b} {Δ : Ctx sorts k} (σ : CArgs Γ Δ) (A : CFormula Δ) (B : CFormula Γ) :
    Option (PLift (B = A.subst σ)) :=
  if hs : B.sort.sort = A.sort.sort then
    match A.expr.isSubst σ (hs ▸ B.expr) with
    | isTrue h => some ⟨by
      obtain ⟨⟨_, _⟩, _⟩ := A
      obtain ⟨⟨_, _⟩, _⟩ := B
      cases hs; rw [Core.Formula.subst, h]⟩
    | isFalse _ => none
  else none

private instance decAvoids {Γ : Ctx sorts b} (vars : Core.VarSet Γ) {k : Nat} {Δ : Ctx sorts k} :
    (es : CArgs Γ Δ) → (ds : Core.VarSet Δ) → Decidable (es.Avoids vars ds)
  | .nil, _ => .isTrue trivial
  | .bound es _, ds => have := decAvoids vars es ds.initBound; inferInstanceAs (Decidable (_ ∧ _))
  | .reg es _, ds => decAvoids vars es ds.initReg

/-! ### Unfolding definitions -/

section

variable {Γ : Ctx sorts b} {Δ : Ctx sorts k}

/-- A variable of a definition, unless it is a dummy variable. -/
private def argBVar? : (ds : List (DummySort sorts)) → BVar (Δ.dummies ds) s → Option (BVar Δ s)
  | [], x => some x
  | _ :: _, .last => none
  | _ :: ds, .bound x => argBVar? ds x

private def argRVar : (ds : List (DummySort sorts)) → RVar (Δ.dummies ds) s → RVar Δ s
  | [], x => x
  | _ :: ds, .bound x => argRVar ds x

/-- The variables that are used for the dummy variables of a definition, as far as they are known. -/
private abbrev DummyValues (Γ : Ctx sorts b) := Array (Option ((s : SortDecl) × BVar Γ s))

/-- The number of times that a variable is used. -/
private def countVar (i : Nat) {b : Nat} {Γ : Ctx sorts b} {s : SortDecl} (e : CExpr Γ s) : Nat :=
  go e
where
  go {s : SortDecl} : CExpr Γ s → Nat
    | .bvar x => if x.index == i then 1 else 0
    | .rvar _ => 0
    | .app _ es => goArgs es
  goArgs {k : Nat} {Δ : Ctx sorts k} : CArgs Γ Δ → Nat
    | .nil => 0
    | .bound es x => goArgs es + if x.index == i then 1 else 0
    | .reg es e => goArgs es + go e

/-- The dummy variables of a definition are not in the declaration that is being unfolded, so they have to
be found by comparing the value of the definition with the result of unfolding it. The result is false if
they are different. -/
private structure Unfolding (Γ : Ctx sorts b) (Δ : Ctx sorts k) where
  name : Atom
  ds : List (DummySort sorts)
  args : TypedArgs Γ Δ
  /-- How often is a dummy variable used? -/
  uses : Nat → Nat

namespace Unfolding

variable (u : Unfolding Γ Δ)

private def dummy (i : Nat) (x : BVar Γ s) : StateT (DummyValues Γ) M Bool := do
  let values ← get
  if let some (some ⟨t, y⟩) := values[i]? then
    return if h : t = s then h ▸ y == x else false
  let used := (values.toList.zipIdx).any fun
    -- `mm0-rs` does not notice this if the other dummy variable is only used once
    | (some ⟨_, y⟩, j) => y.index == x.index && u.uses j > 1
    | _ => false
  if used || !decide (u.args.vars.Disjoint x.vars) then
    throw (.other s!"at {u.name}: Disjoint variable violation when applying theorem")
  modify (·.setIfInBounds i (some ⟨s, x⟩))
  return true

mutual

private def expr {s : SortDecl} : CExpr (Δ.dummies u.ds) s → CExpr Γ s → StateT (DummyValues Γ) M Bool
  | .bvar x, p => match argBVar? u.ds x with
    | some y => return p == .bvar (u.args.args.bvar y)
    | none => match p with
      | .bvar y => u.dummy x.index y
      | _ => return false
  | .rvar x, p => return p == u.args.args.rvar (argRVar u.ds x)
  | .app t es, p => match p.app? with
    | some ⟨t', fs, _, _⟩ => if h : t' = t then exprs es (h ▸ fs) else return false
    | none => return false

private def exprs {l : Nat} {Θ : Ctx sorts l} : CArgs (Δ.dummies u.ds) Θ → CArgs Γ Θ →
    StateT (DummyValues Γ) M Bool
  | .nil, .nil => return true
  | .bound es x, .bound fs y => do
    if !(← exprs es fs) then return false
    match argBVar? u.ds x with
    | some z => return u.args.args.bvar z == y
    | none => u.dummy x.index y
  | .reg es e, .reg fs f => do
    if !(← exprs es fs) then return false
    expr e f

end

/-- Add the values of dummy variables to the arguments, if they are different from everything else. -/
private def addDummies (es : TypedArgs Γ Δ) : (ds : List (DummySort sorts)) → List (Option ((s : SortDecl) × BVar Γ s)) →
    Option { fs : TypedArgs Γ (Δ.dummies ds) // fs.args.init (T := signature) ds = es.args ∧ fs.args.Fresh (T := signature) ds }
  | [], _ => some ⟨es, rfl, trivial⟩
  | s :: ds, some ⟨t, x⟩ :: vs => do
    let ⟨fs, h, fresh⟩ ← addDummies es ds vs
    if hs : t = s.sort then
      let x : BVar Γ s.sort := hs ▸ x
      if hx : fs.vars.Disjoint x.vars then
        some ⟨fs.bound (s := s.toBoundSort) x, h, fs.vars_eq ▸ hx, fresh⟩
      else none
    else none
  | _ :: _, _ => none

end Unfolding

/-- Something that is only known in strict mode. MM0 does not allow the same variable for two dummy
variables, but `mm0-rs` sometimes does. If that happens in strict mode, then the proof is checked again
without it, to find the errors in the rest of the proof. -/
private abbrev If (strict : Bool) (p : Prop) := PLift (strict = true → p)

private def unproved {strict : Bool} : M (If strict p) :=
  match strict with
  | true => throw .unproved
  | false => return ⟨nofun⟩

/-- Check that `t es` unfolds to `e`. The result is empty if it does not. -/
private def unfold {E : Core.Theory signature} (strict : Bool) (t : TermDecl) (d : Core.Def signature t.type) (isDef : E.hasDef t d)
    (es : TypedArgs Γ t.type.args) (e : CExpr Γ t.type.ret.sort) :
    M (Option (If strict (Conv E (.app (T := signature) t es.args) e))) := do
  let u : Unfolding Γ t.type.args := { name := t.name, ds := d.dummies, args := es, uses := (countVar · d.value) }
  let (ok, values) ← (Unfolding.expr u d.value e).run (.replicate d.dummies.length none)
  if !ok then return none
  let some ⟨fs, h, fresh⟩ := Unfolding.addDummies es d.dummies values.toList | some <$> unproved
  let .isTrue eq := d.value.isSubst fs.args e | some <$> unproved
  return some ⟨fun _ => by
    have := Conv.unfold (E := E) d isDef fs.args fresh
    rwa [h, eq] at this⟩

end

/-! ### Proofs -/

/-- What does not change while a proof is being checked. -/
private structure ProofContext where
  env : Env
  strict : Bool
  /-- How to show expressions in errors, if there is a source file with notations. -/
  pretty? : Option Pretty
  type : Core.ThmType signature
  dummies : Dummies type.args
  /-- The names of the variables, with the last one first. -/
  names : Array Atom

/-- While the arguments of a theorem are being checked, the state is the name of the theorem. -/
private abbrev ProofM := StateRefT (Option Atom) M

private instance : Inhabited (ProofM α) := ⟨throw .unproved⟩

private def fail (msg : String) : ProofM α := throw (.other msg)

namespace ProofContext

variable (cx : ProofContext)

/-- The arguments and the dummy variables. -/
private abbrev Γ := cx.type.args.dummies cx.dummies.list

/-- What can be used in the proof. -/
private abbrev E := cx.env.core.theory

/-- The hypotheses. -/
private abbrev H := cx.type.hyps.map (·.subst (Core.Args.weaken (T := signature) cx.dummies.list))

/-- What an element of the heap of a proof is. -/
private inductive Element (h : Nat) where
  | expr (e : TypedExpr cx.Γ)
  /-- A formula with a proof. -/
  | proof (A : CFormula cx.Γ) (proof : If cx.strict (Provable cx.E cx.H A))
  /-- A conversion, which is checked when it is used. -/
  | conv {k : Nat} (c : ProofNode h k)

private instance : Inhabited (cx.Element h) := ⟨.conv (k := 1) (.ref 0)⟩

private def toLisp {s : SortDecl} (e : CExpr cx.Γ s) : Val := exprToLisp cx.names e

/-- Get the type of an expression without reporting errors. -/
private partial def typed? (els : Vector (cx.Element h) k) : ProofNode h k → Option (TypedExpr cx.Γ)
  | .ref i => match els[i] with | .expr e => some e | _ => none
  | .dummy x _ => cx.dummies.vars[x]?
  | .term t es => do
    let ⟨t, _⟩ ← cx.env.core.term? t
    guard (es.length == t.type.args.size)
    return .app t (← TypedArgs.build (m := Option) (typed? els) (fun _ _ => none) _ es.reverse)
  | _ => none

/-! ### Conversions -/

private def wrongConv (t : Option Atom) {s s' : SortDecl} (lhs : CExpr cx.Γ s) (rhs : CExpr cx.Γ s') :
    ProofM α := do
  let sides ← cx.pretty?.mapM fun p => do
    return s!": expected\n{← p.formulaText (cx.toLisp lhs)}\n  =\n{← p.formulaText (cx.toLisp rhs)}"
  fail s!"{t.elim "" (s!"at {·}: ")}Conv proved the wrong thing{sides.getD ""}"

/-- The message when a subproof, or the conclusion if there is no number, is something else. -/
private def wrongProof (t : Atom) (i : Option Nat) : String :=
  s!"at {t}: Subproof {i.elim "None" (s!"Some({·})")} failed to prove what it should"

mutual

/-- Check that a conversion proves that two expressions are equal. -/
private partial def checkConv (els : Vector (cx.Element h) k) (c : ProofNode h k) {s : SortDecl}
    (lhs rhs : CExpr cx.Γ s) : ProofM (If cx.strict (Conv cx.E lhs rhs)) := do
  match c with
  | .ref i => match els[i] with
    | .conv (k := j) c => if hj : j ≤ k then checkConv els (c.lift hj) lhs rhs else fail badStructure
    | _ => fail "Expected conv, got expr or proof"
  | .refl e =>
    let some e := cx.typed? els e | cx.wrongConv none lhs rhs
    let .isTrue hs := decEq e.sort s | cx.wrongConv none lhs rhs
    let e : CExpr cx.Γ s := hs ▸ e.expr
    let (.isTrue h, .isTrue h') := (decEq e lhs, decEq e rhs) | cx.wrongConv none lhs rhs
    return ⟨fun _ => h ▸ h' ▸ .refl⟩
  | .symm c =>
    let ⟨h⟩ ← checkConv els c rhs lhs
    return ⟨fun s => .symm (h s)⟩
  | .cong t cs =>
    let (some ⟨t1, ls, h1, e1⟩, some ⟨t2, rs, h2, e2⟩) := (lhs.app?, rhs.app?) | cx.wrongConv t lhs rhs
    unless t == t1.name do cx.wrongConv t lhs rhs
    let .isTrue ht := decEq t1 t2 | cx.wrongConv t lhs rhs
    check (cs.length == t1.type.args.size) badStructure
    let ⟨h⟩ ← checkConvs els cs.reverse ls (ht ▸ rs)
    return ⟨by subst ht; subst h1; subst e1; subst e2; exact fun s => .cong (h s)⟩
  | .unfold t es e c =>
    let some ⟨t1, ls, h1, e1⟩ := lhs.app? | cx.wrongConv t lhs rhs
    unless t == t1.name do cx.wrongConv t lhs rhs
    unless (cx.env.term? t).any (·.kind matches .def _ (some _)) do fail s!"at {t}: Cannot unfold a non-definition"
    match cx.env.core.def? t with
    | some ⟨t2, d, isDef⟩ =>
      let .isTrue ht := decEq t2 t1 | throw .unproved
      check (es.length == t2.type.args.size) badStructure
      let some es := TypedArgs.build (m := Option) (cx.typed? els) (fun _ _ => none) t2.type.args es.reverse
        | cx.wrongConv t lhs rhs
      let .isTrue ha := decEq es.args (ht ▸ ls) | cx.wrongConv t lhs rhs
      let some e := cx.typed? els e | fail (wrongProof t none)
      let .isTrue hs := decEq e.sort t2.type.ret.sort | fail (wrongProof t none)
      let e : CExpr cx.Γ t2.type.ret.sort := hs ▸ e.expr
      let some ⟨h⟩ ← unfold (E := cx.E) cx.strict t2 d isDef es e | fail (wrongProof t none)
      have h2 : t2.type.ret.sort = s := by subst ht; exact h1
      let ⟨h'⟩ ← checkConv els c (h2 ▸ e) rhs
      return ⟨by subst ht; subst h1; subst e1; cases ha; exact fun s => .trans (h s) (h' s)⟩
    | none => throw .unproved
  | _ => fail "Expected conv, got expr or proof"

/-- Check the conversions for the arguments of a term, which are in reverse order. -/
private partial def checkConvs (els : Vector (cx.Element h) k) : List (ProofNode h k) → {l : Nat} → {Δ : Ctx sorts l} →
    (ls rs : CArgs cx.Γ Δ) → ProofM (If cx.strict (ConvArgs cx.E ls rs))
  | _, _, _, .nil, .nil => return ⟨fun _ => .nil⟩
  | c :: cs, _, _, .bound ls x, .bound rs y => do
    let ⟨h⟩ ← checkConvs els cs ls rs
    discard <| checkConv els c (.bvar x) (.bvar y)
    let .isTrue hx := decEq x y | cx.wrongConv none (.bvar x) (.bvar y)
    return ⟨fun s => hx ▸ .bound (h s)⟩
  | c :: cs, _, _, .reg ls l, .reg rs r => do
    let ⟨h⟩ ← checkConvs els cs ls rs
    let ⟨h'⟩ ← checkConv els c l r
    return ⟨fun s => .reg (h s) (h' s)⟩
  | [], _, _, .bound .., _ | [], _, _, .reg .., _ => fail badStructure

end

/-! ### Conversions of malformed expressions

The target of a conversion can be an expression that has no type, because a term in it has the wrong
number of arguments. That is always an error, but if the conversion itself is wrong, then the error says
where. This follows the conversion until it is wrong, or until both sides have a type. -/

/-- One side of a conversion. -/
private inductive Side (h k : Nat) where
  | raw (e : ProofNode h k)
  | typed {s : SortDecl} (e : CExpr cx.Γ s)

private def Side.typed? (els : Vector (cx.Element h) k) : cx.Side h k → Option ((s : SortDecl) × CExpr cx.Γ s)
  | .raw e => (cx.typed? els e).map fun e => ⟨e.sort, e.expr⟩
  | .typed e => some ⟨_, e⟩

private def Side.args : {l : Nat} → {Δ : Ctx sorts l} → CArgs cx.Γ Δ → List (cx.Side h k) → List (cx.Side h k)
  | _, _, .nil, acc => acc
  | _, _, .bound es x, acc => args es (.typed (.bvar x) :: acc)
  | _, _, .reg es e, acc => args es (.typed e :: acc)

/-- The term and the arguments of an expression. Malformed expressions are not in the heap, since there is
an error when the heap is checked. -/
private def Side.app? : cx.Side h k → Option (Atom × List (cx.Side h k))
  | .raw (.term t es) => some (t, es.map .raw)
  | .raw _ => none
  | .typed e => e.app?.map fun e => (e.term.name, args cx e.args [])

/-- The message has the expressions if both have a type. -/
private def wrongSides (els : Vector (cx.Element h) k) (t : Option Atom) (lhs rhs : cx.Side h k) : ProofM α :=
  match lhs.typed? cx els, rhs.typed? cx els with
  | some ⟨_, l⟩, some ⟨_, r⟩ => cx.wrongConv t l r
  | _, _ => fail s!"{t.elim "" (s!"at {·}: ")}Conv proved the wrong thing"

private partial def findWrongConv (els : Vector (cx.Element h) k) (c : ProofNode h k) (lhs rhs : cx.Side h k) :
    ProofM Unit := do
  if let (some ⟨s, l⟩, some ⟨t, r⟩) := (lhs.typed? cx els, rhs.typed? cx els) then
    let .isTrue hs := decEq s t | cx.wrongConv none l r
    discard <| cx.checkConv els c (hs ▸ l) r
  else match c with
  | .ref i => match els[i] with
    | .conv (k := j) c => if hj : j ≤ k then findWrongConv els (c.lift hj) lhs rhs else fail badStructure
    | _ => fail "Expected conv, got expr or proof"
  | .refl _ => cx.wrongSides els none lhs rhs
  | .symm c => findWrongConv els c rhs lhs
  | .cong t cs =>
    let (some (t1, ls), some (t2, rs)) := (lhs.app? cx, rhs.app? cx) | cx.wrongSides els t lhs rhs
    unless t == t1 && t == t2 do cx.wrongSides els t lhs rhs
    -- Arguments that are missing have nothing to compare with, and the ones after the last are ignored
    for (c, l, r) in cs.zip (ls.zip rs) do findWrongConv els c l r
  | .unfold t es e c =>
    unless (lhs.app? cx).any (·.1 == t) do cx.wrongSides els t lhs rhs
    -- If the left side has a type, then the unfolding can be checked on its own
    let some ⟨s, l⟩ := lhs.typed? cx els |
      -- The arguments are different if only the ones of the left side are malformed
      if es.all fun e => (cx.typed? els e).isSome then cx.wrongSides els t lhs rhs else fail badStructure
    let some v := cx.typed? els e | fail (wrongProof t none)
    let .isTrue hs := decEq v.sort s | fail (wrongProof t none)
    discard <| cx.checkConv els (.unfold t es e (.refl e)) l (hs ▸ v.expr)
    findWrongConv els c (.raw e) rhs
  | _ => fail "Expected conv, got expr or proof"

/-- Find the error in a conversion with a target that has no type. -/
private def wrongTarget (els : Vector (cx.Element h) k) (c target : ProofNode h k) {s : SortDecl} (e : CExpr cx.Γ s) :
    ProofM α := do
  cx.findWrongConv els c (.raw target) (.typed e)
  fail badStructure

/-! ### Expressions and proofs -/

/-- The arguments of a theorem, which satisfy the disjoint variable conditions. -/
private abbrev ThmArgs (Δ : Ctx sorts k) := { es : TypedArgs cx.Γ Δ // es.args.Disjoint }

/-- Check the arguments of a theorem, like `TypedArgs.build`. -/
private def thmArgs (t : Atom) (child : ProofNode h j → ProofM (TypedExpr cx.Γ)) {k : Nat} :
    (Δ : Ctx sorts k) → List (ProofNode h j) → ProofM (cx.ThmArgs Δ)
  | .nil, _ => return ⟨.nil, trivial⟩
  | .bound Δ s, e :: es => do
    let ⟨as, disjoint⟩ ← thmArgs t child Δ es
    let x ← orFail es.length ((← child e).asBound s)
    if h : as.vars.Disjoint x.vars then return ⟨as.bound x, as.vars_eq ▸ h, disjoint⟩ else fail violation
  | .reg Δ s ds, e :: es => do
    let ⟨as, disjoint⟩ ← thmArgs t child Δ es
    let e ← child e
    let ⟨h⟩ ← orFail es.length (e.hasSort s)
    if h' : as.args.Avoids e.vars ⟨ds⟩ then
      return ⟨as.reg e h, by subst h; exact ⟨e.vars_eq ▸ h', disjoint⟩⟩
    else fail violation
  | .bound .., [] | .reg .., [] => fail badStructure
where
  violation := s!"at {t}: Disjoint variable violation when applying theorem"
  orFail {α : Type} (i : Nat) (r : Except ArgError α) : ProofM α :=
    match r with
    | .ok a => return a
    | .error err => throw (err.toVerifyError s!"at {t}: arg {i + 1}: ")

mutual

/-- Check an expression or proof, given what the earlier elements of the heap are. -/
private partial def checkNode (els : Vector (cx.Element h) k) (p : ProofNode h k) : ProofM (cx.Element h) := do
  match p with
  | .ref i => return els[i]
  | .dummy x s => return .expr (← cx.dummies.declare cx.env x s)
  | .term t es =>
    let td ← getTerm cx.env t es.length
    let failArg {β : Type} (i : Nat) (err : Option ArgError) : ProofM β := do
      let context := (← get).elim "" (s!"(in subproof for {·}) ")
      throw (err.elim (.other badStructure) (·.toVerifyError s!"at {t}: arg {i + 1}: {context}"))
    return .expr (.app td (← TypedArgs.build (m := ProofM) (checkArg els t) failArg _ es.reverse))
  | .hyp i e =>
    if hi : i < cx.type.hyps.length then
      let different := s!"Hypothesis {i} claims to have different types in the signature and body"
      let some e := cx.typed? els e | fail different
      let some ⟨A, eq⟩ := instance? (Core.Args.weaken cx.dummies.list) cx.type.hyps[i] e.expr | fail different
      return .proof A ⟨fun _ => .hyp (eq ▸ List.mem_map_of_mem (List.getElem_mem hi))⟩
    else fail badStructure
  | .thm t type es =>
    let some td := cx.env.thm? t | fail s!"theorem {t} is not in the environment"
    let (args, subproofs) := es.splitAt td.arity
    check (subproofs.length == td.hyps.length) badStructure
    match cx.env.core.thm? t with
    | some ⟨A, isThm⟩ =>
      set (some t)
      let ⟨σ, disjoint⟩ ← cx.thmArgs t (checkArg els t) A.args args.reverse
      let type ← checkArg els t type
      let mismatch {α : Type} (i : Option Nat) (got : Val) : ProofM α := do
        let some p := cx.pretty? | fail (wrongProof t i)
        let largs := argsToLisp cx.names σ.args []
        let (hyps, ret) := td.instantiate (argVector _ largs)
        let msg ← p.substError i (.list (.atom t :: largs)) got hyps ret
        fail s!"at {t}: {msg}"
      let some ⟨B, eq⟩ := instance? σ.args A.concl type.expr | mismatch none (cx.toLisp type.expr)
      let ⟨hyps⟩ ← checkSubproofs els t σ.args mismatch 0 A.hyps subproofs
      set (none : Option Atom)
      have proof s := Provable.thm (E := cx.E) (H := cx.H) (A := A) isThm σ.args disjoint (hyps s)
      return .proof B ⟨fun s => eq ▸ proof s⟩
    | none => throw .unproved
  | .conv target c p =>
    let ⟨A, ⟨proof⟩⟩ ← checkProof els none p
    let some e := cx.typed? els target | cx.wrongTarget els c target A.expr
    let .isTrue hs := decEq e.sort A.sort.sort | cx.wrongConv none e.expr A.expr
    let e : CExpr cx.Γ A.sort.sort := hs ▸ e.expr
    let ⟨h⟩ ← cx.checkConv els c e A.expr
    return .proof ⟨A.sort, e⟩ ⟨fun s => .conv (h s) (proof s)⟩
  | .refl _ | .symm _ | .cong .. | .unfold .. => return .conv p

private partial def checkArg (els : Vector (cx.Element h) k) (parent : Atom) (e : ProofNode h k) :
    ProofM (TypedExpr cx.Γ) := do
  let .expr e ← checkNode els e | fail s!"at {parent}: Expected expression, got proof or conv"
  return e

private partial def checkProof (els : Vector (cx.Element h) k) (parent : Option Atom) (p : ProofNode h k) :
    ProofM ((A : CFormula cx.Γ) × If cx.strict (Provable cx.E cx.H A)) := do
  let .proof A proof ← checkNode els p
    | fail s!"{parent.elim "" (s!"at {·}: ")}Expected proof, got expr or conv"
  return ⟨A, proof⟩

/-- Check the proofs of the hypotheses of a theorem, starting with number `i`. -/
private partial def checkSubproofs (els : Vector (cx.Element h) k) (t : Atom) {b : Nat} {Δ : Ctx sorts b} (σ : CArgs cx.Γ Δ)
    (mismatch : {α : Type} → Option Nat → Val → ProofM α) (i : Nat) : (hyps : List (CFormula Δ)) →
    List (ProofNode h k) → ProofM (If cx.strict (∀ A ∈ hyps, Provable cx.E cx.H (A.subst σ)))
  | [], _ => return ⟨fun _ => nofun⟩
  | A :: hyps, p :: ps => do
    let ⟨B, ⟨proof⟩⟩ ← checkProof els (some t) p
    let some ⟨eq⟩ := isInstance? σ A B | mismatch (some i) (cx.toLisp B.expr)
    let ⟨rest⟩ ← checkSubproofs els t σ mismatch (i + 1) hyps ps
    return ⟨fun
      | s, _, .head _ => eq ▸ proof s
      | s, A, .tail _ h => rest s A h⟩
  | _ :: _, [] => fail badStructure

end

end ProofContext

/-- The dummy variables of a proof, including those in parts that are only checked when they are used. -/
private def proofDummies : ProofNode h n → List (Atom × Atom)
  | .ref _ => []
  | .dummy x s => [(x, s)]
  | .term _ es | .cong _ es => es.flatMap proofDummies
  | .hyp _ e | .refl e | .symm e => proofDummies e
  | .thm _ e es => es.flatMap proofDummies ++ proofDummies e
  | .conv t c p => proofDummies t ++ proofDummies c ++ proofDummies p
  | .unfold _ es e c => es.flatMap proofDummies ++ proofDummies e ++ proofDummies c

/-- Check all elements of the heap, and then the proof. -/
private def ProofContext.run (cx : ProofContext) (args : Vector (TypedExpr cx.Γ) n) (pr : Proof n h) :
    ProofM (If cx.strict (Proves cx.E cx.type)) := do
  let els ← pr.heap.evalM (args.map .expr) fun _ _ els p => cx.checkNode els p
  for (h, i) in pr.hypNodes.zipIdx do
    let ok := match h.deref pr.heap with | .hyp j _ => i == j.val | _ => false
    check ok s!"`hyps[{i}]` does not point to `Hyp({i}, e)`"
  let ⟨A, ⟨proof⟩⟩ ← cx.checkProof els none pr.head
  let some ⟨eq⟩ := isInstance? (Core.Args.weaken cx.dummies.list) cx.type.concl A
    | fail "Theorem proved one thing but the signature claims something else"
  let some ⟨sorts⟩ := cx.env.core.lookup.sorts? cx.dummies.list | unproved
  return ⟨fun s => ⟨cx.dummies.list, sorts, eq ▸ proof s⟩⟩

/-- Check the proof of a theorem, given its statement. -/
private def checkProof (env : Env) (strict : Bool) (p : Option Pretty) (t : Thm) (stmt : CheckedThm t) (pr : Proof t.arity h) :
    M (If strict (Proves env.core.theory stmt.type)) :=
  let ds := pr.heap.entries.toList.flatMap (proofDummies ·.2) ++ proofDummies pr.head
  let dummies := Dummies.new stmt.type.args (dummySorts env ds)
  let args := t.args.toList.reverse.map (·.name.getD "_")
  let cx : ProofContext := {
    env, strict, pretty? := p, type := stmt.type, dummies, names := (dummies.names ++ args).toArray }
  (cx.run (dummies.args stmt.size_eq) pr).run' none

/-- Check a declaration, and add it to the ones in the core language. A theorem is an axiom there if it
does not have a proof, or if the proof is not checked in strict mode. -/
private def addDecl (env : Env) (strict : Bool) (p : Option Pretty) (d : Decl) : M Development := do
  match d with
  | .term t =>
    let ⟨d, h⟩ ← checkTerm env t
    return env.core.check d (h _)
  | .thm t =>
    let stmt ← checkThm env t
    let assumed := env.core.check (.axiom t.name stmt.type) trivial
    let .theorem isPublic (some pr) := t.kind | return assumed
    let ⟨proof⟩ ← checkProof env strict p t stmt pr
    if hs : strict = true then return env.core.check (.theorem t.name stmt.type isPublic) (proof hs)
    else return assumed

end Verify

/-- The result of checking a declaration. -/
structure Verified where
  /-- The declarations in the core language, with the new one if there is no error in its statement. -/
  core : Development
  error? : Option VerifyError := none

/-- Check a declaration that was not added to the environment yet. -/
def Decl.verify (d : Decl) (env : Env) (p : Option Pretty) : BaseIO Verified := do
  let run (d : Decl) (strict : Bool) (limit := maxBoundVars) : BaseIO (Except VerifyError Development) :=
    ((Verify.addDecl env strict p d).run' { limit } : EIO VerifyError Development).toBaseIO
  let core := env.core.withoutProof
  match ← run d true with
  | .ok core => return { core }
  | .error .unproved => match ← run d false with
    | .ok core => return { core }
    | .error e => return { core, error? := some e }
  | .error .tooManyVars =>
    -- The declaration is added anyway, so its statement is needed for checking the ones that use it
    let statement := match d with
      | .thm t => .thm { t with kind := .theorem false none }
      | d => d
    match ← run statement true (d.header.arity + maxBoundVars) with
    | .ok core => return { core, error? := some .tooManyVars }
    | .error _ => return { core, error? := some .tooManyVars }
  | .error e => return { core := env.core, error? := some e }

end MM0
