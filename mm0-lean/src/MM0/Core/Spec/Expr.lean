import MM0.Core.Spec.Context

/-! # Terms and expressions -/

namespace MM0.Core

/-- The declaration `term t (args): ret deps;`. -/
structure TermType (S : Sorts) where
  {bound : Nat}
  args : Ctx S bound
  ret : TermSort S
  /-- The bound variables that the result depends on. -/
  deps : VarSet args

/-- The sorts and terms that can be declared. -/
structure Signature where
  sorts : Sorts
  Term : Type
  /-- How the term is written. A file cannot declare two terms that are written in the same way. -/
  text : Term → String
  type : Term → TermType sorts

mutual

/-- The expressions of a sort, with variables from `Γ`. -/
inductive Expr (T : Signature) (Γ : Ctx T.sorts b) : T.sorts.Name → Type where
  | bvar (x : BVar Γ s) : Expr T Γ s
  | rvar (x : RVar Γ s) : Expr T Γ s
  | app (t : T.Term) (es : Args T Γ (T.type t).args) : Expr T Γ (T.type t).ret.sort

/-- Values for the arguments `Δ` of a declaration. The value of a bound variable is a bound variable. -/
inductive Args (T : Signature) (Γ : Ctx T.sorts b) : {k : Nat} → (Δ : Ctx T.sorts k) → Type where
  | nil : Args T Γ .nil
  | bound {Δ : Ctx T.sorts k} (es : Args T Γ Δ) (x : BVar Γ s.sort) : Args T Γ (.bound Δ s)
  | reg {Δ : Ctx T.sorts k} (es : Args T Γ Δ) (e : Expr T Γ s) : Args T Γ (.reg Δ s ds)

end

variable {T : Signature} {Γ : Ctx T.sorts b}

mutual

/-- Do all terms in an expression have a property? -/
def Expr.Uses (P : T.Term → Prop) : Expr T Γ s → Prop
  | .bvar _ | .rvar _ => True
  | .app t es => P t ∧ es.Uses P

def Args.Uses (P : T.Term → Prop) {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → Prop
  | .nil => True
  | .bound es _ => es.Uses P
  | .reg es e => es.Uses P ∧ e.Uses P

end

/-! ### Variables -/

/-- The values of a set of bound arguments. -/
def Args.select {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → VarSet Δ → VarSet Γ
  | .nil, _ => ∅
  | .bound es x, ds => es.select ds.initBound ∪ if ds.hasLast then x.vars else ∅
  | .reg es _, ds => es.select ds.initReg

mutual

/-- The free variables. For example, `x` is not free in `A. x p` after `term al {x: nat} (p: wff x): wff;`,
since `p` depends on `x` but the result does not. -/
def Expr.free : Expr T Γ s → VarSet Γ
  | .bvar x => x.vars
  | .rvar x => x.vars
  | .app t es => es.free ∪ es.select (T.type t).deps

/-- The free variables of the regular arguments, except the ones that are bound in them. -/
def Args.free {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → VarSet Γ
  | .nil => ∅
  | .bound es _ => es.free
  | .reg (ds := ds) es e => es.free ∪ (e.free \ es.select ⟨ds⟩)

end

mutual

/-- All variables, including the ones that are not free. -/
def Expr.vars : Expr T Γ s → VarSet Γ
  | .bvar x => x.vars
  | .rvar x => x.vars
  | .app _ es => es.vars

def Args.vars {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → VarSet Γ
  | .nil => ∅
  | .bound es x => es.vars ∪ x.vars
  | .reg es e => es.vars ∪ e.vars

end

end MM0.Core
