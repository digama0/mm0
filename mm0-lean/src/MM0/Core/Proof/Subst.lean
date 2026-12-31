import MM0.Core.Spec.Statement

/-! # Substitution, and disjoint variable conditions -/

namespace MM0.Core

variable {T : Signature} {Γ : Ctx T.sorts b} {Δ : Ctx T.sorts k}

/-- The value of a bound variable. -/
def Args.bvar {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → BVar Δ s → BVar Γ s
  | .bound _ y, .last => y
  | .bound es _, .bound x | .reg es _, .reg x => es.bvar x

/-- The value of a regular variable. -/
def Args.rvar {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → RVar Δ s → Expr T Γ s
  | .reg _ e, .last => e
  | .bound es _, .bound x | .reg es _, .reg x => es.rvar x

mutual

/-- Replace the variables of an expression by their values. Since expressions are well typed, the result
has the same sort. Nothing is renamed: the conditions in `Args.Disjoint` rule out variable capture. -/
def Expr.subst (σ : Args T Γ Δ) : Expr T Δ s → Expr T Γ s
  | .bvar x => .bvar (σ.bvar x)
  | .rvar x => σ.rvar x
  | .app t es => .app t (Args.subst σ es)

def Args.subst (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} : Args T Δ Θ → Args T Γ Θ
  | .nil => .nil
  | .bound es x => .bound (Args.subst σ es) (σ.bvar x)
  | .reg es e => .reg (Args.subst σ es) (e.subst σ)

end

def Formula.subst (σ : Args T Γ Δ) (A : Formula T Δ) : Formula T Γ := ⟨A.sort, A.expr.subst σ⟩

/-- Give each argument in `Δ` a variable of `Γ` as its value. -/
def Args.ofVars {Γ : Ctx T.sorts b} {k : Nat} : (Δ : Ctx T.sorts k) → (∀ {s}, BVar Δ s → BVar Γ s) →
    (∀ {s}, RVar Δ s → RVar Γ s) → Args T Γ Δ
  | .nil, _, _ => .nil
  | .bound Δ _, f, g => .bound (.ofVars Δ (f ·.bound) (g ·.bound)) (f .last)
  | .reg Δ _ _, f, g => .reg (.ofVars Δ (f ·.reg) (g ·.reg)) (.rvar (g .last))

/-- The value of each argument is itself, but in a context that also has dummy variables. -/
def Args.weaken (ds : List (DummySort T.sorts)) : Args T (Δ.dummies ds) Δ :=
  .ofVars Δ (·.dummies ds) (·.dummies ds)

/-! ### Disjoint variables -/

/-- A set of variables does not contain the value of any bound argument, except for those in `ds`. -/
def Args.Avoids (vars : VarSet Γ) {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → (ds : VarSet Δ) → Prop
  | .nil, _ => True
  | .bound es x, ds => (ds.hasLast ∨ vars.Disjoint x.vars) ∧ es.Avoids vars ds.initBound
  | .reg es _, ds => es.Avoids vars ds.initReg

/-- The conditions for applying a theorem: the value of a bound variable does not occur in the values
before it, and the value of a regular variable only has the bound variables that it depends on. -/
def Args.Disjoint {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → Prop
  | .nil => True
  | .bound es x => es.vars.Disjoint x.vars ∧ es.Disjoint
  | .reg (ds := ds) es e => es.Avoids e.vars ⟨ds⟩ ∧ es.Disjoint

/-- The condition for unfolding a definition: the variables for its dummy variables are not used in the
arguments, and they are different from each other. -/
def Args.Fresh {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) → Args T Γ (Δ.dummies ds) → Prop
  | [], _ => True
  | _ :: ds, .bound es x => es.vars.Disjoint x.vars ∧ es.Fresh ds

/-- Forget the values of the dummy variables. -/
def Args.init {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) → Args T Γ (Δ.dummies ds) → Args T Γ Δ
  | [], es => es
  | _ :: ds, .bound es _ => es.init ds

end MM0.Core
