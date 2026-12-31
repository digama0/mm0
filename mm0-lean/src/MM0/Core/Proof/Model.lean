import MM0.Core.Proof.Substitution

/-! # What expressions mean

The rules in `Provable` only move symbols around. A `Model` gives the symbols a meaning: it says what the
values of each sort are, what the terms do, and which values are true.

The value of a bound variable is a *name*, not a number. This is because a term like `al {x: nat} (p: wff x)`
has to know which variable it binds. The value of `p` is then something like "`x > 0`", which can be true for
some values of `x` and not for others. The only question about names is if a value depends on them: a name is
`Fresh` for a value if it does not. See `Soundness` for the theorem, and `Example/Logic/Model` for a model. -/

namespace MM0.Core

/-- The name of a variable. There are infinitely many for each sort. -/
structure VarName (S : Sorts) where
  sort : S.Name
  index : Nat

/-- Values for the arguments `Γ`: a name for each bound variable, and any value for a regular variable. -/
inductive Env {S : Sorts} (Value : S.Name → Type) : {b : Nat} → Ctx S b → Type where
  | nil : Env Value .nil
  | bound {Γ : Ctx S b} (η : Env Value Γ) (i : Nat) : Env Value (.bound Γ s)
  | reg {Γ : Ctx S b} (η : Env Value Γ) (u : Value s) : Env Value (.reg Γ s ds)

namespace Env

variable {S : Sorts} {Value : S.Name → Type}

def bvar {b : Nat} {Γ : Ctx S b} : Env Value Γ → BVar Γ s → Nat
  | .bound _ i, .last => i
  | .bound η _, .bound x | .reg η _, .reg x => η.bvar x

def rvar {b : Nat} {Γ : Ctx S b} : Env Value Γ → RVar Γ s → Value s
  | .reg _ u, .last => u
  | .bound η _, .bound x | .reg η _, .reg x => η.rvar x

/-- Forget the values of the dummy variables. -/
def init {Γ : Ctx S b} : (ds : List (DummySort S)) → Env Value (Γ.dummies ds) → Env Value Γ
  | [], η => η
  | _ :: ds, .bound η _ => η.init ds

/-- A name does not occur in any of the values. -/
def Fresh (fresh : ∀ {s}, VarName S → Value s → Prop) (x : VarName S) {b : Nat} {Γ : Ctx S b} : Env Value Γ → Prop
  | .nil => True
  | .bound (s := s) η i => η.Fresh fresh x ∧ x ≠ ⟨s.sort, i⟩
  | .reg η u => η.Fresh fresh x ∧ fresh x u

end Env

/-- A meaning for all sorts and terms. -/
structure Model (T : Signature) where
  Value : T.sorts.Name → Type
  /-- The value of a variable, if it is used as an expression. -/
  var (x : VarName T.sorts) : Value x.sort
  term (t : T.Term) : Env Value (T.type t).args → Value (T.type t).ret.sort
  /-- Which values of a provable sort are true? -/
  IsTrue (s : ProvableSort T.sorts) : Value s.sort → Prop
  /-- The value does not depend on the variable. -/
  Fresh {s : T.sorts.Name} : VarName T.sorts → Value s → Prop
  fresh_var : x ≠ y → Fresh x (var y)
  /-- A term only depends on its arguments. -/
  fresh_term : η.Fresh Fresh x → Fresh x (term t η)
  /-- A value depends on finitely many variables. So there is always another one for a dummy variable. -/
  finite (u : Value s) : ∃ n, ∀ x : VarName T.sorts, n ≤ x.index → Fresh x u

variable {T : Signature} (M : Model T) {Γ : Ctx T.sorts b} {Δ : Ctx T.sorts k}

mutual

/-- The value of an expression. -/
def Expr.eval (η : Env M.Value Γ) : Expr T Γ s → M.Value s
  | .bvar x => M.var ⟨_, η.bvar x⟩
  | .rvar x => η.rvar x
  | .app t es => M.term t (Args.eval η es)

def Args.eval (η : Env M.Value Γ) {k : Nat} {Δ : Ctx T.sorts k} : Args T Γ Δ → Env M.Value Δ
  | .nil => .nil
  | .bound es x => .bound (Args.eval η es) (η.bvar x)
  | .reg es e => .reg (Args.eval η es) (e.eval η)

end

def Formula.Holds (η : Env M.Value Γ) (A : Formula T Γ) : Prop := M.IsTrue A.sort (A.expr.eval M η)

/-! ### Disjoint variables

These are the conditions in `Args.Disjoint` and `Args.Fresh`, for values. -/

/-- A value does not depend on the bound variables, except for those in `ds`. -/
def Env.Avoids (u : M.Value s) {k : Nat} {Δ : Ctx T.sorts k} : Env M.Value Δ → (ds : VarSet Δ) → Prop
  | .nil, _ => True
  | .bound (s := s) η i, ds => (ds.hasLast ∨ M.Fresh ⟨s.sort, i⟩ u) ∧ η.Avoids u ds.initBound
  | .reg η _, ds => η.Avoids u ds.initReg

/-- Bound variables have different names, and a regular variable only depends on the bound variables in its
type. For example, `(p: wff)` cannot depend on `{x: nat}`, but `(p: wff x)` can. -/
def Env.Disjoint {k : Nat} {Δ : Ctx T.sorts k} : Env M.Value Δ → Prop
  | .nil => True
  | .bound (s := s) η i => η.Fresh M.Fresh ⟨s.sort, i⟩ ∧ η.Disjoint
  | .reg (ds := ds) η u => η.Avoids M u ⟨ds⟩ ∧ η.Disjoint

/-- The names of the dummy variables are new. -/
def Env.FreshDummies {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) → Env M.Value (Δ.dummies ds) → Prop
  | [], _ => True
  | s :: ds, .bound η i => η.Fresh M.Fresh ⟨s.sort, i⟩ ∧ η.FreshDummies ds

/-! ### Theories -/

/-- A theorem is valid if its conclusion is true whenever its hypotheses are, for all values of the arguments. -/
def ThmType.Valid (A : ThmType T) : Prop :=
  ∀ η : Env M.Value A.args, η.Disjoint M → (∀ h ∈ A.hyps, h.Holds M η) → A.concl.Holds M η

/-- A definition means the same as its value, whatever the names of the dummy variables are. -/
def Def.Valid (d : Def T (T.type t)) : Prop :=
  ∀ η : Env M.Value ((T.type t).args.dummies d.dummies), η.FreshDummies M d.dummies →
    M.term t (η.init d.dummies) = d.value.eval M η

/-- Everything in a theory is valid. -/
structure Model.Of (E : Theory T) : Prop where
  defs {t : T.Term} {d : Def T (T.type t)} : E.hasDef t d → d.Valid M
  thms : E.hasThm x A → A.Valid M

end MM0.Core
