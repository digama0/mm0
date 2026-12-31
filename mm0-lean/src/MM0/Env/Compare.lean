import MM0.Env.Typed

/-! Deciding if expressions of the core language are equal.

The result is a proof that they are equal or different. Things at the same address are equal, so shared
subexpressions are only compared once: proofs can have expressions with millions of nodes when they are
counted without sharing. -/

namespace MM0.Core

/-! ### Variables -/

variable {S : Sorts}

/-- The number of arguments after a variable. -/
def BVar.index {b : Nat} {Γ : Ctx S b} : BVar Γ s → Nat
  | .last => 0
  | .bound x | .reg x => x.index + 1

def RVar.index {b : Nat} {Γ : Ctx S b} : RVar Γ s → Nat
  | .last => 0
  | .bound x | .reg x => x.index + 1

theorem BVar.index_inj {b : Nat} {Γ : Ctx S b} (x y : BVar Γ s) (h : x.index = y.index) : x = y := by
  induction x with
  | last => cases y <;> simp_all [index]
  | bound x ih => cases y with
    | last => simp [index] at h
    | bound y => rw [ih y (by simpa [index] using h)]
  | reg x ih => cases y with
    | reg y => rw [ih y (by simpa [index] using h)]

theorem RVar.index_inj {b : Nat} {Γ : Ctx S b} (x y : RVar Γ s) (h : x.index = y.index) : x = y := by
  induction x with
  | last => cases y <;> simp_all [index]
  | bound x ih => cases y with
    | bound y => rw [ih y (by simpa [index] using h)]
  | reg x ih => cases y with
    | last => simp [index] at h
    | reg y => rw [ih y (by simpa [index] using h)]

instance {Γ : Ctx S b} : DecidableEq (BVar Γ s) := fun x y =>
  decidable_of_iff (x.index = y.index) ⟨x.index_inj y, congrArg _⟩

instance {Γ : Ctx S b} : DecidableEq (RVar Γ s) := fun x y =>
  decidable_of_iff (x.index = y.index) ⟨x.index_inj y, congrArg _⟩

/-! ### Expressions -/

variable {T : Signature} {Γ : Ctx T.sorts b}

/-- An expression as the application of a term. The sort of the expression can be written differently, but
it is equal to the one of the term. -/
structure Expr.App (e : Expr T Γ s) where
  term : T.Term
  args : Args T Γ (T.type term).args
  sort_eq : (T.type term).ret.sort = s
  eq : sort_eq ▸ .app term args = e

def Expr.app? : (e : Expr T Γ s) → Option e.App
  | .app t es => some ⟨t, es, rfl, rfl⟩
  | .bvar _ | .rvar _ => none

theorem Expr.app_cast_ne {t u : T.Term} {es : Args T Γ (T.type t).args} {fs : Args T Γ (T.type u).args}
    (h : (T.type u).ret.sort = (T.type t).ret.sort) (ne : t ≠ u) : .app t es ≠ h ▸ Expr.app u fs := by
  let head {s} : Expr T Γ s → Option T.Term | .app t _ => some t | _ => none
  have cast {s s'} (h : s = s') (e : Expr T Γ s) : head (h ▸ e) = head e := by subst h; rfl
  intro e
  have := congrArg head e
  rw [cast] at this
  exact ne (by simpa [head] using this)

theorem Expr.app_inj {t : T.Term} {es fs : Args T Γ (T.type t).args} (h : Expr.app t es = .app t fs) : es = fs := by
  simpa using h

theorem Expr.app?_ne {t : T.Term} {es : Args T Γ (T.type t).args} {p : Expr T Γ (T.type t).ret.sort}
    (h : p.app? = none) : .app t es ≠ p := by
  intro e; subst e; simp [app?] at h

/-! ### Terms -/

def decCtx {b c : Nat} (Γ : Ctx sorts b) (Δ : Ctx sorts c) : Decidable (b = c ∧ HEq Γ Δ) :=
  match b, c, Γ, Δ with
  | _, _, .nil, .nil => isTrue ⟨rfl, .rfl⟩
  | _, _, .bound Γ s, .bound Δ t => match decCtx Γ Δ, decEq s.sort t.sort with
    | isTrue ⟨h, h'⟩, isTrue hs => isTrue <| by
      subst h; cases h'; cases s; cases t; cases hs; exact ⟨rfl, .rfl⟩
    | isFalse h, _ => isFalse fun ⟨h1, h2⟩ => h <| by cases h1; cases h2; exact ⟨rfl, .rfl⟩
    | _, isFalse h => isFalse fun ⟨h1, h2⟩ => h <| by cases h1; cases h2; rfl
  | _, _, .reg Γ s ds, .reg Δ t es => match decCtx Γ Δ, decEq s t, decEq ds.toNat es.toNat with
    | isTrue ⟨h, h'⟩, isTrue hs, isTrue hd => isTrue <| by
      subst h; cases h'; cases hs; cases BitVec.eq_of_toNat_eq hd; exact ⟨rfl, .rfl⟩
    | isFalse h, _, _ => isFalse fun ⟨h1, h2⟩ => h <| by cases h1; cases h2; exact ⟨rfl, .rfl⟩
    | _, isFalse h, _ => isFalse fun ⟨h1, h2⟩ => h <| by cases h1; cases h2; rfl
    | _, _, isFalse h => isFalse fun ⟨h1, h2⟩ => h <| by cases h1; cases h2; rfl
  | _, _, .nil, .bound .. | _, _, .bound .., .nil => isFalse fun ⟨h, _⟩ => by omega
  | _, _, .nil, .reg .. | _, _, .reg .., .nil => isFalse fun ⟨h1, h2⟩ => by subst h1; cases h2
  | _, _, .bound .., .reg .. | _, _, .reg .., .bound .. => isFalse fun ⟨h1, h2⟩ => by subst h1; cases h2

instance : DecidableEq TermDecl := fun t u => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t u fun _ =>
  match decEq t.name u.name with
  | isFalse h => isFalse fun e => h (congrArg _ e)
  | isTrue h => match decCtx t.type.args u.type.args, decEq t.type.ret.sort u.type.ret.sort,
      decEq t.type.deps.bits.toNat u.type.deps.bits.toNat with
    | isTrue ⟨h1, h2⟩, isTrue h3, isTrue h4 => isTrue <| by
      obtain ⟨_, ⟨args, ⟨s, _⟩, ds⟩⟩ := t
      obtain ⟨_, ⟨args', ⟨s', _⟩, ds'⟩⟩ := u
      cases h; cases h1; cases h2; cases h3; cases Core.VarSet.ext (BitVec.eq_of_toNat_eq h4); rfl
    | isFalse h, _, _ => isFalse fun e => h (by cases e; exact ⟨rfl, .rfl⟩)
    | _, isFalse h, _ => isFalse fun e => h (by cases e; rfl)
    | _, _, isFalse h => isFalse fun e => h (by cases e; rfl)

/-! ### Comparing expressions -/

variable {Γ : Ctx sorts b}

mutual

def Expr.decEq {s : sorts.Name} (e p : Expr signature Γ s) : Decidable (e = p) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) e p fun _ =>
  match s, e, p with
  | _, .bvar x, .bvar y => decidable_of_iff (x = y) (by simp)
  | _, .rvar x, .rvar y => decidable_of_iff (x = y) (by simp)
  | _, .app t es, p => match h : p.app? with
    | none => isFalse (Expr.app?_ne h)
    | some ⟨u, fs, sort_eq, eq⟩ =>
      if ht : t = u then by
        subst ht; subst eq
        exact match es.decEq fs with
          | isTrue h => isTrue (by rw [h])
          | isFalse h => isFalse fun e => h (Expr.app_inj e)
      else isFalse (eq ▸ Expr.app_cast_ne sort_eq ht)
  | _, .bvar _, .rvar _ | _, .bvar _, .app .. | _, .rvar _, .bvar _ | _, .rvar _, .app .. => isFalse nofun

def Args.decEq {k : Nat} {Δ : Ctx sorts k} : (es fs : Args signature Γ Δ) → Decidable (es = fs)
  | .nil, .nil => isTrue rfl
  | .bound es x, .bound fs y => match es.decEq fs, decEq x y with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse fun e => h (by injection e)
    | _, isFalse h => isFalse fun e => h (by injection e)
  | .reg es e, .reg fs f => match es.decEq fs with
    | isFalse h => isFalse fun e => h (by injection e)
    | isTrue h => match e.decEq f with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h => isFalse fun e => h (by injection e)

end

instance : DecidableEq (Expr signature Γ s) := Expr.decEq
instance {Δ : Ctx sorts k} : DecidableEq (Args signature Γ Δ) := Args.decEq

/-! ### Substitution

This checks if an expression is the result of a substitution, without computing the result. -/

variable {k : Nat} {Δ : Ctx sorts k} (σ : Args signature Γ Δ)

mutual

def Expr.isSubst {s : sorts.Name} : (e : Expr signature Δ s) → (p : Expr signature Γ s) → Decidable (e.subst σ = p)
  | .bvar x, p => decidable_of_iff (.bvar (σ.bvar x) = p) (by simp [Expr.subst])
  | .rvar x, p => decidable_of_iff (σ.rvar x = p) (by simp [Expr.subst])
  | .app t es, p => match h : p.app? with
    | none => isFalse (by rw [Expr.subst]; exact Expr.app?_ne h)
    | some ⟨u, fs, sort_eq, eq⟩ =>
      if ht : t = u then by
        subst ht; subst eq
        exact match es.isSubst fs with
          | isTrue h => isTrue (by rw [Expr.subst, h])
          | isFalse h => isFalse fun e => h (Expr.app_inj (by rwa [Expr.subst] at e))
      else isFalse (by rw [Expr.subst]; exact eq ▸ Expr.app_cast_ne sort_eq ht)

def Args.isSubst {l : Nat} {Θ : Ctx sorts l} : (es : Args signature Δ Θ) → (fs : Args signature Γ Θ) →
    Decidable (Args.subst σ es = fs)
  | .nil, .nil => isTrue rfl
  | .bound es x, .bound fs y => match es.isSubst fs, decEq (σ.bvar x) y with
    | isTrue h, isTrue h' => isTrue (by rw [Args.subst, h, h'])
    | isFalse h, _ => isFalse fun e => h (by rw [Args.subst] at e; injection e)
    | _, isFalse h => isFalse fun e => h (by rw [Args.subst] at e; injection e)
  | .reg es e, .reg fs f => match es.isSubst fs with
    | isFalse h => isFalse fun e => h (by rw [Args.subst] at e; injection e)
    | isTrue h => match e.isSubst f with
      | isTrue h' => isTrue (by rw [Args.subst, h, h'])
      | isFalse h => isFalse fun e => h (by rw [Args.subst] at e; injection e)

end

end MM0.Core

namespace MM0

open Core (Ctx Def ThmType)

/-! ### Comparing declarations -/

instance : DecidableEq (Core.DummySort sorts) := fun ⟨⟨s, _⟩, _⟩ ⟨⟨t, _⟩, _⟩ => decidable_of_iff (s = t) (by simp)

instance {Γ : Ctx sorts b} : DecidableEq (Core.Formula signature Γ) := fun ⟨⟨s, hs⟩, e⟩ ⟨⟨t, ht⟩, f⟩ =>
  if h : s = t then by
    subst h
    exact decidable_of_iff (e = f) (by simp)
  else isFalse fun e => h (by cases e; rfl)

instance {type : Core.TermType sorts} : DecidableEq (Def signature type) := fun ⟨ds, v, _⟩ ⟨es, w, _⟩ =>
  if h : ds = es then by
    subst h
    exact decidable_of_iff (v = w) (by simp)
  else isFalse fun e => h (by cases e; rfl)

instance : DecidableEq (ThmType signature) := fun A B =>
  match Core.decCtx A.args B.args with
  | isFalse h => isFalse fun e => h (by cases e; exact ⟨rfl, .rfl⟩)
  | isTrue h => by
    obtain ⟨Γ, hyps, concl⟩ := A
    obtain ⟨Δ, hyps', concl'⟩ := B
    obtain ⟨h, h'⟩ := h
    subst h; cases h'
    exact decidable_of_iff (hyps = hyps' ∧ concl = concl') (by simp)

private def CoreDecl.decEq : (d e : CoreDecl) → Decidable (d = e)
  | .sort s, .sort t => decidable_of_iff (s = t) (by simp)
  | .term t, .term u => decidable_of_iff (t = u) (by simp)
  | .def t v a, .def u w b =>
    if h : t = u then by
      subst h
      exact decidable_of_iff (v = w ∧ a = b) (by simp)
    else isFalse fun e => h (by cases e; rfl)
  | .axiom x A, .axiom y B => decidable_of_iff (x = y ∧ A = B) (by simp)
  | .theorem x A p, .theorem y B q => decidable_of_iff (x = y ∧ A = B ∧ p = q) (by simp)
  | .sort _, .term _ | .sort _, .def .. | .sort _, .axiom .. | .sort _, .theorem .. | .term _, .sort _
  | .term _, .def .. | .term _, .axiom .. | .term _, .theorem .. | .def .., .sort _ | .def .., .term _
  | .def .., .axiom .. | .def .., .theorem .. | .axiom .., .sort _ | .axiom .., .term _ | .axiom .., .def ..
  | .axiom .., .theorem .. | .theorem .., .sort _ | .theorem .., .term _ | .theorem .., .def .. | .theorem .., .axiom .. => isFalse nofun

/-- A file that is imported twice has the same declarations at the same address. -/
instance : DecidableEq CoreDecl := fun d e =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d e fun _ => CoreDecl.decEq d e

end MM0
