import MM0.Core.Proof.Extend

/-! # Substitution in proofs

If the variables in a proof are replaced by expressions, then the result is a proof again, as long as the
disjoint variable conditions hold (`Provable.subst`). So these conditions are strong enough. -/

namespace MM0.Core

/-! ### Sets of variables -/

namespace VarSet

variable {S : Sorts} {Γ : Ctx S b}

/-- Is the `i`th bound variable in a set? -/
instance : Membership Nat (VarSet Γ) := ⟨fun A i => A.bits.getLsbD i = true⟩

instance (i : Nat) (A : VarSet Γ) : Decidable (i ∈ A) := inferInstanceAs (Decidable (A.bits.getLsbD i = true))

theorem mem_def {A : VarSet Γ} : i ∈ A ↔ A.bits.getLsbD i = true := .rfl

theorem lt_of_mem {A : VarSet Γ} (h : i ∈ A) : i < b := BitVec.lt_of_getLsbD h

theorem ext_mem {A B : VarSet Γ} (h : ∀ i, i ∈ A ↔ i ∈ B) : A = B := by
  obtain ⟨A⟩ := A
  obtain ⟨B⟩ := B
  exact congrArg _ (BitVec.eq_of_getLsbD_eq fun i _ => Bool.eq_iff_iff.2 (h i))

@[simp] theorem not_mem_empty : i ∉ (∅ : VarSet Γ) := by
  show ¬ BitVec.getLsbD 0 i = true
  simp

@[simp] theorem mem_union {A B : VarSet Γ} : i ∈ A ∪ B ↔ i ∈ A ∨ i ∈ B := by
  show BitVec.getLsbD (A.bits ||| B.bits) i = true ↔ _
  simp [mem_def]

@[simp] theorem mem_inter {A B : VarSet Γ} : i ∈ A ∩ B ↔ i ∈ A ∧ i ∈ B := by
  show BitVec.getLsbD (A.bits &&& B.bits) i = true ↔ _
  simp [mem_def]

@[simp] theorem mem_last {s : BoundSort S} : i ∈ (last : VarSet (.bound Γ s)) ↔ i = b := by
  simp only [mem_def, last, BitVec.getLsbD_twoPow]
  simp; omega

@[simp] theorem mem_bound {s : BoundSort S} {A : VarSet Γ} : i ∈ (A.bound : VarSet (.bound Γ s)) ↔ i ∈ A := by
  simp only [mem_def, bound, BitVec.getLsbD_setWidth]
  have := @lt_of_mem _ _ _ i A
  simp only [mem_def] at this
  simp; intro h; have := this h; omega

@[simp] theorem mem_reg {A : VarSet Γ} : i ∈ (A.reg : VarSet (.reg Γ s ds)) ↔ i ∈ A := .rfl

@[simp] theorem mem_initReg {A : VarSet (.reg Γ s ds)} : i ∈ A.initReg ↔ i ∈ A := .rfl

theorem mem_initBound {s : BoundSort S} {A : VarSet (.bound Γ s)} : i ∈ A.initBound ↔ i < b ∧ i ∈ A := by
  simp [mem_def, initBound, BitVec.getLsbD_setWidth]

theorem hasLast_iff {s : BoundSort S} {A : VarSet (.bound Γ s)} : A.hasLast = true ↔ b ∈ A := .rfl

theorem disjoint_iff {A B : VarSet Γ} : A.Disjoint B ↔ ∀ i, i ∈ A → i ∉ B := by
  constructor
  · intro h i ha hb
    have : i ∈ A ∩ B := mem_inter.2 ⟨ha, hb⟩
    rw [show A ∩ B = ∅ from h] at this
    exact not_mem_empty this
  · intro h
    refine ext_mem fun i => ?_
    simpa using h i

theorem Disjoint.symm {A B : VarSet Γ} (h : A.Disjoint B) : B.Disjoint A :=
  disjoint_iff.2 fun i hb ha => disjoint_iff.1 h i ha hb

theorem Disjoint.mono {A A' B B' : VarSet Γ} (h : A.Disjoint B) (ha : ∀ i, i ∈ A' → i ∈ A) (hb : ∀ i, i ∈ B' → i ∈ B) :
    A'.Disjoint B' := disjoint_iff.2 fun i h1 h2 => disjoint_iff.1 h i (ha i h1) (hb i h2)

@[simp] theorem disjoint_union {A B C : VarSet Γ} : A.Disjoint (B ∪ C) ↔ A.Disjoint B ∧ A.Disjoint C := by
  simp only [disjoint_iff, mem_union, not_or]
  exact ⟨fun h => ⟨fun i ha => (h i ha).1, fun i ha => (h i ha).2⟩, fun h i ha => ⟨h.1 i ha, h.2 i ha⟩⟩

@[simp] theorem disjoint_empty {A : VarSet Γ} : A.Disjoint ∅ := disjoint_iff.2 fun _ _ => not_mem_empty

end VarSet

variable {T : Signature} {Γ : Ctx T.sorts b} {Δ : Ctx T.sorts k}

/-! ### Substituting twice -/

theorem Args.bvar_subst (σ : Args T Γ Δ) : {l : Nat} → {Θ : Ctx T.sorts l} → {s : T.sorts.Name} → (τ : Args T Δ Θ) → (x : BVar Θ s) →
    (Args.subst σ τ).bvar x = σ.bvar (τ.bvar x)
  | _, _, _, .bound _ _, .last => by simp [Args.subst, Args.bvar]
  | _, _, _, .bound τ _, .bound x => by simp [Args.subst, Args.bvar, bvar_subst σ τ x]
  | _, _, _, .reg τ _, .reg x => by simp [Args.subst, Args.bvar, bvar_subst σ τ x]

theorem Args.rvar_subst (σ : Args T Γ Δ) : {l : Nat} → {Θ : Ctx T.sorts l} → {s : T.sorts.Name} → (τ : Args T Δ Θ) → (x : RVar Θ s) →
    (Args.subst σ τ).rvar x = (τ.rvar x).subst σ
  | _, _, _, .reg _ _, .last => by simp [Args.subst, Args.rvar]
  | _, _, _, .bound τ _, .bound x => by simp [Args.subst, Args.rvar, rvar_subst σ τ x]
  | _, _, _, .reg τ _, .reg x => by simp [Args.subst, Args.rvar, rvar_subst σ τ x]

mutual

theorem Expr.subst_subst (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} (τ : Args T Δ Θ) {s : T.sorts.Name} :
    (e : Expr T Θ s) → (e.subst τ).subst σ = e.subst (Args.subst σ τ)
  | .bvar x => by simp [Expr.subst, Args.bvar_subst]
  | .rvar x => by simp [Expr.subst, Args.rvar_subst]
  | .app t es => by simp [Expr.subst, Args.subst_subst σ τ es]

theorem Args.subst_subst (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} (τ : Args T Δ Θ) {m : Nat} {Ξ : Ctx T.sorts m} :
    (es : Args T Θ Ξ) → Args.subst σ (Args.subst τ es) = Args.subst (Args.subst σ τ) es
  | .nil => by simp [Args.subst]
  | .bound es x => by simp [Args.subst, Args.subst_subst σ τ es, Args.bvar_subst]
  | .reg es e => by simp [Args.subst, Args.subst_subst σ τ es, Expr.subst_subst σ τ e]

end

theorem Formula.subst_subst (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} (τ : Args T Δ Θ) (A : Formula T Θ) :
    (A.subst τ).subst σ = A.subst (Args.subst σ τ) := by simp [Formula.subst, Expr.subst_subst]

theorem Args.init_subst (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} : (ds : List (DummySort T.sorts)) →
    (es : Args T Δ (Θ.dummies ds)) → Args.subst σ (es.init ds) = Args.init ds (Args.subst σ es)
  | [], _ => rfl
  | _ :: ds, .bound es _ => init_subst σ ds es

/-! ### The variables of the result -/

theorem Args.vars_bvar : {k : Nat} → {Δ : Ctx T.sorts k} → {s : T.sorts.Name} → (σ : Args T Γ Δ) → (x : BVar Δ s) →
    ∀ i, i ∈ (σ.bvar x).vars → i ∈ σ.vars
  | _, _, _, .bound _ _, .last, _, h => by simp [Args.vars]; exact .inr h
  | _, _, _, .bound σ _, .bound x, i, h => by simp [Args.vars]; exact .inl (vars_bvar σ x i h)
  | _, _, _, .reg σ _, .reg x, i, h => by simp [Args.vars]; exact .inl (vars_bvar σ x i h)

theorem Args.vars_rvar : {k : Nat} → {Δ : Ctx T.sorts k} → {s : T.sorts.Name} → (σ : Args T Γ Δ) → (x : RVar Δ s) →
    ∀ i, i ∈ (σ.rvar x).vars → i ∈ σ.vars
  | _, _, _, .reg _ _, .last, _, h => by simp [Args.vars]; exact .inr h
  | _, _, _, .bound σ _, .bound x, i, h => by simp [Args.vars]; exact .inl (vars_rvar σ x i h)
  | _, _, _, .reg σ _, .reg x, i, h => by simp [Args.vars]; exact .inl (vars_rvar σ x i h)

mutual

theorem Expr.vars_subst (σ : Args T Γ Δ) {s : T.sorts.Name} : (e : Expr T Δ s) → ∀ i, i ∈ (e.subst σ).vars → i ∈ σ.vars
  | .bvar x, i, h => by simp [Expr.subst, Expr.vars] at h; exact σ.vars_bvar x i h
  | .rvar x, i, h => by simp [Expr.subst] at h; exact σ.vars_rvar x i h
  | .app _ es, i, h => by simp [Expr.subst, Expr.vars] at h; exact Args.vars_subst σ es i h

theorem Args.vars_subst (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} : (es : Args T Δ Θ) → ∀ i, i ∈ (Args.subst σ es).vars → i ∈ σ.vars
  | .nil, i, h => by simp [Args.subst, Args.vars] at h
  | .bound es x, i, h => by
    simp [Args.subst, Args.vars] at h
    exact h.elim (Args.vars_subst σ es i) (σ.vars_bvar x i)
  | .reg es e, i, h => by
    simp [Args.subst, Args.vars] at h
    exact h.elim (Args.vars_subst σ es i) (Expr.vars_subst σ e i)

end

/-! ### Disjointness

If a variable does not occur in an expression, then its value does not occur in the result. -/

theorem Args.Avoids.bvar {A : VarSet Γ} : {k : Nat} → {Δ : Ctx T.sorts k} → {s : T.sorts.Name} → {σ : Args T Γ Δ} → {ds : VarSet Δ} →
    σ.Avoids A ds → (x : BVar Δ s) → x.vars.Disjoint ds → A.Disjoint (σ.bvar x).vars
  | _, _, _, .bound _ _, _, h, .last, hx => by
    refine h.1.resolve_left fun hl => ?_
    exact VarSet.disjoint_iff.1 hx _ (by simp [BVar.vars]) (VarSet.hasLast_iff.1 hl)
  | _, _, _, .bound σ _, _, h, .bound x, hx => by
    refine Args.Avoids.bvar (σ := σ) h.2 x (VarSet.disjoint_iff.2 fun i hi hd => ?_)
    exact VarSet.disjoint_iff.1 hx i (by simpa [BVar.vars] using hi) (VarSet.mem_initBound.1 hd).2
  | _, _, _, .reg σ _, _, h, .reg x, hx => by
    refine Args.Avoids.bvar (σ := σ) h x (VarSet.disjoint_iff.2 fun i hi hd => ?_)
    exact VarSet.disjoint_iff.1 hx i (by simpa [BVar.vars] using hi) hd

theorem Args.Disjoint.bvar_bvar : {k : Nat} → {Δ : Ctx T.sorts k} → {s t : T.sorts.Name} → {σ : Args T Γ Δ} → σ.Disjoint →
    (x : BVar Δ s) → (y : BVar Δ t) → x.vars.Disjoint y.vars → (σ.bvar x).vars.Disjoint (σ.bvar y).vars
  | _, _, _, _, .bound _ _, _, .last, .last, h => (VarSet.disjoint_iff.1 h _ (VarSet.mem_last.2 rfl) (VarSet.mem_last.2 rfl)).elim
  | _, _, _, _, .bound σ _, hσ, .last, .bound y, _ => (hσ.1.mono (σ.vars_bvar y) fun _ h => h).symm
  | _, _, _, _, .bound σ _, hσ, .bound x, .last, _ => hσ.1.mono (σ.vars_bvar x) fun _ h => h
  | _, _, _, _, .bound σ _, hσ, .bound x, .bound y, h =>
    Args.Disjoint.bvar_bvar (σ := σ) hσ.2 x y (by simpa [VarSet.disjoint_iff, BVar.vars] using h)
  | _, _, _, _, .reg σ _, hσ, .reg x, .reg y, h =>
    Args.Disjoint.bvar_bvar (σ := σ) hσ.2 x y (by simpa [VarSet.disjoint_iff, BVar.vars] using h)

theorem Args.Disjoint.bvar_rvar : {k : Nat} → {Δ : Ctx T.sorts k} → {s t : T.sorts.Name} → {σ : Args T Γ Δ} → σ.Disjoint →
    (x : BVar Δ s) → (p : RVar Δ t) → x.vars.Disjoint p.vars → (σ.bvar x).vars.Disjoint (σ.rvar p).vars
  | _, _, _, _, .bound σ _, hσ, .last, .bound p, _ => (hσ.1.mono (σ.vars_rvar p) fun _ h => h).symm
  | _, _, _, _, .bound σ _, hσ, .bound x, .bound p, h =>
    Args.Disjoint.bvar_rvar (σ := σ) hσ.2 x p (by simpa [VarSet.disjoint_iff, BVar.vars, RVar.vars] using h)
  | _, _, _, _, .reg _ _, hσ, .reg x, .last, h =>
    (hσ.1.bvar x (VarSet.disjoint_iff.2 fun i hi hd => VarSet.disjoint_iff.1 h i hi hd)).symm
  | _, _, _, _, .reg σ _, hσ, .reg x, .reg p, h =>
    Args.Disjoint.bvar_rvar (σ := σ) hσ.2 x p (by simpa [VarSet.disjoint_iff, BVar.vars, RVar.vars] using h)

mutual

theorem Args.Disjoint.expr {σ : Args T Γ Δ} (hσ : σ.Disjoint) {s t : T.sorts.Name} (x : BVar Δ s) :
    (e : Expr T Δ t) → x.vars.Disjoint e.vars → (σ.bvar x).vars.Disjoint (e.subst σ).vars
  | .bvar y, h => by simp only [Expr.subst, Expr.vars] at h ⊢; exact hσ.bvar_bvar x y h
  | .rvar p, h => by simp only [Expr.subst, Expr.vars] at h ⊢; exact hσ.bvar_rvar x p h
  | .app _ es, h => by simp only [Expr.subst, Expr.vars] at h ⊢; exact Args.Disjoint.args hσ x es h

theorem Args.Disjoint.args {σ : Args T Γ Δ} (hσ : σ.Disjoint) {s : T.sorts.Name} (x : BVar Δ s) {l : Nat} {Θ : Ctx T.sorts l} :
    (es : Args T Δ Θ) → x.vars.Disjoint es.vars → (σ.bvar x).vars.Disjoint (Args.subst σ es).vars
  | .nil, _ => by simp [Args.subst, Args.vars]
  | .bound es y, h => by
    simp only [Args.subst, Args.vars, VarSet.disjoint_union] at h ⊢
    exact ⟨Args.Disjoint.args hσ x es h.1, hσ.bvar_bvar x y h.2⟩
  | .reg es e, h => by
    simp only [Args.subst, Args.vars, VarSet.disjoint_union] at h ⊢
    exact ⟨Args.Disjoint.args hσ x es h.1, Args.Disjoint.expr hσ x e h.2⟩

end

theorem Args.Avoids.subst {σ : Args T Γ Δ} (hσ : σ.Disjoint) {s : T.sorts.Name} (e : Expr T Δ s) : {l : Nat} → {Θ : Ctx T.sorts l} →
    {τ : Args T Δ Θ} → {ds : VarSet Θ} → τ.Avoids e.vars ds → (Args.subst σ τ).Avoids (e.subst σ).vars ds
  | _, _, .nil, _, _ => by simp [Args.subst, Args.Avoids]
  | _, _, .bound τ x, _, h => by
    simp only [Args.subst, Args.Avoids]
    exact ⟨h.1.imp_right fun h => (hσ.expr x e h.symm).symm, Args.Avoids.subst (τ := τ) hσ e h.2⟩
  | _, _, .reg τ _, _, h => by
    simp only [Args.subst, Args.Avoids]
    exact Args.Avoids.subst (τ := τ) hσ e h

/-- The disjoint variable conditions are kept when a proof is used for other expressions. -/
theorem Args.Disjoint.subst {σ : Args T Γ Δ} (hσ : σ.Disjoint) : {l : Nat} → {Θ : Ctx T.sorts l} → {τ : Args T Δ Θ} →
    τ.Disjoint → (Args.subst σ τ).Disjoint
  | _, _, .nil, _ => by simp [Args.subst, Args.Disjoint]
  | _, _, .bound τ x, h => by
    simp only [Args.subst, Args.Disjoint]
    exact ⟨(hσ.args x τ h.1.symm).symm, Args.Disjoint.subst (τ := τ) hσ h.2⟩
  | _, _, .reg τ e, h => by
    simp only [Args.subst, Args.Disjoint]
    exact ⟨h.1.subst hσ e, Args.Disjoint.subst (τ := τ) hσ h.2⟩

theorem Args.Fresh.subst {σ : Args T Γ Δ} (hσ : σ.Disjoint) {l : Nat} {Θ : Ctx T.sorts l} : (ds : List (DummySort T.sorts)) →
    {es : Args T Δ (Θ.dummies ds)} → es.Fresh ds → Args.Fresh ds (Args.subst σ es)
  | [], _, _ => trivial
  | _ :: ds, .bound es x, h => by
    simp only [Args.subst]
    exact ⟨(hσ.args x es h.1.symm).symm, Args.Fresh.subst hσ ds h.2⟩

/-! ### Proofs -/

variable {E : Theory T}

mutual

theorem Conv.subst {σ : Args T Γ Δ} (hσ : σ.Disjoint) {s : T.sorts.Name} {e e' : Expr T Δ s} : Conv E e e' → Conv E (e.subst σ) (e'.subst σ)
  | .refl => .refl
  | .symm h => .symm (h.subst hσ)
  | .trans h h' => .trans (h.subst hσ) (h'.subst hσ)
  | .cong h => by simp only [Expr.subst]; exact .cong (h.subst hσ)
  | .unfold d isDef es fresh => by
    rw [Expr.subst_subst, Expr.subst, Args.init_subst]
    exact .unfold d isDef (Args.subst σ es) (fresh.subst hσ)

theorem ConvArgs.subst {σ : Args T Γ Δ} (hσ : σ.Disjoint) {l : Nat} {Θ : Ctx T.sorts l} {es es' : Args T Δ Θ} :
    ConvArgs E es es' → ConvArgs E (Args.subst σ es) (Args.subst σ es')
  | .nil => by simp only [Args.subst]; exact .nil
  | .bound h => by simp only [Args.subst]; exact .bound (h.subst hσ)
  | .reg h h' => by simp only [Args.subst]; exact .reg (h.subst hσ) (h'.subst hσ)

end

/-- Replace the variables in a proof. -/
theorem Provable.subst {σ : Args T Γ Δ} (hσ : σ.Disjoint) {H : List (Formula T Δ)} {A : Formula T Δ} (h : Provable E H A) :
    Provable E (H.map (·.subst σ)) (A.subst σ) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | thm isThm es disjoint _ ih =>
    rw [Formula.subst_subst]
    exact .thm isThm (Args.subst σ es) (hσ.subst disjoint) fun h m => Formula.subst_subst σ es h ▸ ih h m
  | conv h _ ih => exact .conv (h.subst hσ) ih

/-- Replace the hypotheses in a proof by their proofs. -/
theorem Provable.cut {H H' : List (Formula T Γ)} {A : Formula T Γ} (h : Provable E H A) (hs : ∀ B ∈ H, Provable E H' B) :
    Provable E H' A := by
  induction h with
  | hyp h => exact hs _ h
  | thm isThm es disjoint _ ih => exact .thm isThm es disjoint ih
  | conv h _ ih => exact .conv h ih

end MM0.Core
