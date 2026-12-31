import MM0.Core.Proof.Axioms
import MM0.Core.Proof.Model

/-! # Only valid theorems can be proved

If the axioms and definitions of a theory are valid in a model, then everything that can be proved is valid
in it too (`Proves.valid`). So a theorem that is not valid in some model has no proof. This is how to show
that axioms do not contradict each other: see `Example/Logic/Model`. -/

namespace MM0.Core

variable {T : Signature} {M : Model T} {Γ : Ctx T.sorts b}

/-! ### Substitution

The value after a substitution is the value of the original expression, for other values of the variables. -/

theorem Args.eval_bvar (η : Env M.Value Γ) : {k : Nat} → {Δ : Ctx T.sorts k} → {s : T.sorts.Name} → (σ : Args T Γ Δ) → (x : BVar Δ s) →
    (Args.eval M η σ).bvar x = η.bvar (σ.bvar x)
  | _, _, _, .bound _ _, .last => by simp [Args.eval, Args.bvar, Env.bvar]
  | _, _, _, .bound σ _, .bound x => by simp [Args.eval, Args.bvar, Env.bvar, eval_bvar η σ x]
  | _, _, _, .reg σ _, .reg x => by simp [Args.eval, Args.bvar, Env.bvar, eval_bvar η σ x]

theorem Args.eval_rvar (η : Env M.Value Γ) : {k : Nat} → {Δ : Ctx T.sorts k} → {s : T.sorts.Name} → (σ : Args T Γ Δ) → (x : RVar Δ s) →
    (Args.eval M η σ).rvar x = (σ.rvar x).eval M η
  | _, _, _, .reg _ _, .last => by simp [Args.eval, Args.rvar, Env.rvar]
  | _, _, _, .bound σ _, .bound x => by simp [Args.eval, Args.rvar, Env.rvar, eval_rvar η σ x]
  | _, _, _, .reg σ _, .reg x => by simp [Args.eval, Args.rvar, Env.rvar, eval_rvar η σ x]

mutual

theorem Expr.eval_subst (η : Env M.Value Γ) {k : Nat} {Δ : Ctx T.sorts k} (σ : Args T Γ Δ) {s : T.sorts.Name} :
    (e : Expr T Δ s) → (e.subst σ).eval M η = e.eval M (Args.eval M η σ)
  | .bvar x => by simp only [Expr.subst, Expr.eval]; rw [Args.eval_bvar]
  | .rvar x => by simp [Expr.subst, Expr.eval, Args.eval_rvar]
  | .app t es => by simp [Expr.subst, Expr.eval, Args.eval_subst η σ es]

theorem Args.eval_subst (η : Env M.Value Γ) {k : Nat} {Δ : Ctx T.sorts k} (σ : Args T Γ Δ) {l : Nat} {Θ : Ctx T.sorts l} :
    (es : Args T Δ Θ) → Args.eval M η (Args.subst σ es) = Args.eval M (Args.eval M η σ) es
  | .nil => by simp [Args.subst, Args.eval]
  | .bound es x => by simp [Args.subst, Args.eval, Args.eval_subst η σ es, Args.eval_bvar]
  | .reg es e => by simp [Args.subst, Args.eval, Args.eval_subst η σ es, Expr.eval_subst η σ e]

end

theorem Formula.holds_subst {η : Env M.Value Γ} {Δ : Ctx T.sorts k} {σ : Args T Γ Δ} {A : Formula T Δ} :
    (A.subst σ).Holds M η ↔ A.Holds M (Args.eval M η σ) := by simp [Formula.Holds, Formula.subst, Expr.eval_subst]

theorem Args.eval_init (η : Env M.Value Γ) {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) → (es : Args T Γ (Δ.dummies ds)) →
    Args.eval M η (es.init ds) = (Args.eval M η es).init ds
  | [], _ => rfl
  | _ :: ds, .bound es _ => eval_init η ds es

/-! ### Disjointness

If a variable does not occur in an expression, then the value of the expression does not depend on its name. -/

theorem Env.Fresh.bvar {a : VarName T.sorts} : {b : Nat} → {Γ : Ctx T.sorts b} → {s : T.sorts.Name} → {η : Env M.Value Γ} →
    η.Fresh M.Fresh a → (x : BVar Γ s) → a ≠ ⟨s, η.bvar x⟩
  | _, _, _, .bound _ _, h, .last => h.2
  | _, _, _, .bound η _, h, .bound x => Env.Fresh.bvar (η := η) h.1 x
  | _, _, _, .reg η _, h, .reg x => Env.Fresh.bvar (η := η) h.1 x

theorem Env.Fresh.rvar {a : VarName T.sorts} : {b : Nat} → {Γ : Ctx T.sorts b} → {s : T.sorts.Name} → {η : Env M.Value Γ} →
    η.Fresh M.Fresh a → (x : RVar Γ s) → M.Fresh a (η.rvar x)
  | _, _, _, .reg _ _, h, .last => h.2
  | _, _, _, .bound η _, h, .bound x => Env.Fresh.rvar (η := η) h.1 x
  | _, _, _, .reg η _, h, .reg x => Env.Fresh.rvar (η := η) h.1 x

theorem Env.Avoids.bvar {u : M.Value t} : {b : Nat} → {Γ : Ctx T.sorts b} → {s : T.sorts.Name} → {η : Env M.Value Γ} → {ds : VarSet Γ} →
    η.Avoids M u ds → (x : BVar Γ s) → x.vars.Disjoint ds → M.Fresh ⟨s, η.bvar x⟩ u
  | _, _, _, .bound _ _, _, h, .last, hx =>
    h.1.resolve_left fun hl => VarSet.disjoint_iff.1 hx _ (VarSet.mem_last.2 rfl) (VarSet.hasLast_iff.1 hl)
  | _, _, _, .bound η _, _, h, .bound x, hx =>
    Env.Avoids.bvar (η := η) h.2 x <| VarSet.disjoint_iff.2 fun i hi hd =>
      VarSet.disjoint_iff.1 hx i (VarSet.mem_bound.2 hi) (VarSet.mem_initBound.1 hd).2
  | _, _, _, .reg η _, _, h, .reg x, hx =>
    Env.Avoids.bvar (η := η) h x <| VarSet.disjoint_iff.2 fun i hi hd => VarSet.disjoint_iff.1 hx i hi hd

theorem Env.Disjoint.bvar_bvar : {b : Nat} → {Γ : Ctx T.sorts b} → {s t : T.sorts.Name} → {η : Env M.Value Γ} → η.Disjoint M →
    (x : BVar Γ s) → (y : BVar Γ t) → x.vars.Disjoint y.vars → VarName.mk s (η.bvar x) ≠ ⟨t, η.bvar y⟩
  | _, _, _, _, .bound _ _, _, .last, .last, h => (VarSet.disjoint_iff.1 h _ (VarSet.mem_last.2 rfl) (VarSet.mem_last.2 rfl)).elim
  | _, _, _, _, .bound _ _, hη, .last, .bound y, _ => hη.1.bvar y
  | _, _, _, _, .bound _ _, hη, .bound x, .last, _ => (hη.1.bvar x).symm
  | _, _, _, _, .bound η _, hη, .bound x, .bound y, h =>
    Env.Disjoint.bvar_bvar (η := η) hη.2 x y (by simpa [VarSet.disjoint_iff, BVar.vars] using h)
  | _, _, _, _, .reg η _, hη, .reg x, .reg y, h =>
    Env.Disjoint.bvar_bvar (η := η) hη.2 x y (by simpa [VarSet.disjoint_iff, BVar.vars] using h)

theorem Env.Disjoint.bvar_rvar : {b : Nat} → {Γ : Ctx T.sorts b} → {s t : T.sorts.Name} → {η : Env M.Value Γ} → η.Disjoint M →
    (x : BVar Γ s) → (p : RVar Γ t) → x.vars.Disjoint p.vars → M.Fresh ⟨s, η.bvar x⟩ (η.rvar p)
  | _, _, _, _, .bound _ _, hη, .last, .bound p, _ => hη.1.rvar p
  | _, _, _, _, .bound η _, hη, .bound x, .bound p, h =>
    Env.Disjoint.bvar_rvar (η := η) hη.2 x p (by simpa [VarSet.disjoint_iff, BVar.vars, RVar.vars] using h)
  | _, _, _, _, .reg _ _, hη, .reg x, .last, h =>
    hη.1.bvar x (VarSet.disjoint_iff.2 fun i hi hd => VarSet.disjoint_iff.1 h i hi hd)
  | _, _, _, _, .reg η _, hη, .reg x, .reg p, h =>
    Env.Disjoint.bvar_rvar (η := η) hη.2 x p (by simpa [VarSet.disjoint_iff, BVar.vars, RVar.vars] using h)

mutual

theorem Env.Disjoint.expr {η : Env M.Value Γ} (hη : η.Disjoint M) {s t : T.sorts.Name} (x : BVar Γ s) :
    (e : Expr T Γ t) → x.vars.Disjoint e.vars → M.Fresh ⟨s, η.bvar x⟩ (e.eval M η)
  | .bvar y, h => by simp only [Expr.vars, Expr.eval] at h ⊢; exact M.fresh_var (hη.bvar_bvar x y h)
  | .rvar p, h => by simp only [Expr.vars, Expr.eval] at h ⊢; exact hη.bvar_rvar x p h
  | .app _ es, h => by simp only [Expr.vars, Expr.eval] at h ⊢; exact M.fresh_term (Env.Disjoint.args hη x es h)

theorem Env.Disjoint.args {η : Env M.Value Γ} (hη : η.Disjoint M) {s : T.sorts.Name} (x : BVar Γ s) {k : Nat} {Δ : Ctx T.sorts k} :
    (es : Args T Γ Δ) → x.vars.Disjoint es.vars → (Args.eval M η es).Fresh M.Fresh ⟨s, η.bvar x⟩
  | .nil, _ => by simp [Args.eval, Env.Fresh]
  | .bound es y, h => by
    simp only [Args.vars, VarSet.disjoint_union, Args.eval] at h ⊢
    exact ⟨Env.Disjoint.args hη x es h.1, hη.bvar_bvar x y h.2⟩
  | .reg es e, h => by
    simp only [Args.vars, VarSet.disjoint_union, Args.eval] at h ⊢
    exact ⟨Env.Disjoint.args hη x es h.1, Env.Disjoint.expr hη x e h.2⟩

end

theorem Args.Avoids.eval {η : Env M.Value Γ} (hη : η.Disjoint M) {s : T.sorts.Name} (e : Expr T Γ s) : {k : Nat} → {Δ : Ctx T.sorts k} →
    {es : Args T Γ Δ} → {ds : VarSet Δ} → es.Avoids e.vars ds → (Args.eval M η es).Avoids M (e.eval M η) ds
  | _, _, .nil, _, _ => by simp [Args.eval, Env.Avoids]
  | _, _, .bound es x, _, h => by
    simp only [Args.eval]
    exact ⟨h.1.imp_right fun h => hη.expr x e h.symm, Args.Avoids.eval (es := es) hη e h.2⟩
  | _, _, .reg es _, _, h => by
    simp only [Args.eval]
    exact Args.Avoids.eval (es := es) hη e h

theorem Args.Disjoint.eval {η : Env M.Value Γ} (hη : η.Disjoint M) : {k : Nat} → {Δ : Ctx T.sorts k} → {es : Args T Γ Δ} →
    es.Disjoint → (Args.eval M η es).Disjoint M
  | _, _, .nil, _ => by simp [Args.eval, Env.Disjoint]
  | _, _, .bound es x, h => by
    simp only [Args.eval]
    exact ⟨hη.args x es h.1.symm, Args.Disjoint.eval (es := es) hη h.2⟩
  | _, _, .reg es e, h => by
    simp only [Args.eval]
    exact ⟨h.1.eval hη e, Args.Disjoint.eval (es := es) hη h.2⟩

theorem Args.Fresh.eval {η : Env M.Value Γ} (hη : η.Disjoint M) {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) →
    {es : Args T Γ (Δ.dummies ds)} → es.Fresh ds → (Args.eval M η es).FreshDummies M ds
  | [], _, _ => trivial
  | _ :: ds, .bound es x, h => by
    simp only [Args.eval]
    exact ⟨hη.args x es h.1.symm, Args.Fresh.eval hη ds h.2⟩

/-! ### Dummy variables -/

/-- All names after some number are new. -/
theorem Env.finite : {b : Nat} → {Γ : Ctx T.sorts b} → (η : Env M.Value Γ) →
    ∃ n, ∀ x : VarName T.sorts, n ≤ x.index → η.Fresh M.Fresh x
  | _, _, .nil => ⟨0, fun _ _ => trivial⟩
  | _, _, .bound η i => by
    obtain ⟨n, h⟩ := finite η
    refine ⟨max n (i + 1), fun x hx => ⟨h x (by omega), ?_⟩⟩
    rintro rfl
    simp only at hx
    omega
  | _, _, .reg η u => by
    obtain ⟨n, h⟩ := finite η
    obtain ⟨m, h'⟩ := M.finite u
    exact ⟨max n m, fun x hx => ⟨h x (by omega), h' x (by omega)⟩⟩

/-- There are always names for dummy variables. -/
theorem Env.Disjoint.extend {η : Env M.Value Γ} (hη : η.Disjoint M) : (ds : List (DummySort T.sorts)) →
    ∃ η' : Env M.Value (Γ.dummies ds), η'.init ds = η ∧ η'.Disjoint M
  | [] => ⟨η, rfl, hη⟩
  | s :: ds => by
    obtain ⟨η', init, hη'⟩ := extend hη ds
    obtain ⟨n, fresh⟩ := η'.finite
    exact ⟨.bound η' n, init, fresh ⟨s.sort, n⟩ (Nat.le_refl n), hη'⟩

theorem Env.bvar_init {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) → (η : Env M.Value (Δ.dummies ds)) → (x : BVar Δ s) →
    η.bvar (x.dummies ds) = (η.init ds).bvar x
  | [], _, _ => rfl
  | _ :: ds, .bound η _, x => bvar_init ds η x

theorem Env.rvar_init {Δ : Ctx T.sorts k} : (ds : List (DummySort T.sorts)) → (η : Env M.Value (Δ.dummies ds)) → (x : RVar Δ s) →
    η.rvar (x.dummies ds) = (η.init ds).rvar x
  | [], _, _ => rfl
  | _ :: ds, .bound η _, x => rvar_init ds η x

theorem Args.eval_ofVars (η : Env M.Value Γ) : {k : Nat} → (Δ : Ctx T.sorts k) → (f : ∀ {s}, BVar Δ s → BVar Γ s) →
    (g : ∀ {s}, RVar Δ s → RVar Γ s) → (θ : Env M.Value Δ) → (∀ {s} (x : BVar Δ s), η.bvar (f x) = θ.bvar x) →
    (∀ {s} (x : RVar Δ s), η.rvar (g x) = θ.rvar x) → Args.eval M η (.ofVars Δ f g) = θ
  | _, .nil, _, _, .nil, _, _ => by simp [Args.ofVars, Args.eval]
  | _, .bound Δ _, f, g, .bound θ i, hf, hg => by
    simp only [Args.ofVars, Args.eval]
    rw [eval_ofVars η Δ (f ·.bound) (g ·.bound) θ (fun x => hf x.bound) (fun x => hg x.bound), hf .last]; rfl
  | _, .reg Δ _ _, f, g, .reg θ u, hf, hg => by
    simp only [Args.ofVars, Args.eval, Expr.eval]
    rw [eval_ofVars η Δ (f ·.reg) (g ·.reg) θ (fun x => hf x.reg) (fun x => hg x.reg), hg .last]; rfl

theorem Args.eval_weaken {Δ : Ctx T.sorts k} (ds : List (DummySort T.sorts)) (η : Env M.Value (Δ.dummies ds)) :
    Args.eval M η (.weaken ds) = η.init ds :=
  eval_ofVars η Δ _ _ _ (Env.bvar_init ds η) (Env.rvar_init ds η)

/-! ### The main result -/

variable {E : Theory T}

mutual

/-- Unfolding definitions does not change the value. -/
theorem Conv.eval_eq (hM : M.Of E) {η : Env M.Value Γ} (hη : η.Disjoint M) {s : T.sorts.Name} {e e' : Expr T Γ s} :
    Conv E e e' → e.eval M η = e'.eval M η
  | .refl => rfl
  | .symm h => (h.eval_eq hM hη).symm
  | .trans h h' => (h.eval_eq hM hη).trans (h'.eval_eq hM hη)
  | .cong h => by simp only [Expr.eval]; rw [h.eval_eq hM hη]
  | .unfold d isDef es fresh => by
    rw [Expr.eval_subst, Expr.eval, Args.eval_init]
    exact hM.defs isDef _ (fresh.eval hη)

theorem ConvArgs.eval_eq (hM : M.Of E) {η : Env M.Value Γ} (hη : η.Disjoint M) {k : Nat} {Δ : Ctx T.sorts k} {es es' : Args T Γ Δ} :
    ConvArgs E es es' → Args.eval M η es = Args.eval M η es'
  | .nil => rfl
  | .bound h => by simp only [Args.eval]; rw [h.eval_eq hM hη]
  | .reg h h' => by simp only [Args.eval]; rw [h.eval_eq hM hη, h'.eval_eq hM hη]

end

/-- If the hypotheses are true, then everything that is proved from them is true. -/
theorem Provable.holds (hM : M.Of E) {η : Env M.Value Γ} (hη : η.Disjoint M) {H : List (Formula T Γ)} {A : Formula T Γ}
    (h : Provable E H A) (hyps : ∀ B ∈ H, B.Holds M η) : A.Holds M η := by
  induction h with
  | hyp h => exact hyps _ h
  | thm isThm es disjoint _ ih =>
    exact Formula.holds_subst.2 <| hM.thms isThm _ (disjoint.eval hη) fun h m => Formula.holds_subst.1 (ih h m)
  | conv h _ ih =>
    rw [Formula.Holds, h.eval_eq hM hη]
    exact ih

/-- Everything that follows from valid axioms and definitions is valid. -/
theorem Proves.valid (hM : M.Of E) {A : ThmType T} : Proves E A → A.Valid M
  | ⟨ds, _, h⟩ => fun η hη hyps => by
    obtain ⟨η, rfl, hη'⟩ := hη.extend ds
    have weaken (B : Formula T A.args) : (B.subst (.weaken ds)).Holds M η ↔ B.Holds M (η.init ds) := by
      rw [Formula.holds_subst, Args.eval_weaken]
    refine (weaken _).1 (h.holds hM hη' fun B hB => ?_)
    obtain ⟨B, m, rfl⟩ := List.mem_map.1 hB
    exact (weaken B).2 (hyps B m)

/-- If the axioms of a specification are valid, and the definitions of a development that implements it, then
all of its theorems and lemmas are valid. -/
theorem Implements.valid {F : Theory T} {S : Spec T F} (h : Implements S E) (hM : M.Of (E.onlyAxioms S)) (isThm : E.hasThm x A) :
    A.Valid M := (h.proves_from_axioms isThm).valid hM

end MM0.Core
