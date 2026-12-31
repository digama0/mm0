import MM0.Core.Proof.Substitution

/-! # Everything follows from the axioms

A proof can use theorems that were proved before, and lemmas that are not in the specification. This shows
that they are not needed: every theorem can be proved from the axioms and definitions alone
(`Implements.proves_from_axioms`). So the axioms and definitions are the only things to look at if you want
to know what a theorem depends on.

The definitions include the ones that are not in the specification. They are needed: see `Example/Rename`. -/

namespace MM0.Core

variable {T : Signature}

/-! ### Fresh variables

If the proof of a theorem is copied to the places where the theorem is used, then its dummy variables have
to be replaced by new ones. -/

/-- There are variables of the given sorts that are different from each other, and not in the set `A`. -/
inductive FreshVars {Γ : Ctx T.sorts b} : VarSet Γ → List (DummySort T.sorts) → Prop where
  | nil : FreshVars A []
  | cons (x : BVar Γ s.sort) : A.Disjoint x.vars → FreshVars (A ∪ x.vars) ds → FreshVars A (s :: ds)

namespace FreshVars

variable {Γ : Ctx T.sorts b}

theorem mono {A A' : VarSet Γ} (h : FreshVars A ds) (le : ∀ i, i ∈ A' → i ∈ A) : FreshVars A' ds := by
  induction h generalizing A' with
  | nil => exact .nil
  | cons x hx _ ih =>
    refine .cons x (hx.mono le fun _ h => h) (ih fun i hi => ?_)
    simp only [VarSet.mem_union] at hi ⊢
    exact hi.imp_left (le i)

theorem left {A : VarSet Γ} : {ds : List (DummySort T.sorts)} → FreshVars A (ds ++ ds') → FreshVars A ds
  | [], _ => .nil
  | _ :: _, .cons x hx h => .cons x hx h.left

theorem right {A : VarSet Γ} : {ds : List (DummySort T.sorts)} → FreshVars A (ds ++ ds') → FreshVars A ds'
  | [], h => h
  | _ :: _, .cons _ _ h => h.right.mono fun _ hi => VarSet.mem_union.2 (.inl hi)

/-- Use the first variables as the values of dummy variables. The others are still new after that. -/
theorem extend {Δ : Ctx T.sorts k} {σ : Args T Γ Δ} (hσ : σ.Disjoint) : {ds : List (DummySort T.sorts)} → {A : VarSet Γ} →
    (∀ i, i ∈ σ.vars → i ∈ A) → FreshVars A (ds ++ ds') →
    ∃ (τ : Args T Γ (Δ.dummies ds)) (A' : VarSet Γ), τ.init ds = σ ∧ τ.Disjoint ∧
      (∀ i, i ∈ τ.vars → i ∈ A') ∧ (∀ i, i ∈ A → i ∈ A') ∧ FreshVars A' ds' ∧
      -- The variables are not in `A`
      ∀ B : VarSet Γ, (∀ i, i ∈ B → i ∈ A) → σ.vars.Disjoint B → τ.vars.Disjoint B
  | [], A, le, h => ⟨σ, A, rfl, hσ, le, fun _ h => h, h, fun _ _ h => h⟩
  | _ :: _, A, le, .cons x hx h => by
    have inl i (h : i ∈ A) : i ∈ A ∪ x.vars := VarSet.mem_union.2 (.inl h)
    have inr i (h : i ∈ x.vars) : i ∈ A ∪ x.vars := VarSet.mem_union.2 (.inr h)
    obtain ⟨τ, A', init, disjoint, hτ, hA, fresh, avoids⟩ := extend hσ (fun i hi => inl i (le i hi)) h
    refine ⟨.bound τ x, A', init, ⟨avoids x.vars inr (hx.mono le fun _ h => h), disjoint⟩, fun i hi => ?_,
      fun i hi => hA i (inl i hi), fresh, fun B hB hσB => ?_⟩
    · simp only [Args.vars, VarSet.mem_union] at hi
      exact hi.elim (hτ i) fun h => hA i (inr i h)
    · refine VarSet.Disjoint.symm ?_
      simp only [Args.vars, VarSet.disjoint_union]
      exact ⟨(avoids B (fun i hi => inl i (hB i hi)) hσB).symm, hx.mono hB fun _ h => h⟩

end FreshVars

/-! ### Dummy variables as arguments

The arguments of a theorem are also the values of themselves, in the context with dummy variables. -/

variable {Γ : Ctx T.sorts b} {Δ : Ctx T.sorts k}

theorem BVar.mem_dummies {x : BVar Δ s} : (ds : List (DummySort T.sorts)) → (i ∈ (x.dummies ds).vars ↔ i ∈ x.vars)
  | [] => .rfl
  | _ :: ds => VarSet.mem_bound.trans (mem_dummies ds)

theorem RVar.mem_dummies {x : RVar Δ s} : (ds : List (DummySort T.sorts)) → (i ∈ (x.dummies ds).vars ↔ i ∈ x.vars)
  | [] => .rfl
  | _ :: ds => VarSet.mem_bound.trans (mem_dummies ds)

section

/-- Variables with the same bits in a larger context. -/
private structure Renames (f : ∀ {s}, BVar Δ s → BVar Γ s) (g : ∀ {s}, RVar Δ s → RVar Γ s) : Prop where
  bvar {s} (x : BVar Δ s) : i ∈ (f x).vars ↔ i ∈ x.vars
  rvar {s} (x : RVar Δ s) : i ∈ (g x).vars ↔ i ∈ x.vars

private theorem Renames.ofVars_vars {Γ : Ctx T.sorts b} : {k : Nat} → {Δ : Ctx T.sorts k} → {f : ∀ {s}, BVar Δ s → BVar Γ s} →
    {g : ∀ {s}, RVar Δ s → RVar Γ s} → Renames f g → ∀ i, i ∈ (Args.ofVars Δ f g).vars → i < k
  | _, .nil, _, _, _, i, h => by simp [Args.ofVars, Args.vars] at h
  | _, .bound Δ _, f, g, r, i, h => by
    simp only [Args.ofVars, Args.vars, VarSet.mem_union] at h
    have r' : Renames (Δ := Δ) (f ·.bound) (g ·.bound) :=
      ⟨fun x => (r.bvar _).trans VarSet.mem_bound, fun x => (r.rvar _).trans VarSet.mem_bound⟩
    obtain h | h := h
    · exact Nat.lt_succ_of_lt (r'.ofVars_vars i h)
    · exact VarSet.lt_of_mem ((r.bvar _).1 h)
  | _, .reg Δ _ _, f, g, r, i, h => by
    simp only [Args.ofVars, Args.vars, VarSet.mem_union, Expr.vars] at h
    have r' : Renames (Δ := Δ) (f ·.reg) (g ·.reg) := ⟨fun x => (r.bvar _).trans VarSet.mem_reg, fun x => (r.rvar _).trans VarSet.mem_reg⟩
    obtain h | h := h
    · exact r'.ofVars_vars i h
    · exact VarSet.lt_of_mem ((r.rvar _).1 h)

private theorem Renames.avoids {Γ : Ctx T.sorts b} {A : VarSet Γ} : {k : Nat} → {Δ : Ctx T.sorts k} → {f : ∀ {s}, BVar Δ s → BVar Γ s} →
    {g : ∀ {s}, RVar Δ s → RVar Γ s} → Renames f g → {ds : VarSet Δ} → (∀ i, i < k → i ∈ A → i ∈ ds) →
    (Args.ofVars Δ f g).Avoids A ds
  | _, .nil, _, _, _, _, _ => trivial
  | k + 1, .bound Δ _, f, g, r, ds, h => by
    have r' : Renames (Δ := Δ) (f ·.bound) (g ·.bound) :=
      ⟨fun x => (r.bvar _).trans VarSet.mem_bound, fun x => (r.rvar _).trans VarSet.mem_bound⟩
    refine ⟨?_, r'.avoids fun i hi hA => VarSet.mem_initBound.2 ⟨hi, h i (Nat.lt_succ_of_lt hi) hA⟩⟩
    by_cases hk : k ∈ A
    · exact .inl (h k (Nat.lt_succ_self k) hk)
    · refine .inr (VarSet.disjoint_iff.2 fun i hA hi => ?_)
      cases VarSet.mem_last.1 ((r.bvar _).1 hi)
      exact hk hA
  | _, .reg Δ _ _, f, g, r, ds, h => by
    have r' : Renames (Δ := Δ) (f ·.reg) (g ·.reg) := ⟨fun x => (r.bvar _).trans VarSet.mem_reg, fun x => (r.rvar _).trans VarSet.mem_reg⟩
    exact r'.avoids (ds := ds.initReg) h

private theorem Renames.disjoint {Γ : Ctx T.sorts b} : {k : Nat} → {Δ : Ctx T.sorts k} → {f : ∀ {s}, BVar Δ s → BVar Γ s} →
    {g : ∀ {s}, RVar Δ s → RVar Γ s} → Renames f g → (Args.ofVars Δ f g).Disjoint
  | _, .nil, _, _, _ => trivial
  | k + 1, .bound Δ _, f, g, r => by
    have r' : Renames (Δ := Δ) (f ·.bound) (g ·.bound) :=
      ⟨fun x => (r.bvar _).trans VarSet.mem_bound, fun x => (r.rvar _).trans VarSet.mem_bound⟩
    refine ⟨VarSet.disjoint_iff.2 fun i hi hl => ?_, r'.disjoint⟩
    cases VarSet.mem_last.1 ((r.bvar _).1 hl)
    exact Nat.lt_irrefl _ (r'.ofVars_vars _ hi)
  | _, .reg Δ _ _, f, g, r => by
    have r' : Renames (Δ := Δ) (f ·.reg) (g ·.reg) := ⟨fun x => (r.bvar _).trans VarSet.mem_reg, fun x => (r.rvar _).trans VarSet.mem_reg⟩
    refine ⟨r'.avoids fun i _ hi => ?_, r'.disjoint⟩
    simp only [Expr.vars] at hi
    exact (r.rvar _).1 hi

private theorem Renames.dummies (Δ : Ctx T.sorts k) (ds : List (DummySort T.sorts)) :
    Renames (Δ := Δ) (Γ := Δ.dummies ds) (·.dummies ds) (·.dummies ds) :=
  ⟨fun _ => BVar.mem_dummies ds, fun _ => RVar.mem_dummies ds⟩

end

theorem Args.bvar_ofVars {Γ : Ctx T.sorts b} : {k : Nat} → {Δ : Ctx T.sorts k} → {s : T.sorts.Name} → (f : ∀ {s}, BVar Δ s → BVar Γ s) →
    (g : ∀ {s}, RVar Δ s → RVar Γ s) → (x : BVar Δ s) → (Args.ofVars Δ f g).bvar x = f x
  | _, _, _, _, _, .last => rfl
  | _, _, _, f, g, .bound x => bvar_ofVars (f ·.bound) (g ·.bound) x
  | _, _, _, f, g, .reg x => bvar_ofVars (f ·.reg) (g ·.reg) x

theorem Args.weaken_disjoint (ds : List (DummySort T.sorts)) : (Args.weaken ds : Args T (Δ.dummies ds) Δ).Disjoint :=
  (Renames.dummies Δ ds).disjoint

/-- The dummy variables are new. -/
theorem FreshVars.dummies : (ds : List (DummySort T.sorts)) → (A : VarSet (Δ.dummies ds)) → (∀ i, i ∈ A → i < k) → FreshVars A ds
  | [], _, _ => .nil
  | s :: ds, A, h => by
    have lift {A : VarSet (Δ.dummies ds)} {es : List (DummySort T.sorts)} (h : FreshVars A es) :
        ∀ A' : VarSet (Ctx.bound (Δ.dummies ds) s.toBoundSort), (∀ i, i ∈ A' → i ∈ A ∨ i = k + ds.length) → FreshVars A' es := by
      induction h with
      | nil => exact fun _ _ => .nil
      | cons x hx _ ih =>
        intro A' h
        refine .cons (.bound x) (VarSet.disjoint_iff.2 fun i hi hx' => ?_) (ih _ fun i hi => ?_)
        · have hx' := VarSet.mem_bound.1 hx'
          obtain h | rfl := h i hi
          · exact VarSet.disjoint_iff.1 hx i h hx'
          · exact Nat.lt_irrefl _ (VarSet.lt_of_mem hx')
        · obtain hi | hi := VarSet.mem_union.1 hi
          · exact (h i hi).imp_left fun h => VarSet.mem_union.2 (.inl h)
          · exact .inl (VarSet.mem_union.2 (.inr (VarSet.mem_bound.1 hi)))
    refine .cons (Γ := Ctx.bound (Δ.dummies ds) s.toBoundSort) .last (VarSet.disjoint_iff.2 fun i hi hl => ?_)
      (lift (FreshVars.dummies ds A.initBound fun i hi => h i (VarSet.mem_initBound.1 hi).2) _ fun i hi => ?_)
    · have := h i hi
      have := VarSet.mem_last.1 hl
      omega
    · obtain hi | hi := VarSet.mem_union.1 hi
      · exact .inl (VarSet.mem_initBound.2 ⟨Nat.lt_of_lt_of_le (h i hi) (Nat.le_add_right ..), hi⟩)
      · exact .inr (VarSet.mem_last.1 hi)

/-! ### Theorems that can be derived -/

/-- Every instance of `A` has a proof, wherever there are enough new variables for the dummy variables. -/
def Derivable (E : Theory T) (A : ThmType T) : Prop :=
  ∃ ds, (∀ s ∈ ds, E.hasSort s.sort) ∧ ∀ {b : Nat} (Γ : Ctx T.sorts b) (σ : Args T Γ A.args), σ.Disjoint → FreshVars σ.vars ds →
    Provable E (A.hyps.map (·.subst σ)) (A.concl.subst σ)

variable {E E' : Theory T}

theorem Derivable.mono (le : E.Le E') : Derivable E A → Derivable E' A
  | ⟨ds, hs, h⟩ => ⟨ds, fun s m => le.hasSort (hs s m), fun Γ σ hσ fresh => (h Γ σ hσ fresh).mono le⟩

theorem Derivable.of_thm (h : E.hasThm x A) : Derivable E A :=
  ⟨[], nofun, fun _ σ hσ _ => .thm h σ hσ fun _ m => .hyp (List.mem_map_of_mem m)⟩

theorem Derivable.proves : Derivable E A → Proves E A
  | ⟨ds, hs, h⟩ => ⟨ds, hs, h _ _ (Args.weaken_disjoint ds) (.dummies ds _ (Renames.dummies _ ds).ofVars_vars)⟩

/-- Find enough new variables for all elements of a list. -/
private theorem all_fresh {α : Type} {P : α → List (DummySort T.sorts) → Prop} {ok : DummySort T.sorts → Prop} : (as : List α) →
    (∀ a ∈ as, ∃ ds, (∀ s ∈ ds, ok s) ∧ P a ds) →
    ∃ ds, (∀ s ∈ ds, ok s) ∧ ∀ {b : Nat} {Γ : Ctx T.sorts b} {A : VarSet Γ}, FreshVars A ds → ∀ a ∈ as, ∃ ds', P a ds' ∧ FreshVars A ds'
  | [], _ => ⟨[], nofun, fun _ => nofun⟩
  | a :: as, h => by
    obtain ⟨ds, hs, ha⟩ := h a (.head _)
    obtain ⟨ds', hs', has⟩ := all_fresh as fun a m => h a (.tail _ m)
    refine ⟨ds ++ ds', fun s m => (List.mem_append.1 m).elim (hs s) (hs' s), fun fresh a m => ?_⟩
    cases m with
    | head => exact ⟨ds, ha, fresh.left⟩
    | tail _ m => exact has fresh.right a m

/-- Replace all theorems in a proof by their own proofs. -/
theorem Provable.expand (defs : ∀ {t d}, E.hasDef t d → E'.hasDef t d) (thms : ∀ {x A}, E.hasThm x A → Derivable E' A)
    {H : List (Formula T Δ)} {A : Formula T Δ} (h : Provable E H A) :
    ∃ ds, (∀ s ∈ ds, E'.hasSort s.sort) ∧ ∀ {b : Nat} (Γ : Ctx T.sorts b) (σ : Args T Γ Δ), σ.Disjoint → FreshVars σ.vars ds →
      Provable E' (H.map (·.subst σ)) (A.subst σ) := by
  induction h with
  | hyp h => exact ⟨[], nofun, fun _ _ _ _ => .hyp (List.mem_map_of_mem h)⟩
  | conv h _ ih =>
    obtain ⟨ds, hs, ih⟩ := ih
    exact ⟨ds, hs, fun Γ σ hσ fresh => .conv ((h.mono defs).subst hσ) (ih Γ σ hσ fresh)⟩
  | thm isThm es disjoint _ ih =>
    obtain ⟨ds, hs, h⟩ := thms isThm
    obtain ⟨ds', hs', ih⟩ := all_fresh _ ih
    refine ⟨ds ++ ds', fun s m => (List.mem_append.1 m).elim (hs s) (hs' s), fun Γ σ hσ fresh => ?_⟩
    rw [Formula.subst_subst]
    refine (h Γ _ (hσ.subst disjoint) (fresh.left.mono (Args.vars_subst σ es))).cut fun B hB => ?_
    obtain ⟨B, m, rfl⟩ := List.mem_map.1 hB
    obtain ⟨_, hB, fresh⟩ := ih fresh.right B m
    rw [← Formula.subst_subst]
    exact hB Γ σ hσ fresh

theorem Args.subst_weaken {Γ : Ctx T.sorts b} {Γ' : Ctx T.sorts c} (σ : Args T Γ Γ') : {k : Nat} → (Δ : Ctx T.sorts k) →
    (f : ∀ {s}, BVar Δ s → BVar Γ' s) → (g : ∀ {s}, RVar Δ s → RVar Γ' s) → (τ : Args T Γ Δ) →
    (∀ {s} (x : BVar Δ s), σ.bvar (f x) = τ.bvar x) → (∀ {s} (x : RVar Δ s), σ.rvar (g x) = τ.rvar x) →
    Args.subst σ (.ofVars Δ f g) = τ
  | _, .nil, _, _, .nil, _, _ => by simp [Args.ofVars, Args.subst]
  | _, .bound Δ _, f, g, .bound τ x, hf, hg => by
    simp only [Args.ofVars, Args.subst]
    rw [subst_weaken σ Δ (f ·.bound) (g ·.bound) τ (fun x => hf x.bound) (fun x => hg x.bound), hf .last]; rfl
  | _, .reg Δ _ _, f, g, .reg τ e, hf, hg => by
    simp only [Args.ofVars, Args.subst, Expr.subst]
    rw [subst_weaken σ Δ (f ·.reg) (g ·.reg) τ (fun x => hf x.reg) (fun x => hg x.reg), hg .last]; rfl

theorem Args.bvar_init : (ds : List (DummySort T.sorts)) → (σ : Args T Γ (Δ.dummies ds)) → (x : BVar Δ s) →
    σ.bvar (x.dummies ds) = (σ.init ds).bvar x
  | [], _, _ => rfl
  | _ :: ds, .bound σ _, x => bvar_init ds σ x

theorem Args.rvar_init : (ds : List (DummySort T.sorts)) → (σ : Args T Γ (Δ.dummies ds)) → (x : RVar Δ s) →
    σ.rvar (x.dummies ds) = (σ.init ds).rvar x
  | [], _, _ => rfl
  | _ :: ds, .bound σ _, x => rvar_init ds σ x

theorem Proves.derivable (defs : ∀ {t d}, E.hasDef t d → E'.hasDef t d) (sorts : ∀ {s}, E.hasSort s → E'.hasSort s)
    (thms : ∀ {x A}, E.hasThm x A → Derivable E' A) {A : ThmType T} : Proves E A → Derivable E' A
  | ⟨ds, hs, h⟩ => by
    obtain ⟨ds', hs', h⟩ := h.expand defs thms
    refine ⟨ds ++ ds', fun s m => (List.mem_append.1 m).elim (sorts <| hs s ·) (hs' s), fun Γ σ hσ fresh => ?_⟩
    obtain ⟨τ, _, rfl, hτ, le, _, fresh, _⟩ := fresh.extend hσ fun _ h => h
    have := h Γ τ hτ (fresh.mono le)
    have eq (B : Formula T A.args) : (B.subst (.weaken ds)).subst τ = B.subst (τ.init ds) := by
      rw [Formula.subst_subst]
      exact congrArg (Formula.subst · B) (Args.subst_weaken τ _ _ _ _ (Args.bvar_init ds τ) (Args.rvar_init ds τ))
    rw [eq, List.map_map] at this
    rw [show (·.subst (τ.init ds)) = ((·.subst τ) ∘ (·.subst (.weaken ds)) : Formula T A.args → _) from funext fun B => (eq B).symm]
    exact this

/-! ### The main result -/

/-- The axioms of a specification. -/
def Spec.hasAxiom : {E : Theory T} → Spec T E → String → ThmType T → Prop
  | _, .nil, _, _ => False
  | _, .axiom S x A _, x', A' => (x' = x ∧ A' = A) ∨ S.hasAxiom x' A'
  | _, .sort S .., x, A | _, .term S .., x, A | _, .def S .., x, A | _, .abstractDef S .., x, A
  | _, .theorem S .., x, A => S.hasAxiom x A

/-- A theory with only the axioms of a specification, and none of the theorems. -/
def Theory.onlyAxioms (E : Theory T) {F : Theory T} (S : Spec T F) : Theory T := { E with hasThm := S.hasAxiom }

theorem Implements.derivable {F : Theory T} {S : Spec T F} {E : Theory T} (h : Implements S E) :
    ∀ {x A}, E.hasThm x A → Derivable (E.onlyAxioms S) A := by
  induction h with
  | nil => exact False.elim
  | sort _ _ ih => exact fun h => .mono (by exact ⟨⟨.inr, id⟩, id, id⟩) (ih h)
  | term _ _ ih => exact fun h => .mono (by exact ⟨⟨id, .inr⟩, id, id⟩) (ih h)
  | «def» _ _ ih | abstractDef _ _ ih | localDef _ _ ih => exact fun h => .mono (by exact ⟨⟨id, .inr⟩, .inr, id⟩) (ih h)
  | «axiom» _ _ ih =>
    rintro x A (h | h)
    · exact .of_thm (.inl h)
    · exact .mono (by exact ⟨⟨id, id⟩, id, .inr⟩) (ih h)
  | «theorem» _ _ proof ih | lemma _ _ proof ih =>
    rintro x A (⟨_, rfl⟩ | h)
    · exact Proves.derivable (by exact id) (by exact id) (fun h => ih h) proof
    · exact ih h

/-- Every theorem and lemma of a development has a proof that only uses the axioms of the specification,
and definitions. -/
theorem Implements.proves_from_axioms {F : Theory T} {S : Spec T F} {E : Theory T} (h : Implements S E) (isThm : E.hasThm x A) :
    Proves (E.onlyAxioms S) A := (h.derivable isThm).proves

end MM0.Core
