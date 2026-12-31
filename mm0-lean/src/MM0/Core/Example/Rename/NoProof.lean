import MM0.Core.Example.Rename.Spec
import MM0.Core.Proof.Axioms

/-! # There is no proof without the local definition -/

namespace MM0.Core.Example.Rename

section

variable {T : Signature} {Γ : Ctx T.sorts b} {E : Theory T}

mutual

/-- Without definitions, expressions are only equal if they are the same. -/
theorem eq_of_conv (noDefs : ∀ t d, ¬ E.hasDef t d) {s : T.sorts.Name} {e e' : Expr T Γ s} : Conv E e e' → e = e'
  | .refl => rfl
  | .symm h => (eq_of_conv noDefs h).symm
  | .trans h h' => (eq_of_conv noDefs h).trans (eq_of_conv noDefs h')
  | .cong h => congrArg _ (eq_of_convArgs noDefs h)
  | .unfold _ isDef _ _ => (noDefs _ _ isDef).elim

theorem eq_of_convArgs (noDefs : ∀ t d, ¬ E.hasDef t d) {k : Nat} {Δ : Ctx T.sorts k} {es es' : Args T Γ Δ} : ConvArgs E es es' → es = es'
  | .nil => rfl
  | .bound h => by rw [eq_of_convArgs noDefs h]
  | .reg h h' => by rw [eq_of_convArgs noDefs h, eq_of_conv noDefs h']

end

/-- Without definitions, axioms and theorems, only the hypotheses can be proved. -/
theorem mem_of_provable (noDefs : ∀ t d, ¬ E.hasDef t d) (noThms : ∀ x A, ¬ E.hasThm x A) {H : List (Formula T Γ)} {A : Formula T Γ}
    (h : Provable E H A) : A ∈ H := by
  induction h with
  | hyp h => exact h
  | thm isThm => exact (noThms _ _ isThm).elim
  | conv h _ ih => exact eq_of_conv noDefs h ▸ ih

end

/-- The specification has no axioms and no definitions, and `rename` does not follow from that. -/
theorem not_proves {E : Theory T} (noDefs : ∀ t d, ¬ E.hasDef t d) : ¬ Proves (E.onlyAxioms spec) rename := by
  rintro ⟨ds, _, h⟩
  have := mem_of_provable (E := E.onlyAxioms spec) noDefs (fun _ _ h => by simp [spec, Theory.onlyAxioms, Spec.hasAxiom] at h) h
  have eq := congrArg (fun A : Formula T _ => A.expr.vars) (List.mem_singleton.1 this)
  -- The first expression contains `y`, and the second one does not
  have mem (z : BVar xy nat.sort) {i : Nat} : i ∈ ((al z).subst (.weaken ds)).vars ↔ i ∈ z.vars := by
    simp only [al, Expr.subst, Args.subst, Expr.vars, Args.vars, VarSet.mem_union, VarSet.not_mem_empty, false_or, or_false]
    rw [Args.weaken, Args.bvar_ofVars]
    exact BVar.mem_dummies ds
  have hy : 1 ∈ ((al y).subst (.weaken ds)).vars := (mem y).2 (by decide)
  exact absurd ((mem x).1 (eq ▸ hy)) (by decide)

end MM0.Core.Example.Rename
