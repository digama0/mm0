import MM0.Core.Example.Rename.Spec
import MM0.Core.Proof.Implements
import MM0.Core.Proof.Substitution

/-! # The proof with a local definition -/

namespace MM0.Core.Example.Rename

variable {Γ : Ctx sorts b}

attribute [local simp] Theory.HasSortName Theory.HasName Theory.empty Theory.addSort Theory.addTerm Theory.addDef Theory.addThm
  Ctx.Uses Expr.Uses Args.Uses sorts nat prop rename al

/-- The definition unfolds to `al x T` for every variable. -/
theorem unfold_d {E : Theory T} (h : E.hasDef TermName.d valueOfD) (x : BVar Γ nat.sort) : Conv E d (al x) := by
  let es : Args T Γ (Ctx.dummies .nil [nat]) := .bound .nil x
  have fresh : Args.Fresh (T := T) (Δ := .nil) [nat] es := ⟨VarSet.disjoint_empty.symm, trivial⟩
  exact Conv.unfold valueOfD h es fresh

theorem rename_proof {E : Theory T} (h : E.hasDef TermName.d valueOfD) : Proves E rename :=
  ⟨[], nofun, .conv (.trans (.symm (unfold_d h _)) (unfold_d h _)) (.hyp (.head _))⟩

/-- The specification can be implemented. -/
theorem implements : ∃ E, Implements spec E :=
  ⟨_, Implements.nil
    |>.sort (by simp)
    |>.sort (by simp)
    |>.term (by simp)
    |>.term (by simp)
    |>.localDef (t := TermName.d) (d := valueOfD) ⟨⟨by simp, by simp, by simp⟩,
      fun s m => by cases List.mem_singleton.1 m; simp, by simp [valueOfD]⟩
    |>.theorem (by simp) (rename_proof (.inl rfl))⟩

end MM0.Core.Example.Rename
