import MM0.Core.Proof.Subst
import MM0.Core.Spec.Theory

/-! # The rules of proofs -/

namespace MM0.Core

variable {T : Signature} (E : Theory T) {Γ : Ctx T.sorts b}

mutual

/-- Two expressions are equal after unfolding definitions. -/
inductive Conv : {s : T.sorts.Name} → Expr T Γ s → Expr T Γ s → Prop where
  | refl : Conv e e
  | symm : Conv e e' → Conv e' e
  | trans : Conv e₁ e₂ → Conv e₂ e₃ → Conv e₁ e₃
  | cong {es es' : Args T Γ (T.type t).args} : ConvArgs es es' → Conv (.app t es) (.app t es')
  /-- Replace a definition by its value. The dummy variables can be any new variables. -/
  | unfold (d : Def T (T.type t)) (isDef : E.hasDef t d)
      (es : Args T Γ ((T.type t).args.dummies d.dummies)) (fresh : es.Fresh d.dummies) :
      Conv (.app t (es.init d.dummies)) (d.value.subst es)

inductive ConvArgs : {k : Nat} → {Δ : Ctx T.sorts k} → Args T Γ Δ → Args T Γ Δ → Prop where
  | nil : ConvArgs .nil .nil
  | bound {Δ : Ctx T.sorts k} {es es' : Args T Γ Δ} : ConvArgs es es' → ConvArgs (.bound es x) (.bound es' x)
  | reg {Δ : Ctx T.sorts k} {ds : BitVec k} {es es' : Args T Γ Δ} : ConvArgs es es' → Conv e e' →
      ConvArgs (.reg (ds := ds) es e) (.reg es' e')

end

/-- `Provable E H A` says that `A` follows from the hypotheses `H`. -/
inductive Provable (H : List (Formula T Γ)) : Formula T Γ → Prop where
  | hyp : A ∈ H → Provable H A
  /-- Apply a theorem, if its hypotheses can be proved. -/
  | thm {A : ThmType T} (isThm : E.hasThm x A) (es : Args T Γ A.args) (disjoint : es.Disjoint)
      (hyps : ∀ h ∈ A.hyps, Provable H (h.subst es)) : Provable H (A.concl.subst es)
  | conv {e e' : Expr T Γ s.sort} : Conv E e e' → Provable H ⟨s, e'⟩ → Provable H ⟨s, e⟩

/-- The theorem `A` has a proof, which can use dummy variables of the sorts that were declared. -/
def Proves (A : ThmType T) : Prop :=
  ∃ ds, (∀ s ∈ ds, E.hasSort s.sort) ∧ Provable E (A.hyps.map (·.subst (.weaken ds))) (A.concl.subst (.weaken ds))

end MM0.Core
