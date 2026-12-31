import MM0.Core.Proof.Implements

/-! # Larger theories

Something that was proved stays true when more is declared. So a proof can be used in another file, if
that file has everything that the proof depends on. -/

namespace MM0.Core

variable {T : Signature}

/-- The sorts and terms in `E` are also in `E'`. -/
structure Theory.LeTerms (E E' : Theory T) : Prop where
  hasSort : E.hasSort s → E'.hasSort s
  hasTerm : E.hasTerm t → E'.hasTerm t

/-- Everything in `E` is also in `E'`. -/
structure Theory.Le (E E' : Theory T) : Prop extends LeTerms E E' where
  hasDef : E.hasDef t d → E'.hasDef t d
  hasThm : E.hasThm x A → E'.hasThm x A

namespace Theory

variable {E E' E'' : Theory T}

theorem empty_le : empty.Le E := ⟨⟨False.elim, False.elim⟩, False.elim, False.elim⟩

theorem Le.trans (h : E.Le E') (h' : E'.Le E'') : E.Le E'' :=
  ⟨⟨h'.hasSort ∘ h.hasSort, h'.hasTerm ∘ h.hasTerm⟩, h'.hasDef ∘ h.hasDef, h'.hasThm ∘ h.hasThm⟩

theorem HasSortName.mono (le : E.Le E') : E.HasSortName x → E'.HasSortName x
  | ⟨s, h, e⟩ => ⟨s, le.hasSort h, e⟩

theorem HasName.mono (le : E.Le E') : E.HasName x → E'.HasName x
  | .inl ⟨t, h, e⟩ => .inl ⟨t, le.hasTerm h, e⟩
  | .inr ⟨A, h⟩ => .inr ⟨A, le.hasThm h⟩

end Theory

/-! ### Terms -/

mutual

theorem Expr.Uses.mono {P Q : T.Term → Prop} (h : ∀ {t}, P t → Q t) {Γ : Ctx T.sorts b} {s : T.sorts.Name} :
    (e : Expr T Γ s) → e.Uses P → e.Uses Q
  | .bvar _, _ | .rvar _, _ => by simp [Expr.Uses]
  | .app _ es, hs => by
    rw [Expr.Uses] at hs ⊢
    exact ⟨h hs.1, Args.Uses.mono h es hs.2⟩

theorem Args.Uses.mono {P Q : T.Term → Prop} (h : ∀ {t}, P t → Q t) {Γ : Ctx T.sorts b} {k : Nat} {Δ : Ctx T.sorts k} :
    (es : Args T Γ Δ) → es.Uses P → es.Uses Q
  | .nil, _ => by simp [Args.Uses]
  | .bound es _, hs => by
    rw [Args.Uses] at hs ⊢
    exact Args.Uses.mono h es hs
  | .reg es e, hs => by
    rw [Args.Uses] at hs ⊢
    exact ⟨Args.Uses.mono h es hs.1, Expr.Uses.mono h e hs.2⟩

end

theorem Ctx.Uses.mono {S : Sorts} {P Q : S.Name → Prop} (h : ∀ {s}, P s → Q s) {b : Nat} :
    {Γ : Ctx S b} → Γ.Uses P → Γ.Uses Q
  | .nil, _ => trivial
  | .bound .., hs => ⟨Ctx.Uses.mono h hs.1, h hs.2⟩
  | .reg .., hs => ⟨Ctx.Uses.mono h hs.1, h hs.2⟩

namespace Theory

variable {E E' : Theory T}

theorem UsesType.mono (le : E.LeTerms E') {t : TermType T.sorts} (h : E.UsesType t) : E'.UsesType t :=
  ⟨h.args.mono le.hasSort, le.hasSort h.ret⟩

theorem UsesDef.mono (le : E.LeTerms E') {t : TermType T.sorts} {d : Def T t} (h : E.UsesDef d) : E'.UsesDef d :=
  ⟨fun s hs => le.hasSort (h.dummies s hs), Expr.Uses.mono le.hasTerm _ h.value⟩

theorem UsesThm.mono (le : E.LeTerms E') {A : ThmType T} (h : E.UsesThm A) : E'.UsesThm A :=
  ⟨h.args.mono le.hasSort, fun B hB => Expr.Uses.mono le.hasTerm _ (h.hyps B hB), Expr.Uses.mono le.hasTerm _ h.concl⟩

end Theory

/-! ### Proofs -/

variable {E E' : Theory T} {Γ : Ctx T.sorts b}

mutual

theorem Conv.mono (le : ∀ {t d}, E.hasDef t d → E'.hasDef t d) {s : T.sorts.Name} {e e' : Expr T Γ s} : Conv E e e' → Conv E' e e'
  | .refl => .refl
  | .symm h => .symm (h.mono le)
  | .trans h h' => .trans (h.mono le) (h'.mono le)
  | .cong h => .cong (h.mono le)
  | .unfold d isDef es fresh => .unfold d (le isDef) es fresh

theorem ConvArgs.mono (le : ∀ {t d}, E.hasDef t d → E'.hasDef t d) {k : Nat} {Δ : Ctx T.sorts k} {es es' : Args T Γ Δ} :
    ConvArgs E es es' → ConvArgs E' es es'
  | .nil => .nil
  | .bound h => .bound (h.mono le)
  | .reg h h' => .reg (h.mono le) (h'.mono le)

end

theorem Provable.mono (le : E.Le E') {H : List (Formula T Γ)} {A : Formula T Γ} (h : Provable E H A) : Provable E' H A := by
  induction h with
  | hyp h => exact .hyp h
  | thm isThm es disjoint _ ih => exact .thm (le.hasThm isThm) es disjoint ih
  | conv h _ ih => exact .conv (h.mono le.hasDef) ih

theorem Proves.mono (le : E.Le E') : Proves E A → Proves E' A
  | ⟨ds, hs, h⟩ => ⟨ds, fun s m => le.hasSort (hs s m), h.mono le⟩

end MM0.Core
