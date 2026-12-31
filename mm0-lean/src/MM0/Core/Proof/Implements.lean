import MM0.Core.Proof.Provable
import MM0.Core.Spec.Spec

/-! # Proving a specification

A development goes through a specification from the first statement to the last one, and proves the
theorems. It can also have definitions and lemmas of its own, but not terms or axioms: these are the
only things that have to be trusted, so they are always in the specification. -/

namespace MM0.Core

variable {T : Signature}

/-- `Implements S E` says that everything in the specification `S` has been defined and proved. The result
of the development is `E`. Every step can only use what comes before it.

The specification is valid already. But the names in it also have to be different from the ones that only
the development has. -/
inductive Implements : {F : Theory T} → Spec T F → (E : Theory T) → Prop where
  | nil : Implements .nil .empty
  | sort : Implements S E → ¬ E.HasSortName (T.sorts.text s) → Implements (S.sort s new) (E.addSort s)
  | term : Implements S E → ¬ E.HasName (T.text t) → Implements (S.term t valid) (E.addTerm t)
  | def : Implements S E → ¬ E.HasName (T.text t) → Implements (S.def t d valid) (E.addDef t d)
  /-- The value can use definitions that are not in the specification. -/
  | abstractDef : Implements S E → ValidDef E t d → Implements (S.abstractDef t valid) (E.addDef t d)
  | axiom : Implements S E → ¬ E.HasName x → Implements (S.axiom x A valid) (E.addThm x A)
  | theorem : Implements S E → ¬ E.HasName x → Proves E A → Implements (S.theorem x A valid) (E.addThm x A)
  /-- A definition that is not in the specification. -/
  | localDef : Implements S E → ValidDef E t d → Implements S (E.addDef t d)
  /-- A theorem that is not in the specification. -/
  | lemma : Implements S E → ValidThm E x A → Proves E A → Implements S (E.addThm x A)

end MM0.Core
