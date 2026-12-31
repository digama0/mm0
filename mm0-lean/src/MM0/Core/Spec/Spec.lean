import MM0.Core.Spec.Theory

/-! # Specifications

A specification says which axioms are assumed, and which theorems have to be proved, but not how. -/

namespace MM0.Core

/-- A valid `.mm0` file that declares `E`. Each statement comes after a valid file, with a proof that it is
valid there. -/
inductive Spec (T : Signature) : Theory T → Type where
  | nil : Spec T .empty
  | sort (S : Spec T E) (s : T.sorts.Name) (new : ¬ E.HasSortName (T.sorts.text s)) : Spec T (E.addSort s)
  | term (S : Spec T E) (t : T.Term) (valid : ValidTerm E t) : Spec T (E.addTerm t)
  | def (S : Spec T E) (t : T.Term) (d : Def T (T.type t)) (valid : ValidDef E t d) : Spec T (E.addDef t d)
  /-- A definition without a value: `def t (args): ret deps;`. The proof has to give one. Nothing in the
  specification can unfold it. -/
  | abstractDef (S : Spec T E) (t : T.Term) (valid : ValidTerm E t) : Spec T (E.addTerm t)
  | axiom (S : Spec T E) (x : String) (A : ThmType T) (valid : ValidThm E x A) : Spec T (E.addThm x A)
  | theorem (S : Spec T E) (x : String) (A : ThmType T) (valid : ValidThm E x A) : Spec T (E.addThm x A)

end MM0.Core
