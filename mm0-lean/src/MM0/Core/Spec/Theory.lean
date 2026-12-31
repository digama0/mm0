import MM0.Core.Spec.Statement

/-! # What has been declared

A signature has all sorts and terms with their types. A theory says which of them have been declared, and
which definitions and theorems can be used. It grows with each statement of a file. -/

namespace MM0.Core

structure Theory (T : Signature) where
  hasSort : T.sorts.Name → Prop
  hasTerm : T.Term → Prop
  /-- The definitions that can be unfolded. -/
  hasDef : (t : T.Term) → Def T (T.type t) → Prop
  /-- The axioms and theorems, by name. -/
  hasThm : String → ThmType T → Prop

namespace Theory

variable {T : Signature}

/-! ### Adding declarations -/

def empty : Theory T := ⟨fun _ => False, fun _ => False, fun _ _ => False, fun _ _ => False⟩

def addSort (E : Theory T) (s : T.sorts.Name) : Theory T := { E with hasSort s' := s' = s ∨ E.hasSort s' }

def addTerm (E : Theory T) (t : T.Term) : Theory T := { E with hasTerm t' := t' = t ∨ E.hasTerm t' }

def addDef (E : Theory T) (t : T.Term) (d : Def T (T.type t)) : Theory T :=
  { E.addTerm t with hasDef t' d' := (⟨t', d'⟩ : (t : _) × Def T (T.type t)) = ⟨t, d⟩ ∨ E.hasDef t' d' }

def addThm (E : Theory T) (x : String) (A : ThmType T) : Theory T :=
  { E with hasThm x' A' := (x' = x ∧ A' = A) ∨ E.hasThm x' A' }

/-! ### Names -/

/-- Is there a sort with this name? -/
def HasSortName (E : Theory T) (x : String) : Prop := ∃ s, E.hasSort s ∧ T.sorts.text s = x

/-- Is there a term, axiom or theorem with this name? -/
def HasName (E : Theory T) (x : String) : Prop := (∃ t, E.hasTerm t ∧ T.text t = x) ∨ ∃ A, E.hasThm x A

/-! ### Using what was declared -/

/-- The type of a term only uses sorts that were declared. -/
structure UsesType (E : Theory T) (t : TermType T.sorts) : Prop where
  args : t.args.Uses E.hasSort
  ret : E.hasSort t.ret.sort

structure UsesDef (E : Theory T) {t : TermType T.sorts} (d : Def T t) : Prop where
  dummies : ∀ s ∈ d.dummies, E.hasSort s.sort
  value : d.value.Uses E.hasTerm

structure UsesThm (E : Theory T) (A : ThmType T) : Prop where
  args : A.args.Uses E.hasSort
  hyps : ∀ h ∈ A.hyps, h.expr.Uses E.hasTerm
  concl : A.concl.expr.Uses E.hasTerm

end Theory

/-! ### Valid statements

Everything has to be declared before it is used, and a name can only be used once. So definitions are never
circular. -/

variable {T : Signature}

structure ValidTerm (E : Theory T) (t : T.Term) : Prop where
  new : ¬ E.HasName (T.text t)
  type : E.UsesType (T.type t)

structure ValidDef (E : Theory T) (t : T.Term) (d : Def T (T.type t)) : Prop extends ValidTerm E t where
  value : E.UsesDef d

structure ValidThm (E : Theory T) (x : String) (A : ThmType T) : Prop where
  new : ¬ E.HasName x
  uses : E.UsesThm A

end MM0.Core
