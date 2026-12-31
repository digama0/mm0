/-! # Sorts

This directory is the core of MM0, without positions, notations or shared subterms. It has two parts:

* `Spec` is what an `.mm0` file says. Read `Sort`, `Context`, `Expr`, `Statement`, `Theory`, and then `Spec`.
* `Proof` is why it is true. Read `Subst`, `Provable`, and then `Implements`.

There is an example at the end of each part.

Things that MM0 does not allow cannot be written down here. For example, a binder needs a sort together
with a proof that the sort is not `strict`. -/

namespace MM0.Core

/-- The modifiers of a sort. -/
structure SortInfo where
  /-- There are no terms of this sort, only variables. -/
  pure : Bool := false
  /-- There are no bound variables of this sort. -/
  strict : Bool := false
  /-- Expressions of this sort can be axioms and theorems. -/
  provable : Bool := false
  /-- There are no dummy variables of this sort. -/
  free : Bool := false
  deriving DecidableEq

/-- The sorts that can be declared, and their modifiers. -/
structure Sorts where
  Name : Type
  /-- How the sort is written. A file cannot declare two sorts that are written in the same way. -/
  text : Name → String
  info : Name → SortInfo

/-- A sort that can have bound variables: `{x: s}`. -/
structure BoundSort (S : Sorts) where
  sort : S.Name
  notStrict : (S.info sort).strict = false

/-- A sort that can have dummy variables, which are the bound variables inside of a definition or proof. -/
structure DummySort (S : Sorts) extends BoundSort S where
  notFree : (S.info sort).free = false

/-- A sort that can be the result of a term. -/
structure TermSort (S : Sorts) where
  sort : S.Name
  notPure : (S.info sort).pure = false

/-- A sort that can be used in the statements of axioms and theorems. -/
structure ProvableSort (S : Sorts) where
  sort : S.Name
  isProvable : (S.info sort).provable = true

end MM0.Core
