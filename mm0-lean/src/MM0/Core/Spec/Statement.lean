import MM0.Core.Spec.Expr

/-! # Definitions and theorems -/

namespace MM0.Core

/-- The value of a definition: `def t (args) {dummies}: ret deps = $ value $;`. -/
structure Def (T : Signature) (type : TermType T.sorts) where
  dummies : List (DummySort T.sorts)
  value : Expr T (type.args.dummies dummies) type.ret.sort
  /-- The free variables are in the type of the definition. So dummy variables are never free. -/
  closed : value.free ⊆ type.deps.dummies dummies

/-- Something that can be proved: an expression of a provable sort. -/
structure Formula (T : Signature) (Γ : Ctx T.sorts b) where
  sort : ProvableSort T.sorts
  expr : Expr T Γ sort.sort

/-- What an axiom or theorem says: `(args): $ hyp $ > ... > $ concl $;`. -/
structure ThmType (T : Signature) where
  {bound : Nat}
  args : Ctx T.sorts bound
  hyps : List (Formula T args)
  concl : Formula T args

end MM0.Core
