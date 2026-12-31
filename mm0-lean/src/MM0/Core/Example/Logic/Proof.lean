import MM0.Core.Example.Logic.Spec
import MM0.Core.Proof.Implements

/-! # An example of a proof

This proves the specification in `MM0.Core.Example.Logic.Spec`, like the `.mm1` file

```
theorem a1i (a b: wff) (h: $ a $): $ im b a $ = '(ax_mp ax_1 h);
```
-/

namespace MM0.Core.Example.Logic

/-- The axioms are enough to prove `a1i`. -/
theorem a1i_proof {E : Theory T} (h1 : E.hasThm "ax_1" ax_1) (h2 : E.hasThm "ax_mp" ax_mp) : Proves E a1i := by
  -- There are no dummy variables. The hypothesis of the theorem is `a`.
  refine ⟨[], nofun, ?_⟩
  -- The values of `a` and `b` in `ax_mp`, and in `ax_1`
  let σ : Args T twoWffs twoWffs := .reg (.reg .nil a) (im b a)
  let τ : Args T twoWffs twoWffs := .reg (.reg .nil a) b
  refine Provable.thm h2 σ ⟨trivial, trivial, trivial⟩ fun h mem => ?_
  match h, mem with
  -- The first hypothesis of `ax_mp` is `im a (im b a)`
  | _, .head _ => exact Provable.thm h1 τ ⟨trivial, trivial, trivial⟩ nofun
  -- The second one is `a`
  | _, .tail _ (.head _) => exact .hyp (.head _)

attribute [local simp] Theory.HasSortName Theory.HasName Theory.empty Theory.addSort Theory.addTerm Theory.addThm
  Ctx.Uses Expr.Uses Args.Uses sorts T nat prop ax_1 ax_mp a1i im

/-- The specification is proved. Its axioms are the only things that have to be trusted. -/
example : ∃ E, Implements spec E :=
  ⟨_, Implements.nil
    |>.sort (by simp)
    |>.sort (by simp)
    |>.term (by simp)
    |>.term (by simp)
    |>.axiom (by simp)
    |>.axiom (by simp)
    |>.theorem (by simp) (a1i_proof (.inr (.inl ⟨rfl, rfl⟩)) (.inl ⟨rfl, rfl⟩))⟩

end MM0.Core.Example.Logic
