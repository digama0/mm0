import MM0.Core.Spec.Spec

/-! # An example of a specification

```
strict provable sort wff;
sort nat;
term im (a b: wff): wff;
term al {x: nat} (p: wff x): wff;
axiom ax_1 (a b: wff): $ im a (im b a) $;
axiom ax_mp (a b: wff): $ im a b $ > $ a $ > $ b $;
theorem a1i (a b: wff) (h: $ a $): $ im b a $;
```
-/

namespace MM0.Core.Example.Logic

inductive SortName where | wff | nat
inductive TermName where | im | al

/-! ### Sorts -/

def sorts : Sorts where
  Name := SortName
  text
    | .wff => "wff"
    | .nat => "nat"
  info
    | .wff => { strict := true, provable := true }
    | .nat => {}

abbrev wff : sorts.Name := SortName.wff
def nat : BoundSort sorts := ⟨SortName.nat, rfl⟩
def prop : ProvableSort sorts := ⟨wff, rfl⟩

/-- The binder `{x: wff}` cannot be written, since `wff` is strict. -/
example : ¬ ∃ s : BoundSort sorts, s.sort = wff := by
  rintro ⟨⟨_, h⟩, rfl⟩
  exact Bool.noConfusion h

/-- A theorem cannot state a `nat`. -/
example : ¬ ∃ s : ProvableSort sorts, s.sort = nat.sort := by
  rintro ⟨⟨_, h⟩, rfl⟩
  exact Bool.noConfusion h

/-! ### Terms -/

/-- The arguments `(a b: wff)`. -/
abbrev twoWffs : Ctx sorts 0 := .reg (.reg .nil wff 0) wff 0

abbrev T : Signature where
  sorts := sorts
  Term := TermName
  text
    | .im => "im"
    | .al => "al"
  type
    | .im => ⟨twoWffs, ⟨wff, rfl⟩, ∅⟩
    | .al => ⟨.reg (.bound .nil nat) wff 1, ⟨wff, rfl⟩, ∅⟩

def im {Γ : Ctx sorts b} (p q : Expr T Γ wff) : Expr T Γ wff := .app (T := T) TermName.im (.reg (.reg .nil p) q)
def al {Γ : Ctx sorts b} (x : BVar Γ nat.sort) (p : Expr T Γ wff) : Expr T Γ wff :=
  .app (T := T) TermName.al (.reg (.bound .nil x) p)

/-- In `{x: nat} (p: wff x)`, the variable `x` is free in `p`, but not in `al x p`. -/
example : let Γ := Ctx.reg (.bound .nil nat) wff 1
    let p : Expr T Γ wff := .rvar .last
    p.free = BVar.vars (.reg .last) ∧ (al (.reg .last) p).free = ∅ := by decide

/-! ### Axioms and theorems -/

abbrev a : Expr T twoWffs wff := .rvar (.reg .last)
abbrev b : Expr T twoWffs wff := .rvar .last

def ax_1 : ThmType T := ⟨twoWffs, [], ⟨prop, im a (im b a)⟩⟩
def ax_mp : ThmType T := ⟨twoWffs, [⟨prop, im a b⟩, ⟨prop, a⟩], ⟨prop, b⟩⟩
def a1i : ThmType T := ⟨twoWffs, [⟨prop, a⟩], ⟨prop, im b a⟩⟩

/-! ### The whole file -/

/-- What the file declares before the axioms. -/
abbrev E₀ : Theory T := (((Theory.empty (T := T)).addSort SortName.wff).addSort SortName.nat).addTerm TermName.im
  |>.addTerm TermName.al

attribute [local simp] Theory.HasSortName Theory.HasName Theory.empty Theory.addSort Theory.addTerm Theory.addThm
  Ctx.Uses Expr.Uses Args.Uses sorts T nat prop ax_1 ax_mp a1i im

/-- Each statement has a proof that its name is new, and that everything in it was declared before it. -/
def spec : Spec T (((E₀.addThm "ax_1" ax_1).addThm "ax_mp" ax_mp).addThm "a1i" a1i) :=
  Spec.nil
  |>.sort SortName.wff (by simp)
  |>.sort SortName.nat (by simp)
  |>.term TermName.im ⟨by simp, by simp, by simp⟩
  |>.term TermName.al ⟨by simp, by simp, by simp⟩
  |>.axiom "ax_1" ax_1 ⟨by simp, by simp, nofun, by simp⟩
  |>.axiom "ax_mp" ax_mp ⟨by simp, by simp, fun | _, .head _ => by simp | _, .tail _ (.head _) => by simp, by simp⟩
  |>.theorem "a1i" a1i ⟨by simp, by simp, fun | _, .head _ => by simp, by simp⟩

end MM0.Core.Example.Logic
