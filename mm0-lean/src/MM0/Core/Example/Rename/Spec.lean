import MM0.Core.Spec.Spec

/-! # Local definitions can rename bound variables

Lemmas are never needed (see `MM0.Core.Proof.Axioms`), but a definition that is not in the specification can be. Look at

```
provable sort wff;
sort nat;
term T: wff;
term al {x: nat} (p: wff x): wff;
theorem rename {x y: nat} (h: $ al x T $): $ al y T $;
```

There are no rules for renaming bound variables, so this cannot be proved directly (see `NoProof`). But with

```
local def d {.z: nat}: wff = $ al z T $;
```

it can (see `Proof`): the dummy variable `z` can be any variable, so `d` unfolds to `al x T` and also to `al y T`. That is
not a problem, since both of them mean the same. It is only a surprise if you expect that a file without
local definitions can prove the same theorems. -/

namespace MM0.Core.Example.Rename

inductive SortName where | wff | nat
inductive TermName where | T | al | d

def sorts : Sorts where
  Name := SortName
  text
    | .wff => "wff"
    | .nat => "nat"
  info
    | .wff => { provable := true }
    | .nat => {}

abbrev wff : sorts.Name := SortName.wff
def nat : DummySort sorts := ⟨⟨SortName.nat, rfl⟩, rfl⟩
def prop : ProvableSort sorts := ⟨wff, rfl⟩

abbrev T : Signature where
  sorts := sorts
  Term := TermName
  text
    | .T => "T"
    | .al => "al"
    | .d => "d"
  type
    | .al => ⟨.reg (.bound .nil nat.toBoundSort) wff 1, ⟨wff, rfl⟩, ∅⟩
    | .T | .d => ⟨.nil, ⟨wff, rfl⟩, ∅⟩

variable {Γ : Ctx sorts b}

/-- The expression `al x T`. -/
def al (x : BVar Γ nat.sort) : Expr T Γ wff := .app (T := T) TermName.al (.reg (.bound .nil x) (.app (T := T) TermName.T .nil))
def d : Expr T Γ wff := .app (T := T) TermName.d .nil

def valueOfD : Def T (T.type TermName.d) where
  dummies := [nat]
  value := al .last
  closed := by decide

/-- The arguments `{x y: nat}`. -/
abbrev xy : Ctx sorts 2 := .bound (.bound .nil nat.toBoundSort) nat.toBoundSort
def x : BVar xy nat.sort := .bound .last
def y : BVar xy nat.sort := .last

def rename : ThmType T := ⟨xy, [⟨prop, al x⟩], ⟨prop, al y⟩⟩

/-! ### The whole file -/

attribute [local simp] Theory.HasSortName Theory.HasName Theory.empty Theory.addSort Theory.addTerm Theory.addDef Theory.addThm
  Ctx.Uses Expr.Uses Args.Uses sorts nat prop rename al

/-- What the file declares. The local definition is not a part of it. -/
def spec := Spec.nil (T := T)
  |>.sort SortName.wff (by simp)
  |>.sort SortName.nat (by simp)
  |>.term TermName.T ⟨by simp, by simp, by simp⟩
  |>.term TermName.al ⟨by simp, by simp, by simp⟩
  |>.theorem "rename" rename ⟨by simp, by simp, fun | _, .head _ => by simp, by simp⟩

end MM0.Core.Example.Rename
