import MM0.Core.Example.Logic.Spec
import MM0.Core.Proof.Soundness

/-! # An example of a model

This is a model for the specification in `MM0.Core.Example.Logic.Spec`, where `im` is implication and `al` is "for
all natural numbers". It shows that the axioms do not contradict each other: not everything can be proved. -/

namespace MM0.Core.Example.Logic

/-! ### Values that depend on variables -/

/-- Numbers for the variables of sort `nat`. -/
abbrev Numbers := Nat → Nat

/-- Change the number of the variable `i`. -/
def Numbers.set (v : Numbers) (i n : Nat) : Numbers := fun j => if j = i then n else v j

theorem Numbers.set_comm (v : Numbers) (h : i ≠ j) (n m : Nat) : (v.set i n).set j m = (v.set j m).set i n := by
  funext k
  simp only [set]
  split <;> split <;> simp_all

/-- Changing the variable `i` does not change the result. -/
def Independent (i : Nat) (f : Numbers → α) : Prop := ∀ v n, f (v.set i n) = f v

/-- The value of an expression, like "`x > 0`": it can depend on variables, but only on finitely many. -/
structure Value (α : Type) where
  at_ : Numbers → α
  finite : ∃ n, ∀ i, n ≤ i → Independent i at_

namespace Value

/-- A value without variables. -/
def const (a : α) : Value α := ⟨fun _ => a, 0, fun _ _ _ _ => rfl⟩

/-- The number of the variable `i` -/
def number (i : Nat) : Value Nat where
  at_ v := v i
  finite := ⟨i + 1, fun j h v n => by simp [Numbers.set, show i ≠ j by omega]⟩

theorem independent_imp {p q : Numbers → Prop} (hp : Independent i p) (hq : Independent i q) : Independent i fun v => p v → q v :=
  fun v n => by simp only [hp v n, hq v n]

/-- `p → q` -/
def imp (p q : Value Prop) : Value Prop where
  at_ v := p.at_ v → q.at_ v
  finite := by
    obtain ⟨n, hp⟩ := p.finite
    obtain ⟨m, hq⟩ := q.finite
    exact ⟨max n m, fun i h => independent_imp (hp i (by omega)) (hq i (by omega))⟩

theorem independent_forall {p : Numbers → Prop} (h : Independent j p) (i : Nat) : Independent j fun v => ∀ n, p (v.set i n) := by
  intro v m
  by_cases hij : i = j
  · subst hij
    simp only [show ∀ n, (v.set i m).set i n = v.set i n from fun n => by funext k; simp only [Numbers.set]; split <;> rfl]
  · simp only [Numbers.set_comm v (Ne.symm hij), h _ m]

/-- `∀ x, p`, where `x` is the variable `i` -/
def all (i : Nat) (p : Value Prop) : Value Prop where
  at_ v := ∀ n, p.at_ (v.set i n)
  finite := p.finite.imp fun _ h j hj => independent_forall (h j hj) i

end Value

/-! ### The model -/

/-- The meaning of the sorts: a `wff` is a proposition, and a `nat` is a number. -/
def Meaning : SortName → Type
  | .wff => Prop
  | .nat => Nat

def model : Model T where
  Value s := Value (Meaning s)
  var
    | ⟨.nat, i⟩ => Value.number i
    -- There are no variables of this sort, since it is `strict`
    | ⟨.wff, _⟩ => Value.const False
  term
    | .im, .reg (.reg .nil p) q => Value.imp p q
    | .al, .reg (.bound .nil x) p => Value.all x p
  IsTrue
    | ⟨.wff, _⟩, p => ∀ v, p.at_ v
  Fresh x u := x.sort = SortName.nat → Independent x.index u.at_
  fresh_var {x y} h hx := by
    obtain ⟨_, i⟩ := x
    obtain ⟨_ | _, j⟩ := y
    · exact fun _ _ => rfl
    · cases hx
      have : j ≠ i := fun e => h (e ▸ rfl)
      exact fun _ _ => ite_eq_right this
  fresh_term {x t η} h hx := by
    match t, η, h with
    | .im, .reg (.reg .nil p) q, h => exact Value.independent_imp (h.1.2 hx) (h.2 hx)
    | .al, .reg (.bound .nil i) p, h => exact Value.independent_forall (h.2 hx) i
  finite u := u.finite.imp fun _ h x hx _ => h x.index hx

/-! ### The axioms are valid -/

theorem ax_1_valid : ax_1.Valid model
  | .reg (.reg .nil _) _, _, _ => fun _ ha _ => ha

theorem ax_mp_valid : ax_mp.Valid model
  | .reg (.reg .nil _) _, _, hyps => fun v => hyps _ (.head _) v (hyps _ (.tail _ (.head _)) v)

/-- The theory with only the axioms. -/
abbrev axioms : Theory T := (E₀.addThm "ax_1" ax_1).addThm "ax_mp" ax_mp

theorem model_of_axioms : model.Of axioms where
  defs := False.elim
  thms
    | .inl ⟨_, h⟩ => h ▸ ax_mp_valid
    | .inr (.inl ⟨_, h⟩) => h ▸ ax_1_valid

/-- The theorem `(a b: wff): $ a $` would say that everything is true. -/
def everything : ThmType T := ⟨twoWffs, [], ⟨prop, a⟩⟩

/-- The axioms are consistent. It is not enough to look for a proof and not find one, but it is false in the
model if the value of `a` is `False`. -/
theorem consistent : ¬ Proves axioms everything := fun h =>
  h.valid model_of_axioms (.reg (.reg .nil (Value.const False)) (Value.const False)) ⟨trivial, trivial, trivial⟩ nofun fun _ => 0

end MM0.Core.Example.Logic
