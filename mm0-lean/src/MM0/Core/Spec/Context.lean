import MM0.Core.Spec.Sort

/-! # The arguments of a declaration, and variables -/

namespace MM0.Core

/-- The arguments of a declaration, where `b` is the number of bound variables. -/
inductive Ctx (S : Sorts) : (b : Nat) → Type where
  | nil : Ctx S 0
  /-- A bound variable `{x: s}`. -/
  | bound (Γ : Ctx S b) (s : BoundSort S) : Ctx S (b + 1)
  /-- A regular variable `(p: s x y)`, which can depend on the bound variables before it. Bit `i` of
  `deps` says if it depends on the `i`th bound variable. -/
  | reg (Γ : Ctx S b) (s : S.Name) (deps : BitVec b) : Ctx S b

variable {S : Sorts}

/-- The number of arguments. -/
def Ctx.size : Ctx S b → Nat
  | .nil => 0
  | .bound Γ _ | .reg Γ _ _ => Γ.size + 1

/-- Add dummy variables after the arguments. The first one in the list is added last. -/
def Ctx.dummies (Γ : Ctx S b) : (ds : List (DummySort S)) → Ctx S (b + ds.length)
  | [] => Γ
  | s :: ds => .bound (Γ.dummies ds) s.toBoundSort

/-- The bound variables of sort `s`, as de Bruijn indices: `last` is the last argument, and the other
constructors skip an argument. -/
inductive BVar : Ctx S b → S.Name → Type where
  | last : BVar (.bound Γ s) s.sort
  | bound (x : BVar Γ s) : BVar (.bound Γ t) s
  | reg (x : BVar Γ s) : BVar (.reg Γ t ds) s

/-- The regular variables of sort `s`. -/
inductive RVar : Ctx S b → S.Name → Type where
  | last : RVar (.reg Γ s ds) s
  | bound (x : RVar Γ s) : RVar (.bound Γ t) s
  | reg (x : RVar Γ s) : RVar (.reg Γ t ds) s

/-- Use a variable after dummy variables were added. -/
def BVar.dummies (x : BVar Γ s) : (ds : List (DummySort S)) → BVar (Γ.dummies ds) s
  | [] => x
  | _ :: ds => .bound (x.dummies ds)

def RVar.dummies (x : RVar Γ s) : (ds : List (DummySort S)) → RVar (Γ.dummies ds) s
  | [] => x
  | _ :: ds => .bound (x.dummies ds)

/-- Do all sorts of the arguments have a property? -/
def Ctx.Uses (P : S.Name → Prop) : Ctx S b → Prop
  | .nil => True
  | .bound Γ s => Γ.Uses P ∧ P s.sort
  | .reg Γ s _ => Γ.Uses P ∧ P s

/-! ### Sets of variables -/

/-- A set of bound variables of `Γ`. Sets for different arguments have different types, so they cannot be
mixed up. Bit `i` says if the `i`th bound variable is in the set. -/
@[ext] structure VarSet (Γ : Ctx S b) where
  bits : BitVec b
  deriving DecidableEq

namespace VarSet

variable {Γ : Ctx S b}

instance : EmptyCollection (VarSet Γ) := ⟨⟨0⟩⟩
instance : Union (VarSet Γ) := ⟨fun A B => ⟨A.bits ||| B.bits⟩⟩
instance : Inter (VarSet Γ) := ⟨fun A B => ⟨A.bits &&& B.bits⟩⟩
instance : SDiff (VarSet Γ) := ⟨fun A B => ⟨A.bits &&& ~~~ B.bits⟩⟩
instance : HasSubset (VarSet Γ) := ⟨fun A B => A \ B = ∅⟩
instance (A B : VarSet Γ) : Decidable (A ⊆ B) := inferInstanceAs (Decidable (A \ B = ∅))

/-- Two sets have no variables in common. -/
def Disjoint (A B : VarSet Γ) : Prop := A ∩ B = ∅

instance (A B : VarSet Γ) : Decidable (A.Disjoint B) := inferInstanceAs (Decidable (A ∩ B = ∅))

/-- The set that only has the last argument. -/
def last : VarSet (.bound Γ s) := ⟨.twoPow (b + 1) b⟩

/-- The same set after one more argument. -/
def bound (A : VarSet Γ) : VarSet (.bound Γ s) := ⟨A.bits.setWidth _⟩
def reg (A : VarSet Γ) : VarSet (.reg Γ s ds) := ⟨A.bits⟩

/-- The same set after dummy variables were added. -/
def dummies (A : VarSet Γ) (ds : List (DummySort S)) : VarSet (Γ.dummies ds) := ⟨A.bits.setWidth _⟩

/-- Is the last argument in a set? -/
def hasLast (A : VarSet (.bound Γ s)) : Bool := A.bits.getLsbD b

/-- A set without the last argument. -/
def initBound (A : VarSet (.bound Γ s)) : VarSet Γ := ⟨A.bits.setWidth _⟩
def initReg (A : VarSet (.reg Γ s ds)) : VarSet Γ := ⟨A.bits⟩

end VarSet

/-- The set that contains a bound variable. -/
def BVar.vars : {b : Nat} → {Γ : Ctx S b} → BVar Γ s → VarSet Γ
  | _, _, last => .last
  | _, _, bound x => x.vars.bound
  | _, _, reg x => x.vars.reg

/-- The bound variables that a regular variable depends on. -/
def RVar.vars : {b : Nat} → {Γ : Ctx S b} → RVar Γ s → VarSet Γ
  | _, _, last (ds := ds) => ⟨ds⟩
  | _, _, bound x => x.vars.bound
  | _, _, reg x => x.vars.reg

end MM0.Core
