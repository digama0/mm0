import MM0.Syntax.AST

/-! The types and values that the MMC type checker works with.

Programs use de Bruijn levels (see `Syntax`), but here every variable has a unique number. A type can move
to another scope when a metavariable is solved, where a level would mean something else. -/

namespace MM0.Mmc

/-! ### Integers -/

/-- The number of bits of an integer, where `none` means unbounded. -/
abbrev Size := Option Nat

namespace Size

/-- The larger of two sizes. -/
def max (a b : Size) : Size := do return Nat.max (← a) (← b)

def lt (a b : Size) : Bool := a.any fun m => b.all (m < ·)

end Size

structure IntTy where
  signed : Bool
  size : Size
  deriving BEq, Inhabited

namespace IntTy

def nat : IntTy := ⟨false, none⟩
def int : IntTy := ⟨true, none⟩

/-- The integer types that can be used in a program. -/
def all : List (Atom × IntTy) :=
  [("nat", nat), ("int", int)] ++ [8, 16, 32, 64].flatMap fun n =>
    [(s!"u{n}", ⟨false, some n⟩), (s!"i{n}", ⟨true, some n⟩)]

instance : ToString IntTy where
  toString t := ((all.find? (·.2 == t)).map (·.1)).getD ""

def contains (t : IntTy) (n : Int) : Bool :=
  match t.signed, t.size with
  | false, size => 0 ≤ n && size.all fun k => n < 2 ^ k
  | true, size => size.all fun k => -2 ^ (k - 1) ≤ n && n < 2 ^ (k - 1)

/-- Is every number in the first type also in the second? -/
def le (s t : IntTy) : Bool :=
  if s.signed == t.signed then !t.size.lt s.size else !s.signed && s.size.lt t.size

/-- The number in this type with the same lowest bits. -/
def truncate (t : IntTy) (n : Int) : Int :=
  match t.size with
  | none => n
  | some k =>
    let r := n % 2 ^ k
    if t.signed && 2 ^ (k - 1) ≤ r then r - 2 ^ k else r

end IntTy

/-! ### Operations -/

inductive Unop where
  | neg | not
  /-- Truncation to a type. -/
  | as (t : IntTy)
  deriving BEq

namespace Unop

instance : ToString Unop where
  toString
    | neg => "-"
    | not => "not"
    | as _ => "as.."

def apply? : Unop → Int → Option Int
  | neg, n => some (-n)
  | not, _ => none
  | as t, n => some (t.truncate n)

end Unop

inductive Binop where
  | add | mul | sub | max | min | and | or | band | bor | bxor | shl | shr | lt | le | eq | ne
  deriving BEq

namespace Binop

def all : List (Atom × Binop) := [
  ("+", add), ("*", mul), ("-", sub), ("max", max), ("min", min), ("and", and), ("or", or),
  ("band", band), ("bor", bor), ("bxor", bxor), ("shl", shl), ("shr", shr), ("<", lt), ("<=", le),
  ("=", eq), ("!=", ne)]

instance : ToString Binop where
  toString op := ((all.find? (·.2 == op)).map (·.1)).getD ""

/-- Does this operation return an integer? -/
def isArith : Binop → Bool
  | add | mul | sub | max | min | band | bor | bxor | shl | shr => true
  | _ => false

/-- Is the result of this operation as large as its operands? -/
def preservesSize : Binop → Bool
  | band | bor | bxor | shr => true
  | _ => false

def isShift (op : Binop) : Bool := op == shl || op == shr

/-- A bit operation on two's complement numbers. -/
private def bits (f : Bool → Bool → Bool) (m n : Int) : Int :=
  let size := Nat.max m.natAbs.log2 n.natAbs.log2 + 2
  IntTy.truncate ⟨true, some size⟩ (Nat.bitwise f (m % 2 ^ size).toNat (n % 2 ^ size).toNat)

def applyInt? : Binop → Int → Int → Option Int
  | add, m, n => some (m + n)
  | mul, m, n => some (m * n)
  | sub, m, n => some (m - n)
  | max, m, n => some (Max.max m n)
  | min, m, n => some (Min.min m n)
  | band, m, n => some (bits (· && ·) m n)
  | bor, m, n => some (bits (· || ·) m n)
  | bxor, m, n => some (bits (· != ·) m n)
  | shl, m, n => if 0 ≤ n && n < 2 ^ 16 then some (m * 2 ^ n.toNat) else none
  | shr, m, n => if 0 ≤ n then some (m >>> n.toNat) else none
  | _, _, _ => none

def compare? : Binop → Int → Int → Option Bool
  | lt, m, n => some (m < n)
  | le, m, n => some (m ≤ n)
  | eq, m, n => some (m == n)
  | ne, m, n => some (m != n)
  | _, _, _ => none

/-- The type in which an operation on integers is done, given the types of the operands. -/
def operandTy (op : Binop) (s t : Option IntTy) : IntTy :=
  match s, t with
  | some s, some t =>
    if op.isArith then
      if op == sub || s.signed || t.signed then .int
      else if op.preservesSize then ⟨false, s.size.max t.size⟩ else .nat
    else if s.signed == t.signed then ⟨s.signed, s.size.max t.size⟩ else .int
  | _, _ => .int

end Binop

/-! ### Types and values -/

abbrev VarId := Nat

inductive Lifetime where
  | extern
  | place (v : VarId)
  | mvar (i : Nat)
  deriving BEq

/-- An MM0 expression where some variables stand for values of the program. -/
inductive Template where
  /-- An expression without such variables. -/
  | const (text : String)
  | var (i : Nat)
  | app (term : Atom) (args : List Template)
  deriving Inhabited

/-- What kind of type a tuple pattern is matched with. -/
inductive TupleKind where
  | unit | list | struct | array | and | sn | own
  deriving BEq

mutual

/-- An expression without effects. -/
inductive Pure where
  | var (v : VarId)
  | const (x : Atom)
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | unop (op : Unop) (e : Pure)
  | binop (op : Binop) (a b : Pure)
  | list (es : List Pure)
  | array (es : List Pure)
  | index (a i : Pure)
  | slice (a i len : Pure)
  | proj (e : Pure) (i : Nat)
  /-- An array, tuple or slice where a part is replaced. -/
  | updateIndex (a i val : Pure)
  | updateSlice (a i len val : Pure)
  | updateProj (e : Pure) (i : Nat) (val : Pure)
  | addr (p : Place)
  | sizeof (t : Ty)
  /-- An MM0 expression. The number says where it comes from. -/
  | mm0 (id : Nat) (e : Template) (vars : List Pure)
  | call (f : Atom) (tys : List Ty) (args : List Pure)
  | ite (c t e : Pure)
  | mvar (i : Nat)
  /-- An expression with an error that was already reported. -/
  | error

/-- Something in memory. The types are those of the larger place. -/
inductive Place where
  | var (v : VarId)
  | index (p : Place) (t : Ty) (i : Pure)
  | slice (p : Place) (t : Ty) (i len : Pure)
  | proj (p : Place) (t : Ty) (i : Nat)
  | error

inductive Ty where
  | unit | true | false | bool | input | output
  | int (t : IntTy)
  /-- A type parameter of the item. -/
  | param (i : Nat)
  | array (t : Ty) (n : Pure)
  | own (t : Ty)
  | shr (l : Lifetime) (t : Ty)
  | ref (l : Lifetime) (t : Ty)
  /-- Pointers to a place. -/
  | addr (p : Place)
  /-- A type with one element. -/
  | sn (e : Pure) (t : Ty)
  | list (ts : List Ty)
  | struct (fields : List Arg)
  | all (p : Pat) (t : Ty)
  | imp (s t : Ty)
  | wand (s t : Ty)
  | and (ts : List Ty)
  | or (ts : List Ty)
  | ite (c : Pure) (t e : Ty)
  | ghost (t : Ty)
  | uninit (t : Ty)
  | moved (t : Ty)
  | pure (e : Pure)
  | hasTy (e : Pure) (t : Ty)
  | user (x : Atom) (tys : List Ty) (args : List Pure)
  | mvar (i : Nat)
  | error

/-- A pattern, where the whole value also has a name. -/
inductive Pat where
  | mk (v : VarId) (t : Ty) (kind : PatKind)

inductive PatKind where
  | name (x : Atom)
  | tuple (kind : TupleKind) (ps : List Pat)
  /-- A pattern with another type than the value. -/
  | error (p : Pat)

/-- A parameter or a field. If it has a value, then it is not an argument that has to be given. -/
inductive Arg where
  | mk (isMut : Bool) (p : Pat) (val : Option Pure)

end

deriving instance BEq for Template
deriving instance BEq for Pure, Place, Ty, Pat, PatKind, Arg

instance : Inhabited Pure := ⟨.error⟩
instance : Inhabited Place := ⟨.error⟩
instance : Inhabited Ty := ⟨.error⟩
instance : Inhabited Pat := ⟨.mk 0 .error (.name "_")⟩
instance : Inhabited Arg := ⟨.mk false default none⟩

namespace Pat

def var : Pat → VarId | mk v _ _ => v
def ty : Pat → Ty | mk _ t _ => t
def kind : Pat → PatKind | mk _ _ k => k

mutual

/-- The position of the variable with a name. -/
partial def find? (x : Atom) : Pat → Option (List Nat)
  | mk _ _ (.name y) => if x == y then some [] else none
  | mk _ _ (.error p) => p.find? x
  | mk _ _ (.tuple _ ps) => findIn? x ps

partial def findIn? (x : Atom) (ps : List Pat) : Option (List Nat) :=
  (ps.iter.zip (0...*).iter).findSome? fun (p, i) => (p.find? x).map (i :: ·)

end

/-- All variables in a pattern. The variable of a tuple is not included. -/
partial def vars : Pat → List VarId
  | mk v _ (.name _) => [v]
  | mk _ _ (.error p) => p.vars
  | mk _ _ (.tuple _ ps) => ps.flatMap vars

end Pat

namespace Arg

def isMut : Arg → Bool | mk b _ _ => b
def pat : Arg → Pat | mk _ p _ => p
def val : Arg → Option Pure | mk _ _ v => v
def ty (a : Arg) : Ty := a.pat.ty

/-- The number of arguments that have to be given. -/
def count (as : List Arg) : Nat := as.countP (·.val.isNone)

end Arg

namespace Ty

def nat : Ty := .int .nat

/-- The type of integers that can be negative. `mm0-rs` uses `nat` here by mistake, which can be seen in
messages. Only the operations on two integers use the type `int`. -/
def signed : Ty := nat

def ofBool (b : Bool) : Ty := if b then .true else .false

def int? : Ty → Option IntTy
  | .int t => some t
  | _ => none

/-- The type of the value that a reference refers to. -/
def stripRef : Ty → Ty
  | .ref _ t => t.stripRef
  | t => t

/-- Can a value of this type be used more than once? -/
partial def isCopy : Ty → Bool
  | input | output | own _ | user .. | mvar _ => Bool.false
  | array t _ | sn _ t | ghost t | hasTy _ t => t.isCopy
  | struct fields => fields.all (·.ty.isCopy)
  | all p t => p.ty.isCopy && t.isCopy
  | imp s t | wand s t | ite _ s t => s.isCopy && t.isCopy
  | list ts | and ts | or ts => ts.all isCopy
  | _ => Bool.true

end Ty

/-- The value of a place. -/
def Place.toPure : Place → Pure
  | var v => .var v
  | index p _ i => .index p.toPure i
  | slice p _ i len => .slice p.toPure i len
  | proj p _ i => .proj p.toPure i
  | error => .error

/-! ### Traversal -/

/-- What to do with the leaves of a type. -/
structure Visitor (m : Type → Type) where
  var : VarId → m Pure := by exact fun v => pure (.var v)
  place : VarId → m Place := by exact fun v => pure (.var v)
  param : Nat → m Ty := by exact fun i => pure (.param i)
  /-- The result is `none` if the reference has an error. -/
  lifetime : Lifetime → m (Option Lifetime) := by exact fun l => pure (some l)
  mvar : Nat → m Pure := by exact fun i => pure (.mvar i)
  tyMVar : Nat → m Ty := by exact fun i => pure (.mvar i)
  /-- Rename a variable at the place where it is bound. -/
  bind : VarId → Atom → m VarId := by exact fun v _ => pure v
  /-- Visit something with variables that are not in scope after it. -/
  inScope {α : Type} : m α → m α := by exact fun x => x

instance [Monad m] : Inhabited (Visitor m) := ⟨{}⟩

namespace Visitor

variable {m : Type → Type} [Monad m] [∀ α, Nonempty (m α)] (f : Visitor m)

private instance [Inhabited α] : Inhabited (m α) := ⟨pure default⟩

mutual

partial def expr : Pure → m Pure
  | .var v => f.var v
  | .mvar i => f.mvar i
  | .unop op e => return .unop op (← expr e)
  | .binop op a b => return .binop op (← expr a) (← expr b)
  | .list es => return .list (← es.mapM expr)
  | .array es => return .array (← es.mapM expr)
  | .index a i => return .index (← expr a) (← expr i)
  | .slice a i n => return .slice (← expr a) (← expr i) (← expr n)
  | .proj e i => return .proj (← expr e) i
  | .updateIndex a i v => return .updateIndex (← expr a) (← expr i) (← expr v)
  | .updateSlice a i n v => return .updateSlice (← expr a) (← expr i) (← expr n) (← expr v)
  | .updateProj e i v => return .updateProj (← expr e) i (← expr v)
  | .addr p => return .addr (← place' p)
  | .sizeof t => return .sizeof (← ty t)
  | .mm0 id e vars => return .mm0 id e (← vars.mapM expr)
  | .call x ts es => return .call x (← ts.mapM ty) (← es.mapM expr)
  | .ite c t e => return .ite (← expr c) (← expr t) (← expr e)
  | e@(.const _) | e@(.int _) | e@(.bool _) | e@.unit | e@.error => return e

partial def place' : Place → m Place
  | .var v => f.place v
  | .index p t i => return .index (← place' p) (← ty t) (← expr i)
  | .slice p t i n => return .slice (← place' p) (← ty t) (← expr i) (← expr n)
  | .proj p t i => return .proj (← place' p) (← ty t) i
  | .error => return .error

partial def ty : Ty → m Ty
  | .param i => f.param i
  | .mvar i => f.tyMVar i
  | .array t n => return .array (← ty t) (← expr n)
  | .own t => return .own (← ty t)
  | .shr l t => reference .shr l t
  | .ref l t => reference .ref l t
  | .addr p => return .addr (← place' p)
  | .sn e t => return .sn (← expr e) (← ty t)
  | .list ts => return .list (← ts.mapM ty)
  | .struct as => f.inScope do return .struct (← as.mapM arg)
  | .all p t => f.inScope do return .all (← pat p) (← ty t)
  | .imp s t => return .imp (← ty s) (← ty t)
  | .wand s t => return .wand (← ty s) (← ty t)
  | .and ts => return .and (← ts.mapM ty)
  | .or ts => return .or (← ts.mapM ty)
  | .ite c s t => return .ite (← expr c) (← ty s) (← ty t)
  | .ghost t => return .ghost (← ty t)
  | .uninit t => return .uninit (← ty t)
  | .moved t => return .moved (← ty t)
  | .pure e => return .pure (← expr e)
  | .hasTy e t => return .hasTy (← expr e) (← ty t)
  | .user x ts es => return .user x (← ts.mapM ty) (← es.mapM expr)
  | t@.unit | t@.true | t@.false | t@.bool | t@.input | t@.output | t@(.int _) | t@.error => return t

private partial def reference (mk : Lifetime → Ty → Ty) (l : Lifetime) (t : Ty) : m Ty := do
  match ← f.lifetime l with
  | some l => return mk l (← ty t)
  | none => return .error

partial def pat : Pat → m Pat
  | .mk v t k => do
    let t ← ty t
    let v ← f.bind v (match k with | .name x => x | _ => "_")
    match k with
    | .name x => return .mk v t (.name x)
    | .tuple k ps => return .mk v t (.tuple k (← ps.mapM pat))
    | .error p => return .mk v t (.error (← pat p))

partial def arg : Arg → m Arg
  | .mk isMut p val => do
    let val ← val.mapM expr
    return .mk isMut (← pat p) val

end

end Visitor

/-- The variables in an expression. -/
def Pure.vars (e : Pure) : List VarId :=
  let add (v : VarId) : StateM (List VarId) Unit := modify (v :: ·)
  let f : Visitor (StateM (List VarId)) := {
    var := fun v => do add v; return .var v
    place := fun v => do add v; return .var v }
  (f.expr e |>.run []).2

end MM0.Mmc
