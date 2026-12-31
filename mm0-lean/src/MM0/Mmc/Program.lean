import MM0.Mmc.Type

/-! Type checked MMC programs, which are the state of the compiler object. -/

namespace MM0.Mmc

/-! ### Declarations -/

/-- A number that gets smaller, or closer to a bound, with every recursive call. -/
inductive Variant (α : Type) where
  | down (e : α)
  | upTo (e : α) (inclusive : Bool) (bound : α)

/-- The type of a procedure, where types can refer to earlier parameters. -/
structure Signature where
  /-- Functions have no effects. -/
  isFunc : Bool := false
  tyParams : Nat := 0
  params : List Arg
  /-- The parameters that are changed by a call. The first results are their new values. -/
  outs : List Nat := []
  results : List Arg
  variant : Option (Variant Pure) := none

structure ConstDecl where
  ty : Ty
  value : Pure

structure TypeDecl where
  tyParams : Nat
  params : List Arg
  value : Ty

/-- System calls. -/
inductive Syscall where
  | open | create | read | write | fstat | mmap | mmapAnon
  deriving BEq

def Syscall.all : List (Atom × Syscall) := [
  ("sys_open", .open), ("sys_create", .create), ("sys_read", .read), ("sys_write", .write),
  ("sys_fstat", .fstat), ("sys_mmap", .mmap), ("sys_mmap_anon", .mmapAnon)]

/-- The types that can be declared with `intrinsic`. -/
def intrinsicTypes : List Atom := ["CStr", "Stat"]

/-! ### Procedures -/

/-- What a procedure does when it is called, where it can only call procedures that were declared
before it. `Code procs n` can use `n` arrays. Everything else in a procedure is only evaluated by the
type checker. -/
inductive Code (procs : Nat) : Nat → Type where
  | done {n} : Code procs n
  | array {n} (bytes : List UInt8) (rest : Code procs (n + 1)) : Code procs n
  | write {n} (fd count : UInt32) (array : Fin n) (rest : Code procs n) : Code procs n
  | call {n} (f : Fin procs) (rest : Code procs n) : Code procs n

/-- The procedures that are called. -/
def Code.calls : Code procs n → List (Fin procs)
  | .done => []
  | .array _ rest | .write _ _ _ rest => rest.calls
  | .call f rest => f :: rest.calls

/-- A procedure that is declared after `procs` other ones. -/
structure Procedure (procs : Nat) where
  name : Atom
  sig : Signature
  /-- The code, or why it cannot be compiled. -/
  code : Except String (Code procs 0)

/-- What a name refers to, if there are `procs` procedures. -/
inductive Item (procs : Nat) where
  /-- Something with an error. -/
  | failed (isConst : Bool)
  | syscall (i : Syscall) (sig : Signature)
  | proc (i : Fin procs) (sig : Signature)
  | const (c : ConstDecl)
  | global (t : Ty)
  | type (t : TypeDecl)

/-- The same item after another procedure was added. -/
def Item.castSucc : Item n → Item (n + 1)
  | failed c => failed c
  | syscall i sig => syscall i sig
  | proc i sig => proc i.castSucc sig
  | const c => const c
  | global t => global t
  | type t => type t

/-- The items of a program, where `procs` is the number of procedures. -/
inductive Program : (procs : Nat) → Type where
  | nil : Program 0
  | item {n} (p : Program n) (name : Atom) (span : FileSpan) (item : Item n) : Program n
  | proc {n} (p : Program n) (span : FileSpan) (f : Procedure n) : Program (n + 1)

namespace Program

def find? (name : Atom) : Program n → Option (FileSpan × Item n)
  | nil => none
  | item p x sp i => if x == name then some (sp, i) else p.find? name
  | proc p sp f => if f.name == name then some (sp, .proc (Fin.last _) f.sig) else
    (p.find? name).map fun (sp, i) => (sp, i.castSucc)

def get : Program n → (i : Fin n) → Procedure i
  | item p _ _ _, i => p.get i
  | proc (n := m) p _ f, i => if h : i < m then p.get ⟨i, h⟩ else
    have : m = i := by have := i.isLt; omega
    this ▸ f

/-- The procedures that can be reached from a procedure. The first array is in the order in which they
are reached, and in the second one a procedure comes after the ones that it calls. -/
partial def reachable (p : Program n) (main : Fin n) : Array (Fin n) × Array (Fin n) := visit (#[], #[]) main
where
  visit (seen : Array (Fin n) × Array (Fin n)) (f : Fin n) : Array (Fin n) × Array (Fin n) :=
    if seen.1.contains f then seen else
      let (pre, post) := calls f (seen.1.push f, seen.2) (p.get f).code
      (pre, post.push f)
  calls (f : Fin n) (seen : Array (Fin n) × Array (Fin n)) (code : Except String (Code f 0)) :
      Array (Fin n) × Array (Fin n) :=
    code.toOption.elim seen fun code =>
      code.calls.foldl (fun seen g => visit seen (g.castLE (Nat.le_of_lt f.isLt))) seen

end Program

/-- The state of the compiler. -/
structure State where
  {procs : Nat}
  program : Program procs
  /-- Was there an error that makes it impossible to finish? -/
  hasErrors : Bool := false
  /-- The program that was compiled last, if nothing has been added after that. -/
  finished : Option ((n : Nat) × Program n) := none

instance : Inhabited State := ⟨{ program := .nil }⟩

end MM0.Mmc
