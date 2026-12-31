import Std.Data.HashMap
import MM0.Lisp.Builtin
import MM0.Mmc.Program

/-! The values of the MM1 metaprogramming language, and the code of its procedures.

Code uses de Bruijn indices: `Ir n` is an expression with `n` local variables in scope, so evaluating
it in an environment of type `Locals n` never fails to find a variable. -/

namespace MM0

/-- The expected type of a metavariable, or of an expression that is being elaborated. -/
inductive InferTarget where
  | unknown
  | provable
  | bound (sort : Atom)
  | reg (sort : Atom)
  deriving BEq, Inhabited

namespace InferTarget

def sort? : InferTarget → Option Atom
  | bound s | reg s => some s
  | _ => none

instance : ToString InferTarget where
  toString
    | unknown => "?"
    | provable => "provable"
    | bound s => s!"\{{s}}"
    | reg s => s

end InferTarget

/-- An escape continuation of a `match` branch, which is valid until it is called. -/
structure Continuation where
  id : Nat
  valid : IO.Ref Bool

/-- What is known about a lambda expression, apart from its code. -/
structure CodeInfo where
  /-- The name, if the lambda is the value of a global definition. -/
  name : Option Atom := none
  pos : FileSpan
  arity : Arity

private opaque CellType : NonemptyType

/-- A mutable cell that contains a value. It is opaque, because the kernel does not allow `Val` to
contain an `IO.Ref Val`. -/
def Cell : Type := CellType.type
instance : Nonempty Cell := CellType.property

/-! ### Values and code -/

mutual

inductive Val where
  | atom (x : Atom)
  | list (es : List Val)
  | dotted (es : List Val) (tail : Val)
  /-- A value that was written at a position in a file. -/
  | annot (pos : FileSpan) (v : Val)
  | number (n : Int)
  | string (s : ByteArray)
  | bool (b : Bool)
  | syntax (s : Syntax)
  | undef
  | proc (p : Proc)
  | atomMap (m : Std.HashMap.Raw Atom Val)
  /-- A mutable reference. The number identifies it in memo tables. -/
  | ref (id : Nat) (cell : Cell)
  | mvar (i : Nat) (target : InferTarget)
  | goal (type : Val)

inductive Proc where
  | builtin (b : Builtin)
  | closure {n : Nat} (id : Nat) (info : CodeInfo) (env : Locals n) (body : Ir (n + info.arity.vars))
  | cont (k : Continuation)
  | refineCallback
  | mmcCompiler (state : IO.Ref Mmc.State)
  | mergeMap (s : MergeStrategy)
  /-- The proof of a theorem, which is only converted to a value when it is needed. -/
  | proofThunk (thm : Atom)

/-- How to combine the values of a global that is defined in several imported files. -/
inductive MergeStrategy where
  | replace
  | atomMap (inner : MergeStrategy)
  | custom (f : Val)

/-- The values of the local variables, with the most recent one first. -/
inductive Locals : Nat → Type where
  | nil : Locals 0
  | cons {n : Nat} (v : Val) (env : Locals n) : Locals (n + 1)

/-- An expression with `n` local variables. -/
inductive Ir : Nat → Type where
  | const {n} (v : Val) : Ir n
  | var {n} (i : Fin n) : Ir n
  | global {n} (span : Span) (x : Atom) : Ir n
  | list {n m} (span : Span) (es : Items n m) : Ir n
  | dotted {n m} (es : Items n m) (tail : Ir n) : Ir n
  /-- An application, with the position of the whole expression and of the function. -/
  | app {n m} (isTail : Bool) (span fnSpan : Span) (f : Ir n) (args : Items n m) : Ir n
  | ite {n} (c t f : Ir n) : Ir n
  | lambda {n} (info : CodeInfo) (body : Ir (n + info.arity.vars)) : Ir n
  | match {n} (isTail : Bool) (span : Span) (e : Ir n) (branches : Branches n) : Ir n
  /-- Evaluate some expressions in sequence, and return the last one. -/
  | seq {n m} (es : Items n m) (e : Ir m) : Ir n
  | focus {n m} (span : Span) (es : Items n m) : Ir n
  | setMergeStrategy {n} (span : Span) (x : Atom) (e : Ir n) : Ir n
  | globalDef {n} (full span : Span) (x : Atom) (doc : Option String) (e : Ir n) : Ir n
  /-- Use the result of an expression to close the current goals. -/
  | refine {n} (e : Ir n) : Ir n

/-- An expression in a sequence, where definitions are in scope for the rest of the sequence. -/
inductive Item : Nat → Nat → Type where
  | eval {n} (e : Ir n) : Item n n
  /-- Evaluate an expression only for its effects. -/
  | effect {n} (e : Ir n) : Item n n
  | «def» {n} (e : Ir n) : Item n (n + 1)
  /-- Define a new reference, to be the target of recursive calls. -/
  | defRef {n} : Item n (n + 1)
  /-- Define a value, and also store it in a reference. -/
  | defRec {n} (ref : Fin n) (e : Ir n) : Item n (n + 1)

/-- A sequence, with `n` variables in scope at the start and `m` at the end. -/
inductive Items : Nat → Nat → Type where
  | nil {n} : Items n n
  | cons {n m k} (e : Item n m) (es : Items m k) : Items n k

/-- A branch binds the variables in the pattern, and then maybe a continuation that jumps to the
next branch. -/
inductive Branch : Nat → Type where
  | plain {n vars} (pat : Pattern n 0 vars) (body : Ir (n + vars)) : Branch n
  | withCont {n vars} (pat : Pattern n 0 vars) (body : Ir (n + vars + 1)) : Branch n

inductive Branches : Nat → Type where
  | nil {n} : Branches n
  | cons {n} (b : Branch n) (bs : Branches n) : Branches n

/-- `Pattern n a k` is a pattern in the scope of `n` variables, that comes after patterns with `a`
variables, and that binds `k` more. -/
inductive Pattern : Nat → Nat → Nat → Type where
  | skip {n a} : Pattern n a 0
  | fail {n a} : Pattern n a 0
  | var {n a} : Pattern n a 1
  /-- A variable that was already bound earlier in the pattern. -/
  | eqVar {n a} (i : Fin a) : Pattern n a 0
  | atom {n a} (x : Atom) : Pattern n a 0
  | string {n a} (s : ByteArray) : Pattern n a 0
  | bool {n a} (b : Bool) : Pattern n a 0
  | undef {n a} : Pattern n a 0
  | number {n a} (i : Int) : Pattern n a 0
  | mvarUnknown {n a} : Pattern n a 0
  | mvarAny {n a} : Pattern n a 0
  | mvar {n a k} (ps : Patterns n a 2 k) : Pattern n a k
  | goal {n a k} (p : Pattern n a k) : Pattern n a k
  /-- The start of a list, and a pattern for the rest of it. -/
  | dotted {n a len j k} (ps : Patterns n a len j) (tail : Pattern n (a + j) k) : Pattern n a (j + k)
  | list {n a len k} (ps : Patterns n a len k) : Pattern n a k
  /-- The start of a list with at least the given number of more elements. -/
  | listAtLeast {n a len k} (ps : Patterns n a len k) (more : Nat) : Pattern n a k
  | and {n a len k} (ps : Patterns n a len k) : Pattern n a k
  | or {n a len k} (ps : Patterns n a len k) : Pattern n a k
  | not {n a k} (p : Pattern n a k) : Pattern n a k
  | test {n a} (span : Span) (f : Ir n) : Pattern n a 0
  /-- An atom, or a list containing only that atom. -/
  | exprAtom {n a} (x : Atom) : Pattern n a 0

/-- A list of patterns with the given length. -/
inductive Patterns : Nat → Nat → Nat → Nat → Type where
  | nil {n a} : Patterns n a 0 0
  | cons {n a len j k} (p : Pattern n a j) (ps : Patterns n (a + j) len k) : Patterns n a (len + 1) (j + k)

end

/-- A mutable reference, with the number that identifies it. -/
structure LispRef where
  id : Nat
  cell : Cell

instance : Inhabited Val := ⟨.undef⟩
instance : Inhabited (Ir n) := ⟨.const .undef⟩
instance : Nonempty LispRef := ⟨⟨0, Classical.ofNonempty⟩⟩

abbrev AtomMap := Std.HashMap.Raw Atom Val

namespace Cell

private unsafe def newImpl (v : Val) : BaseIO Cell := return unsafeCast (← IO.mkRef v)
private unsafe def getImpl (c : Cell) : BaseIO Val := (unsafeCast c : IO.Ref Val).get
private unsafe def setImpl (c : Cell) (v : Val) : BaseIO Unit := (unsafeCast c : IO.Ref Val).set v

@[implemented_by newImpl] opaque new (v : Val) : BaseIO Cell
@[implemented_by getImpl] opaque get (c : Cell) : BaseIO Val
@[implemented_by setImpl] opaque set (c : Cell) (v : Val) : BaseIO Unit

end Cell

namespace LispRef

def get (r : LispRef) : BaseIO Val := r.cell.get
def set (r : LispRef) (v : Val) : BaseIO Unit := r.cell.set v
def val (r : LispRef) : Val := .ref r.id r.cell
instance : BEq LispRef := ⟨fun r s => r.id == s.id⟩

end LispRef

/-! ### Scopes -/

namespace Locals

def get : Locals n → Fin n → Val
  | cons v _, ⟨0, _⟩ => v
  | cons _ env, ⟨i + 1, h⟩ => env.get ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Add some variables, where the last one is the most recent. -/
def push (env : Locals n) : (vs : List Val) → Locals (n + vs.length)
  | [] => env
  | v :: vs => Nat.succ_add_eq_add_succ n vs.length ▸ (cons v env).push vs

def append (env : Locals n) : Locals m → Locals (n + m)
  | nil => env
  | cons v vs => cons v (env.append vs)

/-- Add variables with undefined values. -/
def pad (env : Locals n) : (k : Nat) → Locals (n + k)
  | 0 => env
  | k + 1 => cons .undef (env.pad k)

/-- Add the arguments of a function, or nothing if there is the wrong number of them. -/
def bindArgs (env : Locals n) (args : List Val) : (arity : Arity) → Option (Locals (n + arity.vars))
  | .exactly k => if h : args.length = k then some (h ▸ env.push args) else none
  | .atLeast k =>
    let (xs, rest) := args.splitAt k
    if h : xs.length = k then some (cons (.list rest) (h ▸ env.push xs)) else none

end Locals

namespace Items

def append : Items n m → Items m k → Items n k
  | nil, is => is
  | cons i is, js => cons i (is.append js)

/-- Evaluate some expressions, and return their values. -/
def ofList : List (Ir n) → Items n n
  | [] => nil
  | e :: es => cons (.eval e) (ofList es)

end Items

/-! ### Inspecting values -/

namespace Proc

def arity : Proc → Arity
  | builtin b => b.arity
  | closure _ info .. => info.arity
  | cont _ | proofThunk _ => .atLeast 0
  | mergeMap _ => .exactly 2
  | refineCallback | mmcCompiler _ => .atLeast 1

end Proc

namespace Val

private unsafe def addressImpl (v : Val) : USize := ptrAddrUnsafe v

/-- The address of a value in memory. Values at the same address are equal, but this is only used to
avoid doing the same work twice. -/
@[implemented_by addressImpl] opaque address (v : Val) : USize

private unsafe def _root_.MM0.Ir.addressImpl (e : Ir n) : USize := ptrAddrUnsafe e

@[implemented_by Ir.addressImpl, inherit_doc address] opaque _root_.MM0.Ir.address (e : Ir n) : USize

/-- Remove annotations and references from the outside of a value. -/
def unwrap (v : Val) : BaseIO Val := go 64 v
where
  go : Nat → Val → BaseIO Val
    | fuel, annot _ v => go fuel v
    | fuel + 1, ref _ c => do go fuel (← c.get)
    | _, v => return v  -- if this is a reference, then there is probably a cycle

/-- Remove annotations but not references. -/
def unannot : Val → Val
  | annot _ v => v.unannot
  | v => v

def ref? (v : Val) : Option LispRef :=
  match v.unannot with
  | ref id cell => some ⟨id, cell⟩
  | _ => none

partial def pos? : Val → BaseIO (Option FileSpan)
  | ref _ c => do pos? (← c.get)
  | annot pos _ => return some pos
  | _ => return none

/-- Annotate a value, if there is a position. -/
def annot? (pos : Option FileSpan) (v : Val) : Val := pos.elim v (annot · v)

/-- Replace the outer annotations of a value. -/
def respan (pos : FileSpan) (v : Val) : Val := annot pos v.unannot

def atom? (v : Val) : BaseIO (Option Atom) := return match ← v.unwrap with | atom x => some x | _ => none
def bool? (v : Val) : BaseIO (Option Bool) := return match ← v.unwrap with | bool b => some b | _ => none
def number? (v : Val) : BaseIO (Option Int) := return match ← v.unwrap with | number n => some n | _ => none
def goal? (v : Val) : BaseIO (Option Val) := return match ← v.unwrap with | goal t => some t | _ => none

def truthy (v : Val) : BaseIO Bool := return (← v.bool?) != some false
def isDef (v : Val) : BaseIO Bool := return match ← v.unwrap with | undef => false | _ => true
def isProc (v : Val) : BaseIO Bool := return match ← v.unwrap with | proc _ => true | _ => false
def isMVar (v : Val) : BaseIO Bool := return match ← v.unwrap with | mvar .. => true | _ => false
def isGoal (v : Val) : BaseIO Bool := return (← v.goal?).isSome

/-- Is this a value other than `#undef`, where a reference to `#undef` also counts? -/
def isDefStrict (v : Val) : Bool := match v.unannot with | undef => false | _ => true

/-- Join a list and its tail. -/
def dottedList : List Val → Val → Val
  | [], r => r
  | es, list es' => list (es ++ es')
  | es, dotted es' r => dotted (es ++ es') r
  | es, r => dotted es r

/-- Get the first element of a nonempty list and the rest of it. -/
partial def uncons (v : Val) : BaseIO (Option (Val × Val)) := do
  match ← v.unwrap with
  | list (e :: es) => return some (e, list es)
  | dotted [] r => r.uncons
  | dotted [e] r => return some (e, r)
  | dotted (e :: es) r => return some (e, dotted es r)
  | _ => return none

/-- The elements of a possibly improper list, and what comes after them. -/
partial def elements (v : Val) : BaseIO (List Val × Val) := do
  match ← v.unwrap with
  | list es => return (es, list [])
  | dotted es r => let (es', r) ← r.elements; return (es ++ es', r)
  | _ => return ([], v)

partial def isNil (v : Val) : BaseIO Bool := do
  match ← v.unwrap with
  | list [] => return true
  | dotted [] r => r.isNil
  | _ => return false

/-- The elements of a proper list. -/
def list? (v : Val) : BaseIO (Option (List Val)) := do
  let (es, r) ← v.elements
  return if ← r.isNil then some es else none

/-- Split a list after the given number of elements. -/
def splitAt : Nat → Val → BaseIO (Option (List Val × Val))
  | 0, v => return some ([], v)
  | n + 1, v => do
    let some (e, v) ← v.uncons | return none
    return (← v.splitAt n).map fun (es, r) => (e :: es, r)

/-- Structural equality, looking through annotations and references. -/
partial def equal (v w : Val) : BaseIO Bool := do
  if let (some r, some s) := (v.ref?, w.ref?) then if r == s then return true
  match ← v.unwrap, ← w.unwrap with
  | atom x, atom y => return x == y
  | number x, number y => return x == y
  | string x, string y => return x == y
  | bool x, bool y => return x == y
  | .syntax x, .syntax y => return x == y
  | undef, undef => return true
  | mvar i _, mvar j _ => return i == j
  | proc p, proc q => return match p, q with
    | .builtin x, .builtin y => x == y
    | .closure i .., .closure j .. => i == j
    | .cont j, .cont k => j.id == k.id
    | _, _ => false
  | list xs, list ys => all xs ys
  | v@(list _), w@(dotted ..) | v@(dotted ..), w@(list _) | v@(dotted ..), w@(dotted ..) =>
    let (xs, r) ← v.elements
    let (ys, s) ← w.elements
    if ← all xs ys then r.equal s else return false
  | _, _ => return false
where
  all : List Val → List Val → BaseIO Bool
    | x :: xs, y :: ys => do if ← x.equal y then all xs ys else return false
    | [], [] => return true
    | _, _ => return false

/-- Interpret a value as a merge strategy. -/
def mergeStrategy (v : Val) : BaseIO MergeStrategy := do
  match ← v.unwrap with
  | undef => return .replace
  | proc (.builtin .mergeMap) => return .atomMap .replace
  | proc (.mergeMap s) => return .atomMap s
  | _ => return .custom v

end Val

end MM0
