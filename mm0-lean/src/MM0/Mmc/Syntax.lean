import MM0.Mmc.Program

/-! The syntax of MMC programs, after names have been resolved.

`Exp procs n` is an expression with `n` variables in scope, that can call `procs` procedures. Patterns bind
variables: a `PatExp procs m n` is a pattern in a scope with `m` variables, and after it there are `n`. -/

namespace MM0.Mmc

inductive Field where
  | name (x : Atom)
  | number (i : Nat)

/-- An operator that only evaluates its second operand if it is needed. -/
inductive Lazy where
  | and | or

inductive Callee (procs : Nat) : Type where
  | proc (f : Fin procs)
  | syscall (f : Syscall)

/-- The annotations of a parameter. -/
structure ArgAttr where
  isMut : Bool := false
  /-- The type of the global variable that the parameter refers to. -/
  global? : Option Ty := none

mutual

inductive Exp (procs : Nat) : Nat → Type where
  | mk {n} (span : Span) (kind : ExpKind procs n) : Exp procs n

inductive ExpKind (procs : Nat) : Nat → Type where
  | var {n} (i : Fin n) : ExpKind procs n
  | const {n} (x : Atom) (c : ConstDecl) : ExpKind procs n
  | int {n} (k : Int) : ExpKind procs n
  | bool {n} (b : Bool) : ExpKind procs n
  | unit {n} : ExpKind procs n
  /-- Something that has to be filled in. -/
  | hole {n} : ExpKind procs n
  /-- An expression from a scope with fewer variables. -/
  | outer {m n} (h : m ≤ n) (e : Exp procs m) : ExpKind procs n
  | unop {n} (op : Unop) (e : Exp procs n) : ExpKind procs n
  | binop {n} (op : Binop) (a b : Exp procs n) : ExpKind procs n
  | lazy {n} (op : Lazy) (a b : Exp procs n) : ExpKind procs n
  | typed {n} (e : Exp procs n) (t : TyExp procs n) : ExpKind procs n
  | as {n} (e : Exp procs n) (t : TyExp procs n) : ExpKind procs n
  /-- Use a value at another type, given a proof that this is possible. -/
  | cast {n} (e : Exp procs n) (pf : OptExp procs n) : ExpKind procs n
  | pun {n} (e : Exp procs n) (pf : OptExp procs n) : ExpKind procs n
  | sn {n} (e : Exp procs n) (pf : OptExp procs n) : ExpKind procs n
  | list {n} (es : Exps procs n) : ExpKind procs n
  | index {n} (a i : Exp procs n) (pf : OptExp procs n) : ExpKind procs n
  | slice {n} (a i len : Exp procs n) (pf : OptExp procs n) : ExpKind procs n
  | proj {n} (e : Exp procs n) (span : Span) (field : Field) : ExpKind procs n
  | deref {n} (e : Exp procs n) : ExpKind procs n
  | ghost {n} (e : Exp procs n) : ExpKind procs n
  | ref {n} (e : Exp procs n) : ExpKind procs n
  | borrow {n} (e : Exp procs n) : ExpKind procs n
  /-- An MM0 expression with values for its variables. -/
  | mm0 {n} (id : Nat) (e : Template) (vars : Exps procs n) : ExpKind procs n
  | uninit {n} : ExpKind procs n
  | sizeof {n} (t : TyExp procs n) : ExpKind procs n
  | typeof {n} (e : Exp procs n) : ExpKind procs n
  | assert {n} (e : Exp procs n) : ExpKind procs n
  /-- Every variable that can be changed by the assignment gets a second variable with its old value. -/
  | assign {n} (lhs rhs : Exp procs n) (old : List (Atom × Fin n)) : ExpKind procs n
  | entail {n} (es : Exps procs n) : ExpKind procs n
  | block {n} (b : Block procs n) : ExpKind procs n
  | ite {n} (c t e : Exp procs n) : ExpKind procs n
  /-- A condition where both branches have a proof of what is known. -/
  | dite {n} (h : Atom) (c : Exp procs n) (t e : Exp procs (n + 1)) : ExpKind procs n
  | while {n} (muts : List (Fin n)) (variant : OptVariant procs n) (cond : Exp procs n)
    (body : LoopBody procs n) (hasBreak : Bool) : ExpKind procs n
  | break {n} (e : Exp procs n) : ExpKind procs n
  | continue {n} (es : Exps procs n) (variant : OptExp procs n) : ExpKind procs n
  | return {n} (es : Exps procs n) : ExpKind procs n
  | unreachable {n} (pf : Exp procs n) : ExpKind procs n
  /-- The position is the one of the name. -/
  | call {n} (span : Span) (x : Atom) (f : Callee procs) (sig : Signature) (tys : TyExps procs n) (args : Exps procs n)
    (variant : OptExp procs n) : ExpKind procs n
  /-- A use of something that has an error. -/
  | failed {n} : ExpKind procs n

/-- The body of a loop, which can have a name for the fact that the condition holds. -/
inductive LoopBody (procs : Nat) : Nat → Type where
  | plain {n} (b : Block procs n) : LoopBody procs n
  | hyp {n} (h : Atom) (b : Block procs (n + 1)) : LoopBody procs n

inductive Block (procs : Nat) : Nat → Type where
  /-- The end of a block, where the last expression is its value. -/
  | done {n} (e : OptExp procs n) : Block procs n
  | effect {n} (e : Exp procs n) (rest : Block procs n) : Block procs n
  /-- An assignment, where the rest of the block can use the old value of the changed variables. -/
  | assign {n} (span : Span) (lhs rhs : Exp procs n) (old : List (Atom × Fin n))
    (rest : Block procs (n + old.length)) : Block procs n
  | let {m n} (p : PatExp procs m n) (rhs : Exp procs m) (rest : Block procs n) : Block procs m

inductive TyExp (procs : Nat) : Nat → Type where
  /-- A type without expressions in it. -/
  | const {n} (t : Ty) : TyExp procs n
  | infer {n} (span : Span) : TyExp procs n
  | array {n} (t : TyExp procs n) (size : Exp procs n) : TyExp procs n
  /-- A type with one type inside. -/
  | unary {n} (mk : Ty → Ty) (t : TyExp procs n) : TyExp procs n
  /-- A reference with an unknown lifetime. -/
  | reference {n} (mk : Lifetime → Ty → Ty) (t : TyExp procs n) : TyExp procs n
  | binary {n} (mk : Ty → Ty → Ty) (s t : TyExp procs n) : TyExp procs n
  | nary {n} (mk : List Ty → Ty) (ts : TyExps procs n) : TyExp procs n
  | addr {n} (e : Exp procs n) : TyExp procs n
  | sn {n} (e : Exp procs n) : TyExp procs n
  | struct {m n} (fields : Params procs m n) : TyExp procs m
  | all {m n} (ps : PatExps procs m n) (t : TyExp procs n) : TyExp procs m
  | ite {n} (c : Exp procs n) (t e : TyExp procs n) : TyExp procs n
  | pure {n} (e : Exp procs n) : TyExp procs n
  | hasTy {n} (e : Exp procs n) (t : TyExp procs n) : TyExp procs n
  | user {n} (span : Span) (x : Atom) (d : TypeDecl) (tys : TyExps procs n) (args : Exps procs n) :
    TyExp procs n
  | failed {n} : TyExp procs n

/-- A pattern. The variable of a tuple comes after those of its parts. -/
inductive PatExp (procs : Nat) : Nat → Nat → Type where
  /-- The number is used by the type checker, where a variable stays the same if it is checked twice. -/
  | name {n} (span : Span) (x : Atom) (id : Option VarId) : PatExp procs n (n + 1)
  | typed {m n} (p : PatExp procs m n) (t : TyExp procs m) : PatExp procs m n
  | tuple {m n} (span : Span) (ps : PatExps procs m n) : PatExp procs m (n + 1)

inductive PatExps (procs : Nat) : Nat → Nat → Type where
  | nil {n} : PatExps procs n n
  | cons {k m n} (p : PatExp procs k m) (ps : PatExps procs m n) : PatExps procs k n

/-- Parameters or fields. -/
inductive Params (procs : Nat) : Nat → Nat → Type where
  | nil {n} : Params procs n n
  | arg {k m n} (span : Span) (attr : ArgAttr) (p : PatExp procs k m) (rest : Params procs m n) :
    Params procs k n
  /-- A name for a value, which is not an argument. -/
  | let {k m n} (span : Span) (attr : ArgAttr) (p : PatExp procs k m) (e : Exp procs k)
    (rest : Params procs m n) : Params procs k n

/- Lists and options of expressions, because `List` and `Option` are not possible inside of a type
where the number of variables changes -/

inductive Exps (procs : Nat) : Nat → Type where
  | nil {n} : Exps procs n
  | cons {n} (e : Exp procs n) (es : Exps procs n) : Exps procs n

inductive OptExp (procs : Nat) : Nat → Type where
  | none {n} : OptExp procs n
  | some {n} (e : Exp procs n) : OptExp procs n

inductive OptVariant (procs : Nat) : Nat → Type where
  | none {n} : OptVariant procs n
  | down {n} (e : Exp procs n) : OptVariant procs n
  | upTo {n} (e : Exp procs n) (inclusive : Bool) (bound : Exp procs n) : OptVariant procs n

inductive TyExps (procs : Nat) : Nat → Type where
  | nil {n} : TyExps procs n
  | cons {n} (t : TyExp procs n) (ts : TyExps procs n) : TyExps procs n

end

def Exps.toList : Exps procs n → List (Exp procs n)
  | nil => []
  | cons e es => e :: es.toList

def TyExps.toList : TyExps procs n → List (TyExp procs n)
  | nil => []
  | cons t ts => t :: ts.toList

def OptExp.toOption : OptExp procs n → Option (Exp procs n)
  | none => .none
  | some e => .some e

def OptVariant.toOption : OptVariant procs n → Option (Variant (Exp procs n))
  | none => .none
  | down e => .some (.down e)
  | upTo e inclusive bound => .some (.upTo e inclusive bound)

instance : Coe (List (Exp procs n)) (Exps procs n) := ⟨(·.foldr .cons .nil)⟩
instance : Coe (List (TyExp procs n)) (TyExps procs n) := ⟨(·.foldr .cons .nil)⟩
instance : Coe (Option (Exp procs n)) (OptExp procs n) := ⟨fun | none => .none | some e => .some e⟩
instance : Coe (Option (Variant (Exp procs n))) (OptVariant procs n) := ⟨fun
  | none => .none
  | some (.down e) => .down e
  | some (.upTo e inclusive bound) => .upTo e inclusive bound⟩

def Exp.span : Exp procs n → Span
  | mk sp _ => sp

/-- The variables that can be changed by assigning to an expression. -/
partial def Exp.origins : Exp procs n → List (Fin n)
  | mk _ (.var i) => [i]
  | mk _ (.index e _ _) | mk _ (.slice e _ _ _) | mk _ (.proj e _ _) | mk _ (.ghost e) | mk _ (.borrow e) => e.origins
  | mk _ (.ite _ a b) => a.origins ++ b.origins
  | _ => []

/-- An assignment. Both lists contain the variables that can be changed, with the names for their old and
for their new values. -/
structure AssignExp (procs n : Nat) where
  lhs : Exp procs n
  rhs : Exp procs n
  old : List (Atom × Fin n)
  new : List (Atom × Fin n)

def AssignExp.toExp (a : AssignExp procs n) (sp : Span) : Exp procs n := .mk sp (.assign a.lhs a.rhs a.old)

instance : Inhabited (Exp procs n) := ⟨.mk default .hole⟩
instance : Inhabited (TyExp procs n) := ⟨.failed⟩

def PatExp.span : PatExp procs m n → Span
  | name sp _ _ | tuple sp _ => sp
  | typed p _ => p.span

def PatExps.length : PatExps procs m n → Nat
  | nil => 0
  | cons _ ps => ps.length + 1

/-- A result with the new value of a `mut` parameter. -/
structure Out (procs n : Nat) where
  /-- The number of the parameter. -/
  param : Nat
  name : Atom
  span : Span
  ty : Option (TyExp procs n)

/-- The results with new values, which can use each other, followed by the other results. -/
inductive Results (procs : Nat) : Nat → Type where
  | out {n} (o : Out procs n) (rest : Results procs (n + 1)) : Results procs n
  | rest {m n} (rs : Params procs m n) : Results procs m

/-- A procedure, where the parameters are in scope of everything after them. -/
inductive ProcExp (procs : Nat) : Type where
  | mk {n} (isFunc : Bool) (tyParams : Nat) (params : Params procs 0 n) (results : Results procs n)
    (variant : Option (Variant (Exp procs n))) (body : Block procs n)

/-- A declaration. -/
inductive ItemExp (procs : Nat) : Type where
  | proc (isIntrinsic : Option Syscall) (p : ProcExp procs)
  | decl {n} (isConst : Bool) (p : PatExp procs 0 n) (rhs : Exp procs 0)
  | type {n} (tyParams : Nat) (params : Params procs 0 n) (value : TyExp procs n)

end MM0.Mmc
