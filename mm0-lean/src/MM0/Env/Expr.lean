import MM0.Lisp.Value

/-! Declarations, and the expressions and proofs inside of them.

Everything is well scoped: variables and shared subterms are de Bruijn levels of type `Fin n`. -/

namespace MM0

/-! ### Variables -/

/-- A set of bound variables, where bit `i` is the `i`th bound variable of the declaration. -/
abbrev Deps := Nat

/-- The variables in a set of dependencies. -/
def Deps.select (ds : Deps) (xs : List α) : List α :=
  ((xs.iter.zip (0...*).iter).filterMap fun (x, i) => if ds.testBit i then some x else none).toList

/-- Do two sets have a variable in common? -/
def Deps.meets (a b : Deps) : Bool := a &&& b != 0

/-- The variables that are in the first set but not in the second. -/
def Deps.minus (a b : Deps) : Deps := a ^^^ (a &&& b)

def Deps.union (ds : List Deps) : Deps := ds.foldl (· ||| ·) 0

inductive VarType where
  | bound (sort : Atom)
  | reg (sort : Atom) (deps : Deps)
  deriving BEq, Inhabited

namespace VarType

def sort : VarType → Atom
  | bound s | reg s _ => s

def target : VarType → InferTarget
  | bound s => .bound s
  | reg s _ => .reg s

end VarType

structure VarDecl where
  name : Option Atom
  type : VarType
  deriving Inhabited

/-- The arguments of a declaration: `args` variables, of which `bound` are bound variables. A regular
variable can only depend on the bound variables that are declared before it. -/
inductive Telescope : (args bound : Nat) → Type where
  | nil : Telescope 0 0
  | bound {n b} (ctx : Telescope n b) (name : Option Atom) (sort : Atom) : Telescope (n + 1) (b + 1)
  | reg {n b} (ctx : Telescope n b) (name : Option Atom) (sort : Atom) (deps : BitVec b) :
    Telescope (n + 1) b

namespace Telescope

def toList (ctx : Telescope n b) : List VarDecl := go ctx []
where
  go {n b} : Telescope n b → List VarDecl → List VarDecl
    | nil, acc => acc
    | bound ctx name s, acc => go ctx (⟨name, .bound s⟩ :: acc)
    | reg ctx name s ds, acc => go ctx (⟨name, .reg s ds.toNat⟩ :: acc)

def types (ctx : Telescope n b) : List VarType := ctx.toList.map (·.type)

/-- The names of the bound variables. -/
def boundNames (ctx : Telescope n b) : List (Option Atom) :=
  ctx.toList.filterMap fun | ⟨x, .bound _⟩ => some x | _ => none

/-- The names of the variables as lisp values. -/
def names : Telescope n b → Vector Val n
  | nil => #v[]
  | bound ctx x _ | reg ctx x _ _ => ctx.names.push (.atom (x.getD "_"))

end Telescope

/-- The maximum number of bound variables in a declaration. -/
def maxBoundVars : Nat := 55

def tooManyBoundVars : String := s!"too many bound variables (max {maxBoundVars})"

/-! ### Heaps -/

/-- Shared subterms, where `α n` is the type of terms that can refer to the first `n` elements. The
heap starts with the arguments of a declaration, and every element only refers to earlier ones. -/
structure Heap (α : Nat → Type) (args : Nat) where
  entries : Array (Σ n, α n) := #[]
  level_eq : ∀ i (h : i < entries.size), entries[i].1 = args + i := by simp

namespace Heap

variable {α : Nat → Type} {args : Nat}

instance : Inhabited (Heap α args) := ⟨{}⟩

def size (h : Heap α args) : Nat := args + h.entries.size

def push (h : Heap α args) (a : α h.size) : Heap α args where
  entries := h.entries.push ⟨h.size, a⟩
  level_eq i hi := by
    rw [Array.getElem_push]
    split
    · exact h.level_eq i _
    · simp only [Array.size_push] at hi
      simp only [size]
      omega

/-- An element of the heap, which is either an argument or a term. -/
def get (h : Heap α args) (i : Nat) (hi : i < h.size) : Fin args ⊕ α i :=
  if ha : i < args then .inl ⟨i, ha⟩ else
    have hj : i - args < h.entries.size := by simp only [size] at hi; omega
    .inr ((show h.entries[i - args].1 = i by rw [h.level_eq]; omega) ▸ h.entries[i - args].2)

/-- Compute a value for each element, given the values of the arguments. The function gets the level
of the element, the values of the earlier elements, and the element. -/
@[specialize] def evalM [Monad m] (h : Heap α args) (vals : Vector β args)
    (f : (n : Nat) → n < h.size → Vector β n → α n → m β) : m (Vector β h.size) :=
  go 0 (Nat.zero_le _) vals
where
  go (i : Nat) (hi : i ≤ h.entries.size) (acc : Vector β (args + i)) : m (Vector β h.size) :=
    if hi' : i < h.entries.size then do
      let a : α (args + i) := h.level_eq i hi' ▸ h.entries[i].2
      let b ← f _ (Nat.add_lt_add_left hi' args) acc a
      go (i + 1) hi' (acc.push b)
    else pure ((show args + i = h.size by simp only [size]; omega) ▸ acc)
  termination_by h.entries.size - i

def eval (h : Heap α args) (vals : Vector β args) (f : (n : Nat) → Vector β n → α n → β) : Vector β h.size :=
  Id.run (h.evalM vals fun n _ vals a => pure (f n vals a))

end Heap

/-! ### Expressions -/

/-- An expression that can refer to `n` variables or shared subexpressions. -/
inductive ExprNode (n : Nat) where
  | ref (i : Fin n)
  | dummy (x sort : Atom)
  | app (t : Atom) (es : List (ExprNode n))
  deriving Inhabited

/-- An expression in the context of a declaration with `args` arguments. -/
structure Expr (args : Nat) where
  heap : Heap ExprNode args
  head : ExprNode heap.size

namespace ExprNode

def toLisp (heap : Vector Val n) : ExprNode n → Val
  | ref i => heap[i]
  | dummy x _ => .atom x
  | app t es => .list (.atom t :: es.map (toLisp heap))

def dummies : ExprNode n → List (Atom × Atom)
  | ref _ => []
  | dummy x s => [(x, s)]
  | app _ es => es.flatMap dummies

end ExprNode

/-- The values of the elements of a heap, for the given arguments. -/
def Heap.toLisp (h : Heap ExprNode args) (vals : Vector Val args) : Vector Val h.size :=
  h.eval vals fun _ => ExprNode.toLisp

namespace Expr

def toLisp (e : Expr n) (args : Vector Val n) : Val := e.head.toLisp (e.heap.toLisp args)

def dummies (e : Expr n) : List (Atom × Atom) :=
  ((e.heap.entries.iter.flatMap (·.2.dummies.iter)).append e.head.dummies.iter).toList

/-- The value of a definition for the given arguments, where the dummy variables are replaced by the
results of an action. Shared subterms are only visited once. -/
partial def unfold [Monad m] (e : Expr n) (args : Vector Val n) (dummy : Atom → m Val) : m Val :=
  (go e.head (Nat.le_refl _)).run' (args.map some ++
    (Vector.replicate e.heap.entries.size none : Vector (Option Val) _))
where
  go {k} (a : ExprNode k) (hk : k ≤ e.heap.size) : StateT (Vector (Option Val) e.heap.size) m Val := do
    match a with
    | .dummy _ s => dummy s
    | .app t es => return .list (.atom t :: (← es.mapM (go · hk)))
    | .ref i =>
      let i' := i.castLE hk
      if let some v := (← get)[i'] then return v
      match e.heap.get i i'.isLt with
      | .inl _ => return .undef
      | .inr a =>
        let v ← go a (Nat.le_of_lt i'.isLt)
        modify (·.set i' (some v))
        return v

end Expr

/-! ### Proofs -/

/-- An expression, proof or conversion that can refer to `hyps` hypotheses and `n` variables or shared
subterms. It is well scoped, but the verifier has to check that it is well typed. -/
inductive ProofNode (hyps n : Nat) where
  | ref (i : Fin n)
  | dummy (x sort : Atom)
  | term (t : Atom) (es : List (ProofNode hyps n))
  /-- A hypothesis, and its statement. -/
  | hyp (i : Fin hyps) (type : ProofNode hyps n)
  /-- A theorem application, with its conclusion. The arguments are followed by the subproofs. -/
  | thm (t : Atom) (type : ProofNode hyps n) (es : List (ProofNode hyps n))
  /-- `conv tgt c p` is a proof of `tgt`, if `c : tgt = e` and `p : e`. -/
  | conv (tgt c p : ProofNode hyps n)
  | refl (e : ProofNode hyps n)
  | symm (c : ProofNode hyps n)
  | cong (t : Atom) (cs : List (ProofNode hyps n))
  /-- `unfold t es e c` is a proof of `t es = e'`, if `t es` unfolds to `e` and `c : e = e'`. -/
  | unfold (t : Atom) (es : List (ProofNode hyps n)) (e c : ProofNode hyps n)
  deriving Inhabited

structure Proof (args hyps : Nat) where
  heap : Heap (ProofNode hyps) args
  hypNodes : List (ProofNode hyps heap.size)
  head : ProofNode hyps heap.size

namespace ProofNode

/-- Use a proof in a larger scope. -/
def castLE (hk : k ≤ n) : ProofNode h k → ProofNode h n
  | ref i => ref (i.castLE hk)
  | dummy x s => dummy x s
  | term t es => term t (es.map (castLE hk))
  | hyp i e => hyp i (e.castLE hk)
  | thm t e es => thm t (e.castLE hk) (es.map (castLE hk))
  | conv t c p => conv (t.castLE hk) (c.castLE hk) (p.castLE hk)
  | refl e => refl (e.castLE hk)
  | symm c => symm (c.castLE hk)
  | cong t cs => cong t (cs.map (castLE hk))
  | unfold t es e c => unfold t (es.map (castLE hk)) (e.castLE hk) (c.castLE hk)

private unsafe def castLEImpl (_ : k ≤ n) (p : ProofNode h k) : ProofNode h n := unsafeCast p

/-- Variables are just numbers when the program is running, so there is nothing to do. -/
@[inline, implemented_by castLEImpl]
def lift (hk : k ≤ n) (p : ProofNode h k) : ProofNode h n := p.castLE hk

def toLisp (hyps : List (Option Atom)) (heap : Vector Val n) : ProofNode h n → Val
  | ref i => heap[i]
  | dummy x _ => .atom x
  | term t es | cong t es | thm t _ es => .list (.atom t :: es.map (toLisp hyps heap))
  | hyp i _ => .atom ((hyps[i]?.join).getD "_")
  | conv t c p => .list [.atom ":conv", t.toLisp hyps heap, c.toLisp hyps heap, p.toLisp hyps heap]
  | refl e => e.toLisp hyps heap
  | symm c => .list [.atom ":sym", c.toLisp hyps heap]
  | unfold t es _ c =>
    .list [.atom ":unfold", .atom t, .list (es.map (toLisp hyps heap)), c.toLisp hyps heap]

def dummies : ProofNode h n → List (Atom × Atom)
  | dummy x s => [(x, s)]
  | term _ es | cong _ es | thm _ _ es => es.flatMap dummies
  | conv t c p => t.dummies ++ c.dummies ++ p.dummies
  | refl e => e.dummies
  | symm c => c.dummies
  | unfold _ es _ c => es.flatMap dummies ++ c.dummies
  | ref _ | hyp .. => []

/-- Follow references until something else, except for arguments. -/
partial def deref (heap : Heap (ProofNode h) args) (p : ProofNode h heap.size) : ProofNode h heap.size :=
  match p with
  | .ref i => match heap.get i i.isLt with
    | .inr p => deref heap (p.lift (Nat.le_of_lt i.isLt))
    | .inl _ => .ref i
  | p => p

end ProofNode

namespace Proof

def heapToLisp (p : Proof args h) (hyps : List (Option Atom)) (vals : Vector Val args) :
    Vector Val p.heap.size :=
  p.heap.eval vals fun _ => ProofNode.toLisp hyps

def dummies (p : Proof args h) : List (Atom × Atom) :=
  ((p.heap.entries.iter.flatMap (·.2.dummies.iter)).append p.head.dummies.iter).toList

end Proof

/-! ### Declarations -/

structure Sort' where
  name : Atom
  span : FileSpan
  full : Span
  doc : Option String := none
  mods : Modifiers

/-- What all declarations have. -/
structure DeclHeader where
  name : Atom
  span : FileSpan
  full : Span
  doc : Option String := none
  {arity : Nat}
  {bound : Nat}
  args : Telescope arity bound

inductive TermKind (args : Nat) where
  | term
  /-- A definition, where the value is missing if there was an error in it. -/
  | def (access : DefAccess) (value : Option (Expr args))

structure Term extends DeclHeader where
  /-- The number of terms that were declared before this one. -/
  index : Nat := 0
  ret : Atom
  deps : BitVec bound
  kind : TermKind arity

def Term.isDef (t : Term) : Bool := match t.kind with | .def .. => true | .term => false

def Term.isLocal (t : Term) : Bool := t.kind matches .def .local _

inductive ThmKind (args hyps : Nat) where
  | axiom
  /-- A theorem, where the proof is missing if there was an error in it. -/
  | theorem (isPublic : Bool) (proof : Option (Proof args hyps))

structure Thm extends DeclHeader where
  heap : Heap ExprNode arity
  hyps : List (Option Atom × ExprNode heap.size)
  ret : ExprNode heap.size
  kind : ThmKind arity hyps.length

namespace Thm

def isAxiom (t : Thm) : Bool := match t.kind with | .axiom => true | _ => false

def hypNames (t : Thm) : List (Option Atom) := t.hyps.map (·.1)

/-- The hypotheses and conclusion of a theorem, for the given arguments. -/
def instantiate (t : Thm) (args : Vector Val t.arity) : List Val × Val :=
  let heap := t.heap.toLisp args
  (t.hyps.map (·.2.toLisp heap), t.ret.toLisp heap)

end Thm

inductive Decl where
  | term (t : Term)
  | thm (t : Thm)

namespace Decl

def header : Decl → DeclHeader
  | term t => t.toDeclHeader
  | thm t => t.toDeclHeader

def name (d : Decl) : Atom := d.header.name
def span (d : Decl) : FileSpan := d.header.span
def doc (d : Decl) : Option String := d.header.doc

/-- The keyword and modifier of a declaration. -/
def keyword : Decl → DeclKind
  | term t => match t.kind with
    | .term => .term
    | .def access _ => .def access
  | thm t => match t.kind with
    | .axiom => .axiom
    | .theorem isPublic _ => .theorem isPublic

def withDoc (doc : Option String) : Decl → Decl
  | term t => .term { t with doc }
  | thm t => .thm { t with doc }

/-- What the declaration is called in error messages. -/
def kind : Decl → String
  | term _ => "term"
  | thm _ => "theorem"

end Decl

/-- The first elements of a list as a vector, where missing elements are `#undef`. -/
def argVector (n : Nat) (es : List Val) : Vector Val n :=
  let es := es.toArray
  .ofFn fun i => es[i]?.getD .undef

end MM0
