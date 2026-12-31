import MM0.Elab.Term

/-! Converting lisp expressions and proofs to the representation used in the environment.

Equal subexpressions are identified, and the ones that are used more than once are put in a heap. -/

namespace MM0

open Std (HashMap)

/-- A node of an expression, proof or conversion, where children are identified by number. -/
inductive Node where
  | var (i : Nat)
  | dummy (x sort : Atom)
  | term (t : Atom) (es : List Nat)
  | hyp (i e : Nat)
  | thm (t : Atom) (es : List Nat) (type : Nat)
  | conv (target c p : Nat)
  | refl (e : Nat)
  | symm (c : Nat)
  | cong (t : Atom) (cs : List Nat)
  | unfold (t : Atom) (es : List Nat) (e c : Nat)
  deriving BEq, Hashable, Inhabited

def Node.isConv : Node → Bool
  | refl _ | symm _ | cong .. | unfold .. => true
  | _ => false

/-- What a lisp value is converted to. -/
inductive ProofKind where
  | expr | proof | conv
  deriving BEq, Hashable

namespace Builder

private structure Entry where
  node : Node
  /-- Is this used more than once? -/
  shared : Bool
  vars : Deps
  deriving Inhabited

private structure State where
  index : HashMap Node Nat := ∅
  entries : Array Entry := #[]
  /-- The results for values that were already converted, by their address. There is no result while a
  value is being converted. The values are included to make sure that addresses are not reused. -/
  cache : HashMap (ProofKind × USize) (Val × Option Nat) := ∅
  hyps : HashMap Atom Nat := ∅
  /-- The number of bound variables. -/
  bound : Nat := 0
  deriving Inhabited

private def State.push (st : State) (node : Node) (shared : Bool) (vars : Deps) : State := { st with
  index := st.index.insert node st.entries.size
  entries := st.entries.push { node, shared, vars } }

end Builder

/-- The nodes for a declaration with the given number of arguments. -/
structure Builder (args : Nat) where
  env : Env
  lctx : LocalContext
  /-- The declaration that is being converted, which is used for the positions of errors. -/
  decl : FileSpan
  /-- The number of each argument. -/
  vars : HashMap Atom Nat
  private state : IO.Ref Builder.State

namespace Builder

/-- A builder where only the arguments of the declaration have been added. -/
def new (decl : FileSpan) (lctx : LocalContext) (ctx : Telescope n b) : Elab (Builder n) := do
  let arg (st : State) : VarDecl × Nat → State
    | (⟨_, .bound _⟩, i) => { st.push (.var i) true (1 <<< st.bound) with bound := st.bound + 1 }
    | (⟨_, .reg _ ds⟩, i) => st.push (.var i) true ds
  let args := ctx.toList.zipIdx
  return {
    env := ← getEnv, lctx, decl
    vars := args.foldl (fun m (d, i) => d.name.elim m (m.insert · i)) ∅
    state := ← IO.mkRef (args.foldl arg {}) }

/-- Continue in the current environment, with a different local context. -/
def withContext (b : Builder n) (decl : FileSpan) (lctx : LocalContext) : Elab (Builder n) :=
  return { b with env := ← getEnv, lctx, decl }

variable (b : Builder n)

private def entry (i : Nat) : Elab Entry := return (← b.state.get).entries[i]!

/-- Refer to a node that is already used. -/
def reuse (i : Nat) : Elab Nat := do
  b.state.modify fun st => { st with entries := st.entries.modify i ({ · with shared := true }) }
  return i

/-- Add a node, or find an equal node. -/
def add (node : Node) : Elab Nat := do
  if let some i := (← b.state.get).index[node]? then return ← b.reuse i
  b.state.modifyGet fun st =>
    let i := st.entries.size
    (i, match node with
      | .dummy .. => { st.push node false (1 <<< st.bound) with bound := st.bound + 1 }
      | .term _ es => st.push node false (.union (es.map (st.entries[·]!.vars)))
      | _ => st.push node false 0)

private def throwNear (pos : Option FileSpan) (msg : String) : Elab α := throwAt (b.decl.within pos) msg

/-! ### Conversions -/

def isConv (i : Nat) : Elab Bool := return (← b.entry i).node.isConv

def asConv (i : Nat) : Elab Nat := do if ← b.isConv i then return i else b.add (.refl i)

/-- The left or right hand side of a conversion. -/
private partial def convSide (right : Bool) (i : Nat) : Elab Nat := do
  match (← b.entry i).node with
  | .refl e => b.reuse e
  | .symm c => convSide (!right) c
  | .cong t cs => b.add (.term t (← cs.mapM (convSide right)))
  | .unfold t es _ c => if right then convSide true c else b.add (.term t es)
  | _ => return i

/-- Unfold a term with the given arguments, given a conversion from the result. -/
def addUnfold (t : Atom) (es : List Nat) (c : Nat) : Elab Nat := do
  es.forM fun e => discard (b.reuse e)
  discard <| b.add (.term t es)
  b.add (.unfold t es (← b.convSide false c) c)

/-- Add an application of a term, which is a conversion if one of the arguments is. -/
def addTermOrCong (t : Atom) (es : List Nat) : Elab Nat := do
  if ← es.anyM b.isConv then b.add (.cong t (← es.mapM b.asConv)) else b.add (.term t es)

/-! ### Theorems -/

/-- Substitute into the conclusion of a theorem. -/
private partial def subst (t : Thm) (args : Vector Nat t.arity) : Elab Nat := do
  let init : Vector (Option Nat) t.heap.size :=
    args.map some ++ (Vector.replicate t.heap.entries.size none : Vector (Option Nat) _)
  let cache ← IO.mkRef init
  let rec go {k} (hk : k ≤ t.heap.size) : ExprNode k → Elab Nat
    | .dummy x s => b.add (.dummy x s)
    | .app f es => do b.add (.term f (← es.mapM (go hk)))
    | .ref i => do
      let i' : Fin t.heap.size := i.castLE hk
      if let some n := (← cache.get)[i'] then return ← b.reuse n
      match t.heap.get i i'.isLt with
      | .inl _ => return 0
      | .inr e =>
        let n ← go (Nat.le_of_lt i'.isLt) e
        cache.modify (·.set i' (some n))
        return n
  go (Nat.le_refl _) t.ret

/-- Apply a theorem to arguments and subproofs. -/
def addThm (t : Thm) (es : List Nat) : Elab Nat := do
  let args := es.toArray
  b.add (.thm t.name es (← b.subst t (.ofFn fun i => args[i]?.getD 0)))

/-- The pairs of arguments of a theorem that must not have variables in common. -/
private def disjointPairs (types : List VarType) : List (Nat × Nat) := go [] types.zipIdx
where
  go (bvs : List Nat) : List (VarType × Nat) → List (Nat × Nat)
    | [] => []
    | (.bound _, i) :: rest => (List.range i).map (·, i) ++ go (bvs ++ [i]) rest
    | (.reg _ ds, i) :: rest =>
      bvs.zipIdx.filterMap (fun (j, k) => if ds.testBit k then none else some (j, i)) ++ go bvs rest

/-! ### Converting values -/

/-- Convert each value at most once. -/
private def cached (kind : ProofKind) (v : Val) (convert : Option FileSpan → Val → Elab Nat) : Elab Nat := do
  let pos ← v.pos?
  let v ← v.unwrap
  let key := (kind, v.address)
  match (← b.state.get).cache[key]? with
  | some (_, some i) => b.reuse i
  | some (_, none) => b.throwNear pos "cyclic proof"
  | none =>
    let save (r : Option Nat) := b.state.modify fun st => { st with cache := st.cache.insert key (v, r) }
    save none
    let i ← convert pos v
    save (some i)
    return i

private def addVar (pos : Option FileSpan) (x : Atom) : Elab Nat := do
  if let some i := b.vars[x]? then return ← b.add (.var i)
  let some { dummy := true, type := .bound s _ } := b.lctx.vars[x]?
    | b.throwNear pos s!"variable '{x}' not found"
  if b.env.sortIs s .strict || b.env.sortIs s .free then
    b.throwNear pos s!"dummy variable \{{x}: {s}} not permitted for sort"
  b.add (.dummy x s)

private def unassigned (pos : Option FileSpan) (v : Val) (target : InferTarget) : Elab α := do
  b.throwNear pos s!"{← display v}: {target}"

private def usesSorry (pos : Option FileSpan) : Elab α := do
  throwE (.warning (b.decl.within pos) "proof uses sorry")

private def badExpr (pos : Option FileSpan) (v : Val) : Elab α := do
  b.throwNear pos s!"bad expression {← display v}"

/-- Convert an expression in a declaration. -/
partial def addExpr (e : Val) : Elab Nat := b.cached .expr e fun pos v => do
  match v with
  | .atom ":sorry" => b.usesSorry pos
  | .atom x => b.addVar pos x
  | .mvar _ target => b.unassigned pos v target
  | _ =>
    let (hd :: es, r) ← v.elements | b.badExpr pos v
    let t ← expectAtom b.decl hd
    if (b.env.term? t).isNone then throwOn b.decl hd s!"term '{t}' not declared"
    let es ← es.mapM addExpr
    unless ← r.isNil do b.badExpr pos v
    b.add (.term t es)

/-- Add a hypothesis, given its position in the list of hypotheses and its statement. -/
def addHyp (x : Atom) (i e : Nat) : Elab Nat := do
  let n ← b.add (.hyp i e)
  b.state.modify fun st => { st with hyps := st.hyps.insert x n }
  return n

mutual

private partial def addProofExpr (kind : ProofKind) (e : Val) : Elab Nat := b.cached kind e fun pos v => do
  match v with
  | .atom ":sorry" => b.usesSorry pos
  | .atom x => match kind with
    | .expr => b.addVar pos x
    | .conv => b.add (.refl (← b.addVar pos x))
    | .proof =>
      let some (_, p) := b.lctx.proofs[x]? | b.throwNear pos s!"hypothesis '{x}' not found"
      if let (some i, .atom y) := ((← b.state.get).hyps[x]?, p) then
        if x == y then return ← b.reuse i
      addProofExpr .proof p
  | .mvar _ target => b.unassigned pos v target
  | .goal type => b.throwNear pos s!"|- {← display type}"
  | _ =>
    let (hd :: es, r) ← v.elements | b.badExpr pos v
    let x ← expectAtom b.decl hd
    match b.env.decls[x]? with
    | some (.term _) => b.addTermOrCong x (← es.mapM (addProofExpr .expr))
    | some (.thm t) => addThmApp pos v hd t es
    | none =>
      let incorrect (what : String) : Elab Nat := do b.throwNear pos s!"incorrect {what} {← display v}"
      match x, es, ← r.isNil with
      | ":conv", [target, c, p], true => do
        let target ← addProofExpr .expr target
        let c ← b.asConv (← addProofExpr .conv c)
        b.add (.conv target c (← addProofExpr .proof p))
      | ":conv", _, _ => incorrect ":conv format"
      | ":sym", [c], true => do b.add (.symm (← b.asConv (← addProofExpr .conv c)))
      | ":sym", _, _ => incorrect ":sym format"
      | ":unfold", [t, es, c], true | ":unfold", [t, es, _, c], true =>
        let some t := (← t.atom?).filter fun t => (b.env.term? t).isSome
          | throwOn b.decl t "expected a term"
        let es ← (← es.elements).1.mapM (addProofExpr .expr)
        b.addUnfold t es (← b.asConv (← addProofExpr .conv c))
      | ":unfold", _, _ => incorrect ":unfold format"
      | _, _, _ => throwOn b.decl hd s!"term/theorem '{x}' not declared"

private partial def addThmApp (pos : Option FileSpan) (v hd : Val) (t : Thm) (es : List Val) : Elab Nat := do
  let ns ← es.zipIdx.mapM fun (e, i) => addProofExpr (if i < t.arity then .expr else .proof) e
  if ns.length != t.arity + t.hyps.length then
    b.throwNear pos s!"incorrect number of theorem arguments: {← display v}"
  let vars := (← (ns.take t.arity).mapM fun n => return (← b.entry n).vars).toArray
  let bad := (disjointPairs t.args.types).filter fun (i, j) => vars[i]!.meets vars[j]!
  unless bad.isEmpty do
    let names := t.args.toList.toArray.map (·.name.getD "_")
    let es := es.toArray
    let msgs ← bad.mapM fun (i, j) =>
      return s!"\n  ({names[i]!}, {names[j]!}) -> ({← pretty es[i]!}, {← pretty es[j]!})"
    throwOn b.decl hd s!"disjoint variable violation at {t.name}{String.join msgs}"
  b.addThm t ns

end

/-- Convert a proof. -/
def addProof (p : Val) : Elab Nat := b.addProofExpr .proof p

/-! ### Extracting the results -/

def isShared (i : Nat) : Elab Bool := return (← b.entry i).shared

/-- The nodes of a finished builder, and the position in the heap of every shared node. -/
private structure Layout where
  entries : Array Entry
  positions : Array Nat

private def layout : Elab Layout := do
  let entries := (← b.state.get).entries
  let positions := (entries.foldl (init := (#[], 0)) fun (ps, k) e => (ps.push k, if e.shared then k + 1 else k)).1
  return { entries, positions }

namespace Layout

/-- Get a node in the scope of the first `n` elements of the heap. -/
@[specialize] private def node (l : Layout) (i : Nat) (ref : Fin n → α) (inline : Node → α) [Inhabited α] : α :=
  let e := l.entries[i]!
  if e.shared then
    let k := l.positions[i]!
    if h : k < n then ref ⟨k, h⟩ else panic! "a node is used before it is defined"
  else inline e.node

/-- Put the shared nodes after the arguments in a heap. -/
@[specialize] private def heap (l : Layout) (args : Nat) (make : (n : Nat) → Node → α n) : Heap α args :=
  (l.entries.extract args).foldl (init := {}) fun h e => if e.shared then h.push (make h.size e.node) else h

mutual

private partial def expr (l : Layout) (n i : Nat) : ExprNode n := l.node i .ref (l.exprNode n)

private partial def exprNode (l : Layout) (n : Nat) : Node → ExprNode n
  | .dummy x s => .dummy x s
  | .term t es => .app t (es.map (l.expr n))
  | _ => panic! "expression contains a proof"

end

mutual

private partial def proof (l : Layout) (hyps n i : Nat) : ProofNode hyps n := l.node i .ref (l.proofNode hyps n)

private partial def proofNode (l : Layout) (hyps n : Nat) (node : Node) : ProofNode hyps n :=
  let go := l.proof hyps n
  match node with
  | .var _ => panic! "variables are always shared"
  | .dummy x s => .dummy x s
  | .term t es => .term t (es.map go)
  | .hyp i e => if h : i < hyps then .hyp ⟨i, h⟩ (go e) else panic! "unknown hypothesis"
  | .thm t es e => .thm t (go e) (es.map go)
  | .conv t c p => .conv (go t) (go c) (go p)
  | .refl e => .refl (go e)
  | .symm c => .symm (go c)
  | .cong t cs => .cong t (cs.map go)
  | .unfold t es e c => .unfold t (es.map go) (go e) (go c)

end

end Layout

/-- The heap of a builder, and a function to get the node with a given number. -/
structure Result (α : Nat → Type) (args : Nat) where
  heap : Heap α args
  node : Nat → α heap.size

def exprs : Elab (Result ExprNode n) := do
  let l ← b.layout
  let heap := l.heap n l.exprNode
  return { heap, node := l.expr heap.size }

def proofs (hyps : Nat) : Elab (Result (ProofNode hyps) n) := do
  let l ← b.layout
  let heap := l.heap n (l.proofNode hyps)
  return { heap, node := l.proof hyps heap.size }

/-- Finish the builder, and get the expression with the given number. -/
def expr (i : Nat) : Elab (Expr n) := do
  let r ← b.exprs
  return ⟨r.heap, r.node i⟩

/-- Finish the builder, and get the proof with the given number. -/
def proof (hyps : Nat) (hypNodes : List Nat) (i : Nat) : Elab (Proof n hyps) := do
  let r ← b.proofs hyps
  return ⟨r.heap, hypNodes.map r.node, r.node i⟩

end Builder

end MM0
