import MM0.Print.Pretty

/-! Checking declarations before they are added to the environment.

The types already guarantee that variables and heap elements are only used after they are defined, and
that the arguments of a declaration only depend on earlier bound variables. -/

namespace MM0

open Std (HashMap HashSet)

inductive VerifyError where
  | usesSorry
  /-- This is an error, but the declaration is added anyway. -/
  | tooManyVars
  | other (msg : String)

instance : ToString VerifyError where
  toString
    | .usesSorry => "Definition or theorem uses `sorry`"
    | .tooManyVars => s!"Maximum number of bound variables exceeded (max {maxBoundVars})"
    | .other msg => msg

namespace Verify

/-- The sort of an expression, whether it is a bound variable, and the variables in it. -/
private structure ExprType where
  sort : Atom
  isBound : Bool
  deps : Deps
  deriving Inhabited

private structure State where
  /-- The number of bound variables. -/
  bound : Nat := 0
  /-- The dummy variables, and which bound variables they are. -/
  dummies : HashMap Atom Deps := ∅
  hyps : HashSet Nat := ∅
  /-- The variables in each element of the heap of a proof. -/
  heapDeps : Array Deps := #[]
  /-- The theorem whose arguments are being checked. -/
  inThm : Option Atom := none

private abbrev M := ReaderT Env (StateRefT State (EIO VerifyError))

private instance : Inhabited (M α) := ⟨throw .usesSorry⟩

private def fail (msg : String) : M α := throw (.other msg)

private def check (b : Bool) (msg : String) : M Unit := unless b do fail msg

private def sortIs (s : Atom) (m : Modifier) : M Bool := do
  let some s := (← read).sorts[s]? | fail s!"sort {s} is not in the environment"
  return s.mods.has m

private def getTerm (t : Atom) : M Term := do
  let some t := (← read).term? t | fail s!"term {t} is not in the environment"
  return t

private def sortError (expected got : Atom) : String := s!"Expected sort {expected}, got {got}"

/-- Add a bound variable. -/
private def newBound (s : Atom) : M ExprType := do
  let i := (← get).bound
  if i ≥ maxBoundVars then throw .tooManyVars
  modify ({ · with bound := i + 1 })
  return { sort := s, isBound := true, deps := 1 <<< i }

private def checkArgs : Telescope n b → M (Vector ExprType n)
  | .nil => return #v[]
  | .bound ctx _ s => do
    let types ← checkArgs ctx
    check (!(← sortIs s .strict)) "Bound variable declared in a `strict` sort"
    return types.push (← newBound s)
  | .reg ctx _ s ds => do
    let types ← checkArgs ctx
    discard <| sortIs s .pure
    return types.push { sort := s, isBound := false, deps := ds.toNat }

private def checkDummy (x s : Atom) : M ExprType := do
  check (!(← sortIs s .strict)) "Bound variable declared in a `strict` sort"
  check (!(← sortIs s .free)) "Dummy variable declared in a `free` sort"
  check (!(← get).dummies.contains x) s!"Dummy {x} declared more than once"
  let ty ← newBound s
  modify fun st => { st with dummies := st.dummies.insert x ty.deps }
  return ty

private def badStructure : String := "Expression or proof store has structural issues"

/-- Check an expression in a declaration. Dummy variables are only allowed in definitions. -/
private partial def checkExpr (dummies : Bool) (types : Vector ExprType n) : ExprNode n → M ExprType
  | .ref i => return types[i]
  | .dummy x s => if dummies then checkDummy x s else fail "Dummy variable in a theorem declaration"
  | .app t es => do
    let td ← getTerm t
    check (es.length == td.arity) badStructure
    let mut bvs := #[]
    let mut deps := 0
    for (e, ty) in es.iter.zip td.args.types.iter do
      let et ← checkExpr dummies types e
      check (et.sort == ty.sort) s!"at {t}: {sortError ty.sort et.sort}"
      match ty with
      | .bound _ =>
        check et.isBound s!"at {t}: Expected bound variable, got expression"
        bvs := bvs.push et.deps
      | .reg _ ds => deps := deps ||| (Deps.select ds bvs.toList).foldl .minus et.deps
    return { sort := td.ret, isBound := false
             deps := .union (deps :: Deps.select td.deps.toNat bvs.toList) }

private def checkTerm (t : Term) : M Unit := do
  check (t.kind matches .def _ && [∅, {.local}, {.abstract}].contains t.vis || t.vis.isEmpty) "invalid visibility"
  let args ← checkArgs t.args
  check (!(← sortIs t.ret .pure)) "Term declared in a `pure` sort"
  match t.kind with
  | .term => return
  | .def none => throw .usesSorry
  | .def (some v) =>
    let types ← v.heap.evalM args fun _ _ => checkExpr true
    let ty ← checkExpr true types v.head
    check (t.ret == ty.sort) (sortError ty.sort t.ret)
    check (ty.deps.minus t.deps.toNat == 0) "Unaccounted dependencies"

/-! ### Proofs -/

/-- What an element of the heap of a proof is. -/
private inductive Element (h n : Nat) where
  | expr (e : ProofNode h n) (type : ExprType)
  | proof (type : ProofNode h n)
  | conv
  deriving Inhabited

/-- What does not change while a proof is being checked. -/
private structure ProofContext (n h : Nat) where
  /-- How to show expressions in errors, if there is a source file with notations. -/
  pretty? : Option Pretty
  hypNames : List (Option Atom)
  heap : Heap (ProofNode h) n
  /-- The heap as lisp values, which is only needed for errors. -/
  lisp : Thunk (Vector Val heap.size)

namespace ProofContext

variable (cx : ProofContext n h)

private abbrev Node := ProofNode h cx.heap.size

private def toLisp (e : cx.Node) : Val := e.toLisp cx.hypNames cx.lisp.get

/-- Follow references as long as they refer to other references. -/
private partial def unref (e : cx.Node) : cx.Node :=
  match e with
  | .ref i => match cx.heap.get i i.isLt with
    | .inr (.ref j) => unref (.ref (j.castLE (Nat.le_of_lt i.isLt)))
    | _ => e
  | _ => e

private def deref (e : cx.Node) : cx.Node := e.deref cx.heap

/-- Are two expressions the same? Shared expressions are compared by reference. -/
private partial def same (a b : cx.Node) : Bool :=
  match cx.unref a, cx.unref b with
  | .ref i, .ref j => i == j
  | .dummy x _, .dummy y _ => x == y
  | .term .., .term .. | .term .., .ref _ | .ref _, .term .. => match cx.deref a, cx.deref b with
    | .term x xs, .term y ys => x == y && xs.length == ys.length && (xs.iter.zip ys.iter).all fun (x, y) => same x y
    | _, _ => false
  | _, _ => false

/-- The variables in an expression that was checked. -/
private partial def depsOf : cx.Node → M Deps
  | .ref i => return (← get).heapDeps[i]?.getD 0
  | .dummy x _ => return (← get).dummies[x]?.getD 0
  | .term _ es => return .union (← es.mapM depsOf)
  | _ => return 0

private def disjointness (t : Atom) : String :=
  s!"at {t}: Disjoint variable violation when applying theorem"

/-- The values of the arguments and dummy variables of a declaration that is being applied. -/
private structure Unifier (heap : Heap ExprNode k) where
  name : Atom
  assigned : IO.Ref (Vector (Option cx.Node) heap.size)
  dummies : IO.Ref (HashMap Atom cx.Node)

private def unifier (name : Atom) (heap : Heap ExprNode k) (args : Vector (Option cx.Node) k) :
    M (Unifier cx heap) := do
  let init : Vector (Option cx.Node) heap.size :=
    args ++ (Vector.replicate heap.entries.size none : Vector (Option cx.Node) _)
  return { name, assigned := ← IO.mkRef init, dummies := ← IO.mkRef ∅ }

/-- Match an expression in a declaration against its instance in the proof. -/
private partial def Unifier.unify {cx : ProofContext n h} {heap : Heap ExprNode k} (u : Unifier cx heap)
    (hj : j ≤ heap.size) (e : ExprNode j) (p : cx.Node) : M Bool := do
  match e with
  | .ref i =>
    let i' : Fin heap.size := i.castLE hj
    if let some q := (← u.assigned.get)[i'] then return cx.same p q
    let ok ← match heap.get i i'.isLt with
      | .inl _ => pure false
      | .inr e => u.unify (Nat.le_of_lt i'.isLt) e p
    u.assigned.modify (·.set i' (some (cx.unref p)))
    return ok
  | .dummy x _ =>
    if let some q := (← u.dummies.get)[x]? then return cx.same p q
    let ds ← cx.depsOf (cx.unref p)
    for q in (← u.assigned.get).toArray.reduceOption do
      check (!ds.meets (← cx.depsOf q)) (disjointness u.name)
    u.dummies.modify (·.insert x (cx.unref p))
    return true
  | .app t es =>
    let .term t' ps := cx.deref p | return false
    if t != t' || es.length != ps.length then return false
    (es.zip ps).allM fun (e, p) => u.unify hj e p

private def wrongConv (t : Option Atom) (lhs rhs : cx.Node) : M α := do
  let sides ← cx.pretty?.mapM fun p => do
    return s!": expected\n{← p.formulaText (cx.toLisp lhs)}\n  =\n{← p.formulaText (cx.toLisp rhs)}"
  fail s!"{t.elim "" (s!"at {·}: ")}Conv proved the wrong thing{sides.getD ""}"

/-- The message when a subproof, or the conclusion if there is no number, is something else. -/
private def wrongProof (t : Atom) (i : Option Nat) : String :=
  s!"at {t}: Subproof {i.elim "None" (s!"Some({·})")} failed to prove what it should"

private def nodeVector (k : Nat) (es : List cx.Node) : Vector (Option cx.Node) k :=
  let es := es.toArray
  .ofFn fun i => es[i]?

/-- Check that a conversion proves that two expressions are equal. -/
private partial def checkConv (c lhs rhs : cx.Node) : M Unit := do
  match c with
  | .ref i => match cx.heap.get i i.isLt with
    | .inr c => checkConv (c.lift (Nat.le_of_lt i.isLt)) lhs rhs
    | .inl _ => fail "Expected conv, got expr or proof"
  | .refl e => unless cx.same e lhs && cx.same e rhs do cx.wrongConv none lhs rhs
  | .symm c => checkConv c rhs lhs
  | .cong t cs =>
    let (.term t1 ls, .term t2 rs) := (cx.deref lhs, cx.deref rhs) | cx.wrongConv t lhs rhs
    unless t == t1 && t == t2 do cx.wrongConv t lhs rhs
    check (cs.length == ls.length && cs.length == rs.length) badStructure
    for (c, l, r) in cs.iter.zip (ls.iter.zip rs.iter) do checkConv c (cx.unref l) (cx.unref r)
  | .unfold t es e c =>
    let .term t' ls := cx.deref lhs | cx.wrongConv t lhs rhs
    unless t == t' do cx.wrongConv t lhs rhs
    let some { kind := .def (some v), .. } := (← read).term? t | fail s!"at {t}: Cannot unfold a non-definition"
    check (es.length == ls.length) badStructure
    unless (es.iter.zip ls.iter).all fun (x, y) => cx.same x y do cx.wrongConv t lhs rhs
    let u ← cx.unifier t v.heap (cx.nodeVector _ (es.map cx.unref))
    check (← u.unify (Nat.le_refl _) v.head e) (wrongProof t none)
    checkConv c (cx.unref e) rhs
  | _ => fail "Expected conv, got expr or proof"

private def checkArgType (parent : Atom) (i : Nat) (ty : VarType) (et : ExprType)
    (inThm : Option Atom := none) : M Unit := do
  let msg := s!"at {parent}: arg {i + 1}: {inThm.elim "" (s!"(in subproof for {·}) ")}"
  check (et.sort == ty.sort) (msg ++ sortError ty.sort et.sort)
  if let .bound _ := ty then check et.isBound (msg ++ "Expected bound variable, got expression")

/-- Can an argument be used after the given earlier arguments? -/
private def isDisjoint (earlier : Array (Deps × VarType)) (ds : Deps) : VarType → Bool
  | .bound _ => earlier.all fun (d, _) => !ds.meets d
  | .reg _ deps =>
    let bvs := earlier.filter fun (_, ty) => ty matches .bound _
    bvs.zipIdx.all fun ((bv, _), i) => deps.testBit i || !ds.meets bv

mutual

/-- Check an expression or proof, given what the earlier elements of the heap are. -/
private partial def checkNode (els : Vector (Element h cx.heap.size) k) (hk : k ≤ cx.heap.size)
    (p : ProofNode h k) : M (Element h cx.heap.size) := do
  match p with
  | .ref i => return els[i]
  | .dummy x s => return .expr (p.lift hk) (← checkDummy x s)
  | .term t es =>
    let td ← getTerm t
    check (es.length == td.arity) badStructure
    let mut deps := 0
    for (e, ty, i) in es.iter.zip (td.args.types.iter.zip (0...*).iter) do
      let (_, et) ← checkArg els hk t e
      checkArgType t i ty et (← get).inThm
      deps := deps ||| et.deps
    return .expr (p.lift hk) { sort := td.ret, isBound := false, deps }
  | .hyp i e =>
    check (!(← get).hyps.contains i) s!"Hypothesis {i} declared multiple times"
    modify fun st => { st with hyps := st.hyps.insert i }
    return .proof (cx.unref (e.lift hk))
  | .thm t type es =>
    let some td := (← read).thm? t | fail s!"theorem {t} is not in the environment"
    let (args, subproofs) := es.splitAt td.arity
    check (subproofs.length == td.hyps.length) badStructure
    modify ({ · with inThm := some t })
    let mut args' := #[]
    let mut deps := #[]
    for (e, ty, i) in args.iter.zip (td.args.types.iter.zip (0...*).iter) do
      let (e, et) ← checkArg els hk t e
      checkArgType t i ty et
      check (isDisjoint deps et.deps ty) (disjointness t)
      args' := args'.push e
      deps := deps.push (et.deps, ty)
    let (type, _) ← checkArg els hk t type
    let u ← cx.unifier t td.heap (cx.nodeVector _ args'.toList)
    let mismatch (i : Option Nat) (got : cx.Node) : M Unit := do
      let some p := cx.pretty? | fail (wrongProof t i)
      let largs := args.map fun e => cx.toLisp (e.lift hk)
      let (hyps, ret) := td.instantiate (argVector _ largs)
      let msg ← p.substError i (.list (.atom t :: largs)) (cx.toLisp got) hyps ret
      fail s!"at {t}: {msg}"
    unless ← u.unify (Nat.le_refl _) td.ret type do mismatch none type
    for (p, (_, target), i) in subproofs.iter.zip (td.hyps.iter.zip (0...*).iter) do
      let proved ← checkProof els hk (some t) p
      unless ← u.unify (Nat.le_refl _) target proved do mismatch (some i) proved
    modify ({ · with inThm := none })
    return .proof (cx.unref type)
  | .conv target c p =>
    let proved ← checkProof els hk none p
    let target := cx.unref (target.lift hk)
    cx.checkConv (c.lift hk) target (cx.unref proved)
    return .proof target
  | .refl _ | .symm _ | .cong .. | .unfold .. => return .conv

private partial def checkArg (els : Vector (Element h cx.heap.size) k) (hk : k ≤ cx.heap.size) (parent : Atom)
    (e : ProofNode h k) : M (cx.Node × ExprType) := do
  let .expr e ty ← checkNode els hk e | fail s!"at {parent}: Expected expression, got proof or conv"
  return (e, ty)

private partial def checkProof (els : Vector (Element h cx.heap.size) k) (hk : k ≤ cx.heap.size)
    (parent : Option Atom) (p : ProofNode h k) : M cx.Node := do
  let .proof type ← checkNode els hk p
    | fail s!"{parent.elim "" (s!"at {·}: ")}Expected proof, got expr or conv"
  return type

end

/-- Check all elements of the heap. -/
private def checkHeap (args : Vector ExprType n) : M (Vector (Element h cx.heap.size) cx.heap.size) := do
  let init := Vector.ofFn fun i : Fin n => Element.expr (.ref (i.castLE (Nat.le_add_right ..))) args[i]
  modify ({ · with heapDeps := args.toArray.map (·.deps) })
  cx.heap.evalM init fun k hk els p => do
    let el ← cx.checkNode els (Nat.le_of_lt hk) p
    let push (ds : Deps) : M Unit := modify fun st => { st with heapDeps := st.heapDeps.push ds }
    match el with
    -- Shared expressions are compared by reference
    | .expr _ ty => push ty.deps; return .expr (.ref ⟨k, hk⟩) ty
    | _ => push 0; return el

end ProofContext

private def checkProof (p : Option Pretty) (t : Thm) (args : Vector ExprType t.arity)
    (pr : Proof t.arity t.hyps.length) : M Unit := do
  let cx : ProofContext t.arity t.hyps.length := {
    pretty? := p, hypNames := t.hypNames, heap := pr.heap
    lisp := pr.heapToLisp t.hypNames t.args.names }
  let els ← cx.checkHeap args
  let le := Nat.le_refl cx.heap.size
  let u ← cx.unifier t.name t.heap (.ofFn fun i => some (.ref (i.castLE (Nat.le_add_right ..))))
  for (h, (_, target), i) in pr.hypNodes.iter.zip (t.hyps.iter.zip (0...*).iter) do
    -- Hypotheses that are not in the heap have not been checked yet
    unless h matches .ref _ do discard <| cx.checkNode els le h
    let misplaced := s!"`hyps[{i}]` does not point to `Hyp({i}, e)`"
    let .hyp j e := cx.deref h | fail misplaced
    check (i == j) misplaced
    check (← u.unify (Nat.le_refl _) target e)
      s!"Hypothesis {i} claims to have different types in the signature and body"
  let type ← cx.checkProof els le none pr.head
  check (← u.unify (Nat.le_refl _) t.ret type) "Theorem proved one thing but the signature claims something else"

private def checkThm (p : Option Pretty) (t : Thm) : M Unit := do
  check (t.vis.isEmpty || !t.isAxiom && t.vis == {.pub}) "invalid visibility"
  let args ← checkArgs t.args
  let types ← t.heap.evalM args fun _ _ => checkExpr false
  for e in t.hyps.map (·.2) ++ [t.ret] do
    let ty ← checkExpr false types e
    check (← sortIs ty.sort .provable) "Theorem hypothesis or conclusion not in a `provable` sort"
  match t.kind with
  | .axiom => return
  | .theorem none => throw .usesSorry
  | .theorem (some pr) => checkProof p t args pr

end Verify

/-- Check a declaration that was not added to the environment yet. -/
def Decl.verify (d : Decl) (env : Env) (p : Option Pretty) : BaseIO (Except VerifyError Unit) :=
  let m := match d with
    | .term t => Verify.checkTerm t
    | .thm t => Verify.checkThm p t
  (((m.run env).run' {}) : EIO VerifyError Unit).toBaseIO

end MM0
