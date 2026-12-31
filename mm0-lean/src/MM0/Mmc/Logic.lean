import MM0.Elab.AddDecl

/-! A small logic programming language, where the clauses are the theorems of a file.

`prove goal` finds a proof of a goal that can contain metavariables, and `apply` starts with a given
theorem. Which theorems are tried for a goal is decided by a function `Rules`, that can also wait until
more of the goal is known. -/

namespace MM0.Mmc

/-- An expression with metavariables. -/
inductive Tm where
  | mvar (i : Nat)
  | app (f : Atom) (es : List Tm)
  deriving BEq, Inhabited

namespace Tm

/-- A constant. -/
instance : _root_.Coe Atom Tm := ⟨(.app · [])⟩

def isClosed : Tm → Bool
  | mvar _ => false
  | app _ es => es.all isClosed

partial def toString : Tm → String
  | mvar i => s!"?{i}"
  | app f [] => f
  | app f es => s!"({" ".intercalate (f :: es.map toString)})"

instance : ToString Tm := ⟨toString⟩

/-- Instantiate a well scoped expression. -/
def ofNode (heap : Vector Tm n) : ExprNode n → Tm
  | .ref i => heap[i]
  | .dummy x _ => .app x []
  | .app t es => .app t (es.map (ofNode heap))

end Tm

/-- A proof, where conversions only unfold definitions without arguments. -/
inductive Pf where
  | thm (t : Thm) (args : List Tm) (concl : Tm) (subs : List Pf)
  /-- A proof of `concl` from a proof of its unfolding. -/
  | unfold (concl : Tm) (p : Pf)
  /-- A proof of `concl` from a proof of something that unfolds to it. -/
  | fold (concl : Tm) (p : Pf)

def Pf.concl : Pf → Tm
  | thm _ _ c _ | unfold c _ | fold c _ => c

/-! ### Search -/

/-- What to do with a goal. -/
inductive Step where
  /-- Prove other goals first, because they determine metavariables in this one. -/
  | wait
  /-- Use the first of these theorems that works. The goal can be made more specific. -/
  | attempt (goal : Tm) (lemmas : List Atom)

abbrev Rules := Tm → Step

/-- The values of metavariables. A failed search returns the goal that could not be proved. -/
abbrev Search := ReaderT (Env × Rules) (StateT (Array (Option Tm)) (Except Tm))

namespace Search

/-- Substitute the metavariables that have a value. -/
partial def resolve (e : Tm) : Search Tm := do
  match e with
  | .mvar i => match (← get)[i]?.join with
    | some e => resolve e
    | none => return e
  | .app _ [] => return e
  | .app f es => return .app f (← es.mapM resolve)

/-- Follow metavariables, but do not substitute into arguments. -/
private partial def head (e : Tm) : Search Tm := do
  let .mvar i := e | return e
  (← get)[i]?.join.elim (pure e) head

partial def unify (a b : Tm) : Search Unit := do
  match ← head a, ← head b with
  | .mvar i, .mvar j => if i != j then modify (·.set! i (some (.mvar j)))
  | .mvar i, e | e, .mvar i => modify (·.set! i (some e))
  | a@(.app f es), .app g es' =>
    if f != g || es.length != es'.length then throw a
    for (e, e') in es.iter.zip es'.iter do unify e e'

mutual

partial def prove (goal : Tm) : Search Pf := do
  let goal ← resolve goal
  let .attempt goal' xs := (← read).2 goal | throw goal
  unify goal goal'
  xs.foldr (fun x next => tryCatch (apply goal' x) fun _ => next) (throw goal)

/-- Prove a goal with a theorem, given proofs of the first hypotheses. -/
partial def apply (goal : Tm) (x : Atom) (known : List Pf := []) : Search Pf := do
  let some t := (← read).1.thm? x | throw goal
  let start := (← get).size
  modify (· ++ Array.replicate t.arity none)
  let args := Vector.ofFn fun (i : Fin t.arity) => Tm.mvar (start + i)
  let heap := t.heap.eval args fun _ => Tm.ofNode
  unify (.ofNode heap t.ret) goal
  let hyps := t.hyps.map (Tm.ofNode heap ·.2)
  for (h, p) in hyps.iter.zip known.iter do unify h p.concl
  return .thm t args.toList goal (known ++ (← proveAll (hyps.drop known.length)))

/-- Prove a list of goals, starting with the first one that is ready. -/
private partial def proveAll (goals : List Tm) : Search (List Pf) := do
  let first :: _ := goals | return []
  let goals ← goals.mapM resolve
  let rules := (← read).2
  let some i := goals.findIdx? fun g => !(rules g matches .wait) | throw first
  let p ← prove goals[i]!
  return (← proveAll (goals.eraseIdx i)).insertIdx i p

end

partial def resolveProof : Pf → Search Pf
  | .thm t args c ps => return .thm t (← args.mapM resolve) (← resolve c) (← ps.mapM resolveProof)
  | .unfold c p => return .unfold (← resolve c) (← resolveProof p)
  | .fold c p => return .fold (← resolve c) (← resolveProof p)

end Search

/-- Run a search for a proof without metavariables. -/
def Search.run (m : Search Pf) (rules : Rules) : Elab Pf := do
  match (ReaderT.run (m >>= resolveProof) (← getEnv, rules)).run' #[] with
  | .ok p => return p
  | .error goal => throwE (.error default s!"cannot prove {goal}")

/-! ### Conversion to the representation in the environment -/

/-- The value of a definition without arguments. -/
def constant? (env : Env) (x : Atom) : Option Tm := do
  let { arity := 0, kind := .def _ (some e), .. } ← env.term? x | none
  return .ofNode (e.heap.eval #v[] fun _ => Tm.ofNode) e.head

namespace Emit

variable (b : Builder 0)

partial def expr : Tm → Elab Nat
  | .app f es => do b.add (.term f (← es.mapM expr))
  | .mvar _ => throwE (.error default "unassigned metavariable")

/-- A conversion between an expression and the result of unfolding some definitions in it. -/
partial def unfolding (e e' : Tm) : Elab Nat := do
  if e == e' then return ← expr b e
  match e, e' with
  | .app f es, .app g es' =>
    if f == g then return ← b.addTermOrCong f (← (es.zip es').mapM fun (e, e') => unfolding e e')
    let some v := constant? b.env f | throwE (.error default s!"cannot convert {e} to {e'}")
    b.addUnfold f [] (← b.asConv (← unfolding v e'))
  | _, _ => throwE (.error default "unassigned metavariable")

partial def proof : Pf → Elab Nat
  | .thm t args _ ps => do b.addThm t ((← args.mapM (expr b)) ++ (← ps.mapM proof))
  | .unfold c p => do
    let target ← expr b c
    let conv ← b.asConv (← unfolding b c p.concl)
    b.add (.conv target conv (← proof p))
  | .fold c p => do
    let target ← expr b c
    let conv ← b.asConv (← unfolding b p.concl c)
    b.add (.conv target (← b.add (.symm conv)) (← proof p))

end Emit

end MM0.Mmc
