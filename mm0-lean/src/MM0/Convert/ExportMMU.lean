import MM0.Env.Basic

/-! Writing an environment as a proof file in text format. -/

namespace MM0

open Std (HashMap)

namespace ExportMMU

private def paren (es : List String) : String := s!"({" ".intercalate es})"

/-- The sorts of the dummy variables that were written. Writing fails if a value is missing. -/
private abbrev Write := StateT (HashMap Atom Atom) (Except String)

private def dummy (x s : Atom) : Write Atom := do modify (·.insert x s); return x

private def dummies (ds : HashMap Atom Atom) : String := paren ((sortedEntries ds).map fun (x, s) => paren [x, s])

private def deps (bvs : List (Option Atom)) (ds : Deps) : Except String String := do
  let xs ← (ds.select bvs).mapM fun
    | some x => pure x
    | none => throw "you can only depend on variables with names"
  return paren xs

private def binders (args : Telescope n b) : Except String String := do
  let bs ← args.toList.mapM fun ⟨x, ty⟩ => do
    let x := x.getD "_"
    match ty with
    | .bound s => return paren [x, s]
    | .reg s ds => return paren [x, s, ← deps args.boundNames ds]
  return paren bs

private def argNames (args : Telescope n b) : Vector String n :=
  let xs := args.toList.toArray
  .ofFn fun i => (xs[i]?.bind (·.name)).getD ""

/-! ### Expressions -/

private def expr (heap : Vector String n) : ExprNode n → Write String
  | .ref i => return heap[i]
  | .dummy x s => dummy x s
  | .app t es => return paren (t :: (← es.mapM (expr heap)))

private def heap (h : Heap ExprNode n) (args : Telescope n b) : Write (Vector String h.size) :=
  h.evalM (argNames args) fun _ _ => expr

private def term (t : Term) : Except String String := do
  let vis := if t.isLocal then "local " else ""
  let kind := if t.isDef then "def" else "term"
  let head := s!"({vis}{kind} {t.name} {← binders t.args} ({t.ret} {← deps t.args.boundNames t.deps.toNat})"
  let .def _ (some v) := t.kind | return head
  let (e, ds) ← (do expr (← heap v.heap t.args) v.head : Write String).run ∅
  return s!"{head}\n{dummies ds}\n{e}"

/-! ### Proofs -/

/-- Some text, with the lines that follow it and their indentation. -/
private structure Block where
  first : String := ""
  rest : Array (Nat × String) := #[]
  deriving Inhabited

namespace Block

private instance : _root_.Coe String Block := ⟨fun first => { first }⟩

private instance : Append Block where
  append a b := if a.rest.isEmpty then { b with first := a.first ++ b.first } else { a with
    rest := a.rest.modify (a.rest.size - 1) (fun (n, l) => (n, l ++ b.first)) ++ b.rest }

private def join (sep : String) (bs : List Block) : Block :=
  match bs with
  | [] => ""
  | b :: bs => bs.foldl (fun a b => a ++ (sep : Block) ++ b) b

/-- Put text on a new line, and indent it. -/
private def indented (b : Block) : Block where
  rest := #[(1, b.first)] ++ b.rest.map fun (n, l) => (n + 1, l)

private def lines (bs : List Block) : Block := join "" (bs.map indented)

private def paren (b : Block) : Block := ("(" : Block) ++ b ++ (")" : Block)

private def render (b : Block) : String :=
  b.rest.foldl (fun s (n, l) => s ++ "\n" ++ "".pushn ' ' (2 * n) ++ l) b.first

end Block

/-- The values of the dummy variables in an unfolded definition, in the order of their names. -/
private partial def dummyValues (v : Expr k) (heap : Heap (ProofNode h) n) (p : ProofNode h heap.size) :
    List (ProofNode h heap.size) :=
  let (_, vals, _) := (go (Nat.le_refl _) v.head p).run (∅, #[])
  (sortedEntries vals).map (·.2)
where
  /-- The state also has the elements of the definition that were already visited. -/
  go {j} (hj : j ≤ v.heap.size) (e : ExprNode j) (p : ProofNode h heap.size) :
      StateM (HashMap Atom (ProofNode h heap.size) × Array Nat) Unit := do
    match e with
    | .dummy x _ => modify fun (vals, seen) => (vals.insert x p, seen)
    | .app _ es => if let .term _ ps := p.deref heap then (es.zip ps).forM fun (e, p) => go hj e p
    | .ref i =>
      if (← get).2.contains i.val then return
      modify fun (vals, seen) => (vals, seen.push i)
      let hi := Nat.lt_of_lt_of_le i.isLt hj
      if let .inr e := v.heap.get i hi then go (Nat.le_of_lt hi) e p

/-- The context of a proof. -/
private structure ProofContext (n h : Nat) where
  env : Env
  argNames : Vector String n
  hypNames : Array (Option Atom)
  heap : Heap (ProofNode h) n

private partial def ProofContext.proof (cx : ProofContext n h) (hk : k ≤ cx.heap.size) (vals : Vector Block k)
    (p : ProofNode h k) : Write Block := do
  let go := cx.proof hk vals
  match p with
  | .ref i => return vals[i]
  | .dummy x s => return (← dummy x s : String)
  | .hyp i _ =>
    let some x := (cx.hypNames[i.val]?).join | throw "a nameless hyp can't be referred to"
    return x
  | .term t es => return .paren (.join " " ((t : Block) :: (← es.mapM go)))
  | .thm t _ es =>
    let (args, ps) := (← es.mapM go).splitAt ((cx.env.thm? t).elim 0 (·.arity))
    return .paren ((s!"{t} " : Block) ++ .paren (.join " " args) ++ .lines ps)
  | .conv target c p => return .paren ((":conv " : Block) ++ (← go target) ++ .lines [← go c, ← go p])
  | .refl e => go e
  | .symm c => return .paren ((":sym " : Block) ++ (← go c))
  | .cong t cs => return .paren ((t : Block) ++ .lines (← cs.mapM go))
  | .unfold t es e c =>
    let es ← es.mapM go
    let some { kind := .def _ (some v), .. } := cx.env.term? t | throw s!"def {t} missing value"
    let ds ← (dummyValues v cx.heap (e.lift hk)).mapM (value cx)
    return .paren <| (s!":unfold {t} " : Block) ++ .paren (.join " " es) ++ (" " : Block) ++
      .paren (.join " " ds) ++ .lines [← go c]
where
  value (cx : ProofContext n h) (p : ProofNode h cx.heap.size) : Write Block := do
    match p.deref cx.heap with
    | .dummy x s => return (← dummy x s : String)
    | .ref i => match cx.heap.get i i.isLt with
      | .inl i => return cx.argNames[i]
      | .inr _ => throw "the value of a dummy variable is not a variable"
    | _ => throw "the value of a dummy variable is not a variable"

/-- The first number for the names of the subproofs, so that they are different from other names. -/
private def firstLet (xs : List Atom) : Nat :=
  xs.foldl (init := 1) fun n x => match x.toList with
    | 'H' :: ds => ((String.ofList ds).toNat?).elim n fun k => max n (k + 1)
    | _ => n

/-- Write a proof. The subproofs that are used more than once are written first, with `:let`. -/
private def ProofContext.withLets (cx : ProofContext n h) (firstLet : Nat) (p : ProofNode h cx.heap.size) :
    Write String := do
  let element (k : Nat) (hk : k < cx.heap.size) (vals : Vector Block k) (p : ProofNode h k) :
      StateT (Array String) Write Block := do
    let b ← cx.proof (Nat.le_of_lt hk) vals p
    unless p matches .thm .. | .conv .. do return b
    let name := s!"H{firstLet + (← get).size}"
    modify (·.push s!"(:let {name} {b.render}\n")
    return name
  let (vals, lets) ← (cx.heap.evalM (cx.argNames.map ({ first := · })) element).run #[]
  let b ← cx.proof (Nat.le_refl _) vals p
  return String.join lets.toList ++ b.render ++ "".pushn ')' lets.size

private def thm (env : Env) (t : Thm) : Except String String := do
  let kind := match t.kind with
    | .axiom => "axiom"
    | .theorem true _ => "theorem"
    | .theorem false _ => "local theorem"
  let ((hyps, ret), ds) ← StateT.run (s := ∅) do
    let vals ← heap t.heap t.args
    let hyps ← t.hyps.mapM fun (h, e) => do
      let e ← expr vals e
      return if t.isAxiom then e else paren [h.getD "_", e]
    return (hyps, ← expr vals t.ret)
  let hyps := if hyps.isEmpty then " ()" else s!"\n  ({"\n   ".intercalate hyps})"
  let head := s!"({kind} {t.name} {← binders t.args}{hyps}\n  {ret}"
  match t.kind with
  | .axiom => return head
  | .theorem _ none => throw s!"proof {t.name} missing"
  | .theorem _ (some p) =>
    let cx : ProofContext t.arity t.hyps.length := {
      env, argNames := argNames t.args, hypNames := t.hypNames.toArray, heap := p.heap }
    let names := t.args.toList.filterMap (·.name) ++ t.hypNames.filterMap id ++ ds.keys
    let (p, ds) ← (cx.withLets (firstLet names) p.head).run ds
    return s!"{head}\n{dummies ds}\n{p}"

private def statement (env : Env) : StmtTrace → Except String String
  | .sort x => do
    let some s := env.sorts[x]? | return ""
    return s!"{paren ("sort" :: x :: s.mods.toList.map toString)}\n\n"
  | .decl x => match env.decls[x]? with
    | some (.term t) => return s!"{← term t})\n\n"
    | some (.thm t) => return s!"{← thm env t})\n\n"
    | none => return ""
  | .global _ => return ""
  | .output _ => return "(output string)\n\n"

end ExportMMU

/-- Convert an environment to text, unless a definition or proof is missing. -/
def exportMMU (env : Env) : Except String String :=
  env.stmts.foldlM (init := "") fun out s => return out ++ (← ExportMMU.statement env s)

end MM0
