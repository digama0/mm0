import Std.Data.HashSet
import MM0.Env.Development

/-! The environment: the sorts, terms, theorems, notations and lisp globals of a file. -/

namespace MM0

open Std (HashMap HashSet)

/-- The entries of a map in the order of their keys. -/
def sortedEntries (m : HashMap Atom α) : List (Atom × α) := m.toList.mergeSort (·.1 ≤ ·.1)

/-! ### Notations -/

abbrev Token := String

inductive Literal where
  | var (i : Nat) (p : Prec)
  | const (tk : Token)

structure NotaInfo where
  span : FileSpan
  term : Atom
  args : Nat
  /-- Is this right associative? This is missing for notations that are not associative. -/
  right : Option Bool
  lits : List Literal

namespace NotaInfo

/-- Is this the same as a `prefix` command, given the precedence of its first token? -/
def isPrefix (n : NotaInfo) (p : Prec) : Bool :=
  let last := n.lits.length - 1
  n.lits.isEmpty || n.right == some true && (n.lits.iter.zip (0...*).iter).all fun
    | (.var j q, i) => j == i && q == if i == last then p else .max
    | (.const _, _) => false

/-- If this is the same as an `infixl` or `infixr` command with a precedence, then is it `infixr`? -/
def infix? (n : NotaInfo) (p : Prec) : Option Bool := do
  let right ← n.right
  let [.var 0 (.num l), .const _, .var 1 (.num r)] := n.lits | none
  let (inner, outer) := if right then (r, l) else (l, r)
  guard (.num inner == p && outer == inner + 1)
  return right

end NotaInfo

inductive Coe where
  | one (span : FileSpan) (term : Atom)
  /-- A coercion that goes through another sort. -/
  | trans (c : Coe) (sort : Atom) (d : Coe)

namespace Coe

/-- Apply the terms of a coercion. -/
def apply (pos : Option FileSpan) : Coe → Val → Val
  | one _ t, e => .annot? pos (.list [.atom t, e])
  | trans c _ d, e => d.apply pos (c.apply pos e)

/-- The steps of a coercion, as triples of a position, a source and a target. -/
def path : Coe → Atom → Atom → List (FileSpan × Atom × Atom)
  | one sp _, l, r => [(sp, l, r)]
  | trans c m d, l, r => c.path l m ++ d.path m r

/-- Describe a coercion, and the positions where it is declared. -/
def describe (c : Coe) (l r : Atom) : String × List (FileSpan × String) :=
  let steps := c.path l r
  (steps.foldl (fun s (_, _, r) => s!"{s} -> {r}") l, steps.map fun (sp, l, r) => (sp, s!"{l} -> {r}"))

end Coe

/-- How a term is displayed: is it a coercion, and the tokens for it, which can be infixes. -/
structure DeclNota where
  coe : Bool := false
  tokens : List (Token × Bool) := []

structure ParserEnv where
  left : HashSet Char := ∅
  right : HashSet Char := ∅
  consts : HashMap Token (FileSpan × Prec) := ∅
  prefixes : HashMap Token NotaInfo := ∅
  infixes : HashMap Token NotaInfo := ∅
  coes : HashMap Atom (HashMap Atom Coe) := ∅
  /-- The provable sort that each sort coerces to. -/
  coeProv : HashMap Atom Atom := ∅
  declNota : HashMap Atom DeclNota := ∅
  deriving Inhabited

/-! ### The environment -/

structure LispData where
  source : Option (FileSpan × Span) := none
  doc : Option String := none
  val : Val
  merge : MergeStrategy := .replace

/-- The expressions in an output command. -/
structure OutputString where
  span : FileSpan
  heap : Heap ExprNode 0
  exprs : List (ExprNode heap.size)

/-- The things in a file, in the order that they appear. -/
inductive StmtTrace where
  | sort (x : Atom)
  | decl (x : Atom)
  | global (x : Atom)
  | output (o : OutputString)

structure Env where
  sorts : HashMap Atom Sort' := ∅
  decls : HashMap Atom Decl := ∅
  /-- The declarations in the core language. The ones with an error in the statement are missing. -/
  core : Development := ∅
  stmts : Array StmtTrace := #[]
  lisp : HashMap Atom LispData := ∅
  parser : ParserEnv := {}
  /-- The number of terms. -/
  terms : Nat := 0
  deriving Inhabited

/-- A declaration conflicts with a previous one. -/
structure Redeclaration where
  message : String
  other : FileSpan

def Redeclaration.toDiagnostic (r : Redeclaration) (sp : Span) : Diagnostic :=
  .error sp r.message [(r.other, "previously declared here")]

namespace Env

def term? (env : Env) (x : Atom) : Option Term :=
  match env.decls[x]? with | some (.term t) => some t | _ => none

def thm? (env : Env) (x : Atom) : Option Thm :=
  match env.decls[x]? with | some (.thm t) => some t | _ => none

def sortDecl? (env : Env) (s : Atom) : Option SortDecl := env.sorts[s]?.map fun s' => { name := s, info := s'.mods.sortInfo }

/-- Does a sort have a modifier? -/
def sortIs (env : Env) (s : Atom) (m : Modifier) : Bool := env.sorts[s]?.any (·.mods.has m)

def provableSorts (env : Env) : List Atom :=
  Std.Iter.toList <| env.stmts.iter.filterMap fun
    | .sort s => if env.sortIs s .provable then some s else none
    | _ => none

/-- The provable sort that a sort coerces to, which may be the sort itself. -/
def coeProvable (env : Env) (s : Atom) : Option Atom :=
  if env.sortIs s .provable then some s else env.parser.coeProv[s]?

def coe? (env : Env) (s t : Atom) : Option Coe := env.parser.coes[s]?.bind (·[t]?)

/-! ### Adding declarations -/

/-- Is there a different sort with the same name? Conflicts are checked before a declaration is
inserted, so that the environment does not have to be copied. -/
def sortConflict? (env : Env) (s : Sort') : Option Redeclaration := do
  let old ← env.sorts[s.name]?
  guard (old.mods != s.mods)
  return ⟨s!"sort '{s.name}' redeclared", old.span⟩

/-- Add a sort, unless it already exists. -/
def insertSort (env : Env) (s : Sort') : Env :=
  if env.sorts.contains s.name then env else { env with
    sorts := env.sorts.insert s.name s
    stmts := env.stmts.push (.sort s.name) }

/-- Add a sort, also to the declarations in the core language. -/
def declareSort (env : Env) (s : Sort') : Env :=
  let env := env.insertSort s
  { env with core := env.core.check (.sort { name := s.name, info := s.mods.sortInfo }) trivial }

/-- Is there a different declaration with the same name? -/
def declConflict? (env : Env) (d : Decl) : Option Redeclaration := do
  let old ← env.decls[d.name]?
  guard (old.kind != d.kind || old.span != d.span)
  return ⟨s!"{d.kind} '{d.name}' redeclared", old.span⟩

/-- Add a term or theorem, unless it already exists. -/
def insertDecl (env : Env) (d : Decl) : Env :=
  if env.decls.contains d.name then env else
    let (d, terms) := match d with
      | .term t => (Decl.term { t with index := env.terms }, env.terms + 1)
      | .thm _ => (d, env.terms)
    { env with
      decls := env.decls.insert d.name d
      stmts := env.stmts.push (.decl d.name)
      terms }

/-- Check the number of arguments of a term, if it exists. -/
def checkArity (env : Env) (sp : Span) (t : Atom) (n : Nat) : Except Diagnostic Unit := do
  if let some t := env.term? t then
    if t.arity != n then
      throw (.error sp "incorrect number of arguments" [(t.span, "declared here")])

end Env

/-! ### Adding notations -/

namespace ParserEnv

def addDelimiters (pe : ParserEnv) (left right : List Char) : ParserEnv :=
  { pe with left := pe.left.insertMany left, right := pe.right.insertMany right }

/-- Adding notations fails with the position of the old definition. -/
def addConst (pe : ParserEnv) (tk : Token) (sp : FileSpan) (p : Prec) : Except FileSpan ParserEnv :=
  match pe.consts[tk]? with
  | none => return { pe with consts := pe.consts.insert tk (sp, p) }
  | some (old, q) => if p = q then return pe else throw old

/-- Add a prefix or infix notation. -/
def addNota (pe : ParserEnv) (isInfix : Bool) (tk : Token) (n : NotaInfo) : Except FileSpan ParserEnv := do
  let table := if isInfix then pe.infixes else pe.prefixes
  if let some old := table[tk]? then
    unless old.span == n.span do throw old.span
  let addToken (d : DeclNota) : DeclNota :=
    if d.tokens.contains (tk, isInfix) then d else { d with tokens := d.tokens ++ [(tk, isInfix)] }
  let pe := { pe with declNota := pe.declNota.alter n.term fun d => some (addToken (d.getD {})) }
  return if isInfix then { pe with infixes := pe.infixes.insertIfNew tk n }
    else { pe with prefixes := pe.prefixes.insertIfNew tk n }

end ParserEnv

namespace Env

/-- Recalculate which provable sort each sort coerces to. -/
def updateProvable (env : Env) (sp : Span) : Except Diagnostic Env := do
  let mut provs : HashMap Atom (Atom × Coe) := ∅
  for (s, m) in sortedEntries env.parser.coes do
    for (t, c) in sortedEntries m do
      if env.sortIs t .provable then
        if let some (t', c') := provs[s]? then
          let (msg, related) := c.describe s t
          let (msg', related') := c'.describe s t'
          throw <| .error sp
            s!"coercion diamond to provable detected:\n{msg} provable\n{msg'} provable" (related ++ related')
        provs := provs.insert s (t, c)
  return { env with parser.coeProv := provs.map fun _ (t, _) => t }

/-- Add a coercion and everything that follows from transitivity. -/
def addCoe (env : Env) (sp : Span) (source target : Atom) (pos : FileSpan) (t : Atom) :
    Except Diagnostic Env := do
  let coes := env.parser.coes
  let known := match env.coe? source target with
    | some (.one pos' t') => pos == pos' && t == t'
    | _ => false
  let coes ← if known then pure coes else
    let c := Coe.one pos t
    let before := (sortedEntries coes).filterMap fun (s, m) => m[source]?.map fun d => (s, target, d.trans source c)
    let after := (coes[target]?.elim [] sortedEntries).map fun (s, d) => (source, s, c.trans target d)
    (before ++ [(source, target, c)] ++ after).foldlM insert coes
  let env ← { env with parser.coes := coes }.updateProvable sp
  return { env with parser.declNota := env.parser.declNota.alter t fun d => some { d.getD {} with coe := true } }
where
  insert (coes : HashMap Atom (HashMap Atom Coe)) : Atom × Atom × Coe → Except Diagnostic _
    | (l, r, c) => do
      let (msg, related) := c.describe l r
      if l == r then throw (.error sp s!"coercion cycle detected: {msg}" related)
      if let some c' := coes[l]?.bind (·[r]?) then
        let (msg', related') := c'.describe l r
        throw (.error sp s!"coercion diamond detected: {msg'};   {msg}" (related' ++ related))
      return coes.alter l fun m => some ((m.getD ∅).insert r c)

/-! ### Merging environments -/

/-- Add the notations from another environment, and return the conflicts. -/
def mergeParser (env : Env) (sp : Span) (other : ParserEnv) : Env × Array Diagnostic := Id.run do
  let mut env := env
  let mut errs := #[]
  let conflict (msg : String) (new old : FileSpan) : Diagnostic :=
    .error sp msg [(old, "declared here"), (new, "declared here")]
  for (tk, pos, p) in sortedEntries other.consts do
    match env.parser.addConst tk pos p with
    | .ok pe => env := { env with parser := pe }
    | .error old => errs := errs.push (conflict s!"constant '{tk}' declared with two precedences" pos old)
  for (isInfix, table) in [(false, other.prefixes), (true, other.infixes)] do
    for (tk, n) in sortedEntries table do
      match env.parser.addNota isInfix tk n with
      | .ok pe => env := { env with parser := pe }
      | .error old => errs := errs.push (conflict s!"constant '{tk}' declared twice" n.span old)
  for (s, m) in sortedEntries other.coes do
    for (t, c) in sortedEntries m do
      if let .one pos x := c then
        match env.addCoe sp s t pos x with
        | .ok env' => env := env'
        | .error e => errs := errs.push e
  env := { env with
    parser.left := env.parser.left.insertMany other.left
    parser.right := env.parser.right.insertMany other.right }
  match env.updateProvable sp with
  | .ok env' => return (env', errs)
  | .error e => return (env, errs.push e)

end Env

/-! ### Converting declarations to lisp -/

/-- The dummy variables of a definition or proof, as pairs of a variable and its sort. -/
def dummiesToLisp (ds : List (Atom × Atom)) : Val := .list (ds.map fun (x, s) => .list [.atom x, .atom s])

def bindersToLisp (args : Telescope n b) : Val := .list (go [] args.toList)
where
  go (bvs : List Val) : List VarDecl → List Val
    | [] => []
    | ⟨x, ty⟩ :: rest =>
      let x := .atom (x.getD "_")
      match ty with
      | .bound s => .list [x, .atom s] :: go (bvs ++ [x]) rest
      | .reg s ds => .list [x, .atom s, .list (ds.select bvs)] :: go bvs rest

private def Decl.visToLisp (d : Decl) : Val := d.keyword.modifier?.elim (.list []) (.atom <| toString ·)

/-- The dummy variables and proof of a theorem. -/
def Thm.proofToLisp (t : Thm) : Val :=
  match t.kind with
  | .theorem _ (some p) =>
    .list [dummiesToLisp p.dummies, p.head.toLisp t.hypNames (p.heapToLisp t.hypNames t.args.names)]
  | _ => .atom ":sorry"

/-- The result of `get-decl`. -/
def Env.declToLisp (env : Env) (x : Atom) : Val :=
  match env.decls[x]? with
  | none => .undef
  | some d@(.term t) =>
    let bvs := t.args.boundNames.map fun x => Val.atom (x.getD "_")
    let ret := .list [.atom t.ret, .list (Deps.select t.deps.toNat bvs)]
    .list <| [.atom (if t.isDef then "def" else "term"), .atom x, bindersToLisp t.args, ret] ++
      match t.kind with
      | .def _ (some v) => [d.visToLisp, dummiesToLisp v.dummies, v.toLisp t.args.names]
      | _ => []
  | some d@(.thm t) =>
    let (hyps, ret) := t.instantiate t.args.names
    let hyps := List.zipWith (fun x h => .list [.atom (x.getD "_"), h]) t.hypNames hyps
    .list <| [.atom (if t.isAxiom then "axiom" else "theorem"), .atom x, bindersToLisp t.args, .list hyps, ret] ++
      if t.isAxiom then [] else [d.visToLisp, .proc (.proofThunk x)]

end MM0
