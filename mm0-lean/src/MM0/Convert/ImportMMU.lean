import MM0.Elab.AddDecl
import MM0.Syntax.Parser

/-! Reading proof files in the MMU format. -/

namespace MM0

open Std (HashMap)

namespace ImportMMU

/-- The state is the current position. -/
private abbrev Import := StateRefT Offset Elab

private inductive Var where
  | arg (i : Nat)
  | dummy (sort : Atom)

private abbrev Vars := HashMap Atom Var

/-! ### Tokens -/

private def failHere (msg : String) : Import α := do throwAt (.empty (← get)) msg

private def peek? : Import (Option Char) :=
  return ((← read).source.byte? (← get)).map Char.ofUInt8

private partial def whitespace : Import Unit := do
  match ← peek? with
  | some '-' =>
    if (← read).source.byte? ((← get) + 1) == some '-'.toUInt8 then
      skipLine
      whitespace
  | some c =>
    if Parser.isSpace c then
      modify (· + 1)
      whitespace
  | none => return
where
  skipLine : Import Unit := do
    if (← peek?).any (· != '\n') then
      modify (· + 1)
      skipLine

private partial def ident? : Import (Option Name) := do
  let start ← get
  while (← peek?).any fun c => Parser.identRest c || "!%&*/:<=>?^~+-.@".contains c do modify (· + 1)
  let span : Span := ⟨start, ← get⟩
  if span.length == 0 then return none
  whitespace
  return some { span, text := ((← read).source.slice span).copy }

private def name : Import Name := do
  let some x ← ident? | failHere "expecting identifier"
  return x

private def ident : Import Atom := return (← name).text

/-- Skip a character, if it is next. -/
private def char? (c : Char) : Import Bool := do
  if (← peek?) != some c then return false
  modify (· + 1)
  whitespace
  return true

private def char (c : Char) : Import Unit := do
  unless ← char? c do
    let i ← get
    let text := (← read).source.text
    let size := ((text.pos? ⟨i⟩).bind (·.get?)).elim 0 (·.utf8Size)
    throwAt ⟨i, i + size⟩ s!"expecting '{c}'"

/-- Update a value until a closing parenthesis. -/
private partial def foldUntilClose (acc : α) (m : α → Import α) : Import α := do
  if ← char? ')' then return acc
  foldUntilClose (← m acc) m

/-- Repeat until a closing parenthesis. -/
private def untilClose (m : Import α) : Import (List α) :=
  Array.toList <$> foldUntilClose #[] fun acc => return acc.push (← m)

/-- A list in parentheses. -/
private def parens (m : Import α) : Import (List α) := do char '('; untilClose m

/-! ### Declarations -/

/-- The modifiers must be in order. An unknown identifier after them is skipped. -/
private def modifiers : List Modifier → Option Name → Import (List Modifier)
  | [], _ => return []
  | m :: ms, next => do
    if !next.any (·.text == toString m) then modifiers ms next
    else if ms.isEmpty then return [m]
    else return m :: (← modifiers ms (← ident?))

private def sortName : Import Atom := do
  let s ← ident
  unless (← getEnv).sorts.contains s do failHere "expecting sort"
  return s

/-- Like `sortName`, when a missing identifier is also not a sort. -/
private def sortName' : Import Atom := do
  let some s := (← ident?).filter ((← getEnv).sorts.contains ·.text) | failHere "expecting sort"
  return s.text

/-- The numbers of the bound variables. -/
private abbrev BoundVars := HashMap Atom Nat

/-- The variables until a closing parenthesis. -/
private def deps (bvs : BoundVars) : Import Deps :=
  foldUntilClose 0 fun ds => do
    let some i := bvs[← ident]? | failHere "expecting bound variable"
    return ds ||| 1 <<< i

private structure Binders where
  {arity bound : Nat}
  ctx : Telescope arity bound
  vars : Vars := ∅
  bvs : BoundVars := ∅

private partial def binders : Import Binders := do char '('; go { ctx := .nil }
where
  go (bs : Binders) : Import Binders := do
    if ← char? ')' then return bs
    char '('
    let ⟨sp, x⟩ ← name
    let s ← sortName'
    let x := if x == "_" then none else some x
    let vars := x.elim bs.vars (bs.vars.insert · (.arg bs.arity))
    if ← char? ')' then
      if bs.bound ≥ maxBoundVars then throwAt sp tooManyBoundVars
      go { ctx := .bound bs.ctx x s, vars, bvs := x.elim bs.bvs (bs.bvs.insert · bs.bound) }
    else
      char '('
      let ds ← deps bs.bvs
      char ')'
      go { ctx := .reg bs.ctx x s (.ofNat _ ds), vars, bvs := bs.bvs }

private def dummies (vars : Vars) : Import Vars := do
  let ds ← parens do
    char '('
    let x ← name
    let s ← sortName
    char ')'
    return (x, s)
  ds.foldlM (init := vars) fun vars (x, s) => do
    if vars.contains x.text then throwAt x.span "duplicate variable"
    return vars.insert x.text (.dummy s)

/-! ### Expressions and proofs -/

private def term (x : Atom) : Import Term := do
  let some t := (← getEnv).term? x | failHere "expecting term"
  return t

private def useVar (b : Builder n) (vars : Vars) : Import Nat := do
  let x ← ident
  match vars[x]? with
  | none => failHere "unknown variable"
  | some (.arg i) => b.add (.var i)
  | some (.dummy s) => b.add (.dummy x s)

private partial def expr (b : Builder n) (vars : Vars) : Import Nat := do
  unless ← char? '(' do return ← useVar b vars
  let t ← term (← ident)
  b.add (.term t.name (← untilClose (expr b vars)))

/-- The parts of a proof that have a name. -/
private abbrev Subproofs := HashMap Atom Nat

private partial def proof (b : Builder n) (vars : Vars) (ps : Subproofs) (kind : ProofKind) : Import Nat := do
  unless ← char? '(' do
    unless kind == .proof do return ← useVar b vars
    let some i := ps[← ident]? | failHere "unknown subproof"
    return ← b.reuse i
  match ← ident with
  | ":conv" =>
    expect .proof ":conv"
    let target ← proof b vars ps .expr
    let c ← conv
    let p ← proof b vars ps .proof
    char ')'
    b.add (.conv target c p)
  | ":sym" =>
    expect .conv ":sym"
    let c ← conv
    char ')'
    b.add (.symm c)
  | ":unfold" =>
    expect .conv ":unfold"
    let t ← term (← ident)
    let es ← parens (proof b vars ps .expr)
    discard <| parens ident -- the dummy variables are not needed
    let c ← conv
    char ')'
    b.addUnfold t.name es c
  | ":let" =>
    expect .proof ":let"
    let h ← ident
    let p ← proof b vars ps .proof
    let i ← proof b vars (ps.insert h p) .proof
    char ')'
    return i
  | x =>
    if kind == .proof then
      let some t := (← getEnv).thm? x | failHere "expecting theorem"
      let es ← parens (proof b vars ps .expr)
      if es.length != t.arity then failHere "incorrect number of term arguments"
      b.addThm t (es ++ (← untilClose (proof b vars ps .proof)))
    else
      let t ← term x
      b.addTermOrCong t.name (← untilClose (proof b vars ps kind))
where
  conv : Import Nat := do b.asConv (← proof b vars ps .conv)
  expect (kind' : ProofKind) (cmd : String) : Import Unit := do
    if kind != kind' then failHere s!"{cmd} in invalid position"

/-! ### Commands -/

/-- Read the end of a command, and return the position of all of it. -/
private def finish (start : Offset) : Import Span := do
  char ')'
  return ⟨start, ← get⟩

private def sortCommand (start : Offset) : Import Unit := do
  let ⟨sp, x⟩ ← name
  let mods ← modifiers Modifier.ofSort (← ident?)
  let s := { name := x, span := ← fileSpan sp, full := ← finish start, mods := .ofList mods }
  if let some r := (← getEnv).sortConflict? s then throwE (r.toDiagnostic sp)
  modifyEnv (·.insertSort s)

private def termCommand (start : Offset) (isDef : Bool) (vis : Modifiers := ∅) : Import Unit := do
  let ⟨sp, x⟩ ← name
  let bs ← binders
  char '('
  let ret ← sortName
  char '('
  let ds ← deps bs.bvs
  char ')'
  let span ← fileSpan sp
  let kind : TermKind bs.arity ← if !isDef then pure .term else do
    let vars ← dummies bs.vars
    let b ← Builder.new span {} bs.ctx
    pure (.def (some (← b.expr (← expr b vars))))
  addDecl (notations := false) sp <| .term {
    name := x, span, full := ← finish start, vis, args := bs.ctx, ret, deps := .ofNat _ ds, kind }

private def thmCommand (start : Offset) (isAxiom : Bool) (vis : Modifiers := ∅) : Import Unit := do
  let ⟨sp, x⟩ ← name
  let bs ← binders
  let span ← fileSpan sp
  let b ← Builder.new span {} bs.ctx
  let hyps ← parens do
    if isAxiom then return (none, ← expr b bs.vars)
    char '('
    let h ← ident
    let e ← expr b bs.vars
    char ')'
    return (if h == "_" then none else some h, e)
  let ret ← expr b bs.vars
  let r ← b.exprs
  let thm : Thm := {
    name := x, span, full := default, vis, args := bs.ctx, heap := r.heap
    hyps := hyps.map fun (h, e) => (h, r.node e)
    ret := r.node ret, kind := .axiom }
  let kind ← if isAxiom then pure .axiom else do
    let vars ← dummies bs.vars
    let hs ← hyps.zipIdx.filterMapM fun ((h, e), i) => h.mapM fun h => return (h, ← b.add (.hyp i e))
    let p ← proof b vars (.ofList hs) .proof
    pure (.theorem (some (← b.proof _ (hs.map (·.2)) p)))
  addDecl (notations := false) sp (.thm { thm with full := ← finish start, kind })

private def command (start : Offset) : Import Unit := do
  match (← ident?).map (·.text) with
  | some "sort" => sortCommand start
  | some "term" => termCommand start (isDef := false)
  | some "def" => termCommand start (isDef := true)
  | some "axiom" => thmCommand start (isAxiom := true)
  | some "theorem" => thmCommand start (isAxiom := false) {.pub}
  | some "local" => match (← ident?).map (·.text) with
    | some "def" => termCommand start (isDef := true) {.local}
    | some "theorem" => thmCommand start (isAxiom := false)
    | _ => failHere "expecting 'def' or 'theorem'"
  | _ => failHere "expecting command keyword"

private partial def commands : Import Unit := do
  let start ← get
  if ← char? '(' then
    command start
    commands
  else if start != (← read).source.size then failHere "expected '(' or EOF"

end ImportMMU

/-- Read the file of a context. The result is the environment, and the error if it is incorrect. -/
def importMMU (ctx : Context) : BaseIO (Env × Option Diagnostic) := do
  let r ← (tryE ((ImportMMU.whitespace *> ImportMMU.commands).run' 0) ctx).toBaseIO
  return (← ctx.env.get, match r with | .ok (.error e) => some e | _ => none)

end MM0
