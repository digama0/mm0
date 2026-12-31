import MM0.Env.Basic
import MM0.Syntax.Parser

/-! The parser for formulas, which depends on the notations in the environment. -/

namespace MM0.MathParser

open Std.Internal Parsec P Parser

structure Config where
  mm0Mode : Bool
  /-- Should there be warnings for unnecessary parentheses? -/
  checkParens : Bool
  env : ParserEnv

/-- A parsed expression, its precedence, and if it was in parentheses, the precedence inside. -/
private structure Parsed where
  expr : QExpr
  prec : Prec
  inner : Option Prec := none

/-- The next token, if there is one, and the position after it. -/
private structure Ahead where
  token : Option Span
  next : Offset

/-- The arguments of a notation, which can be parsed in any order. -/
private abbrev Args := Array (Option QExpr)

private def Args.toList (args : Args) : List QExpr := (args.iter.filterMap id).toList

variable (cfg : Config)

private partial def ws : P Unit := do
  match ← peek? with
  | some ' ' | some '\n' => skip; ws
  | some '-' =>
    if !cfg.mm0Mode && (← peekAt 1) == some '-' then
      discard <| takeWhile fun c => c != '\n' && c != '$'
      ws
  | _ => return

/-- Parse a token, or return nothing at the end of the formula. -/
private partial def token : P (Option Span) := do
  let start ← position
  go start
where
  done (start : Offset) (space : Bool) : P (Option Span) := do
    let stop ← position
    if space then ws cfg
    return some ⟨start, stop⟩
  go (start : Offset) : P (Option Span) := do
    let some c ← peek? | return none
    let atStart := (← position) == start
    if !atStart && cfg.env.right.contains c then done start true
    else if cfg.env.left.contains c then skip; done start true
    else if c == '$' then if atStart then return none else done start false
    else if isSpace c then done start true
    else skip; go start

private def ahead : P Ahead := lookahead do return { token := ← token cfg, next := ← position }

private def checkParen (p : Prec) (e : Parsed) : P Unit :=
  if cfg.checkParens && e.inner.any (p ≤ ·) then warning e.expr.span "unnecessary parentheses" else pure ()

/-- Get the precedence and notation of an infix token. -/
private def infix? (tk : Option Span) : P (Option (Prec × NotaInfo)) := do
  let some tk := tk | return none
  let s := (← textOf tk).copy
  return do some ((← cfg.env.consts[s]?).2, ← cfg.env.infixes[s]?)

mutual

partial def expr (p : Prec) : P Parsed := do
  let e ← infixes p (← prefixExpr p) (← ahead cfg)
  checkParen cfg p e
  return e

/-- Parse the literals of a notation, and return the end of the last one. -/
private partial def literals (stop : Offset) (args : Args) : List Literal → P (Offset × Args)
  | [] => return (stop, args)
  | .var i q :: lits => do
    let e := (← expr q).expr
    literals e.span.stop (args.setIfInBounds i e) lits
  | .const c :: lits => do
    let msg := s!"expecting '{c}'"
    let some tk ← token cfg | failHere msg
    unless (← textOf tk) == c.toSlice do failAt tk msg
    literals tk.stop args lits

private partial def prefixExpr (p : Prec) : P Parsed := do
  let start ← position
  let c ← peek?
  if c == some ',' && !(← peekAt 1).any fun c => isSpace c || c == '$' then
    skip
    let e ← sexpr
    return { expr := .unquote ⟨start, e.span.stop⟩ e, prec := .max }
  if c == some '(' then
    skip
    ws cfg
    let e ← expr (.num 0)
    unless (← peek?) == some ')' do failHere "expecting ')'"
    skip
    let stop ← position
    ws cfg
    return { expr := e.expr.withSpan ⟨start, stop⟩, prec := .max, inner := e.prec }
  let some sp ← token cfg | failHere "expecting expression"
  let v := (← textOf sp).copy
  let failed {α} : P α := failAt sp s!"expecting prefix expression >= {p}"
  match cfg.env.consts[v]? with
  | some (_, q) =>
    let some info := cfg.env.prefixes[v]? | failed
    if q < p then failed
    let (stop, args) ← literals sp.stop (.replicate info.args none) info.lits
    return { expr := .app ⟨start, stop⟩ sp info.term args.toList, prec := q }
  | none =>
    unless c.any identStart && v.all identRest do failed
    let args ← if p ≤ .app then arguments else pure []
    let stop := (args.getLast?.elim sp QExpr.span).stop
    return { expr := .ident ⟨start, stop⟩ ⟨sp, v⟩ args, prec := if args.isEmpty then .max else .app }

/-- The arguments of a term, which are parsed until there is an error. -/
private partial def arguments (acc : Array QExpr := #[]) : P (List QExpr) := do
  let i ← position
  match ← catching (expr .max) with
  | .ok e => arguments (acc.push e.expr)
  | .error _ => setPosition i; return acc.toList

/-- Parse the rest of an expression, given its left hand side. -/
private partial def infixes (p : Prec) (l : Parsed) (next : Ahead) : P Parsed := do
  let some tk := next.token | return l
  let some (p1, info) ← infix? cfg next.token | return l
  let .var i q :: _ :: lits := info.lits | return l
  if p1 < p then return l
  setPosition next.next
  checkParen cfg q l
  let start := l.expr.span.start
  let args := (Array.replicate info.args none).setIfInBounds i (some l.expr)
  let finish (stop : Offset) (args : Args) (next : Ahead) : P Parsed :=
    infixes p { expr := .app ⟨start, stop⟩ tk info.term args.toList, prec := min l.prec p1 } next
  match lits.getLast? with
  | some (.var j q) =>
    let (_, args) ← literals tk.stop args lits.dropLast
    let (r, next) ← operand p1 (← prefixExpr q)
    checkParen cfg q r
    finish r.expr.span.stop (args.setIfInBounds j (some r.expr)) next
  | _ =>
    let (stop, args) ← literals tk.stop args lits
    finish stop args (← ahead cfg)

/-- Extend the last operand of an infix operator with operators that bind more tightly. -/
private partial def operand (p1 : Prec) (r : Parsed) : P (Parsed × Ahead) := do
  let next ← ahead cfg
  let some (q, info) ← infix? cfg next.token | return (r, next)
  if (if info.right == some true then p1 ≤ q else p1 < q) then
    operand p1 (← infixes q r next)
  else return (r, next)

end

end MM0.MathParser

namespace MM0

/-- Parse a formula, and also return warnings. -/
def QExpr.parse (cfg : MathParser.Config) (src : Source) (f : Formula) :
    Except Diagnostic QExpr × Array Diagnostic :=
  P.runAt src (f.start + 1) do
    MathParser.ws cfg
    let e ← MathParser.expr cfg (.num 0)
    if let some tk ← MathParser.token cfg then P.failAt tk "expected '$'"
    return e.expr

end MM0
