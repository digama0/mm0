import Std.Internal.Parsec
import MM0.Syntax.AST

/-! The parser for the command language of MM0 and MM1, with error recovery. -/

namespace MM0

open Std Internal Parsec

/-! ### The parser monad -/

/-- The input of the parser: a position in a file, and what has to be remembered for recovery. -/
structure Cursor where
  text : String
  pos : Offset
  /-- The end of the part of the file that is visible to the parser. -/
  stop : Offset
  stop_le : stop ≤ text.utf8ByteSize
  /-- Where the last command keyword was seen inside of an unfinished statement. -/
  restart : Option Offset := none
  /-- Errors that did not stop parsing. -/
  errors : Array Diagnostic := #[]
  /-- The position of the error, if parsing failed. -/
  failure : Span := default

namespace Cursor

/-- Get a byte as a character, given that it is visible. All characters with a meaning are ASCII, so
the other ones do not have to be decoded. -/
@[inline] def char (s : Cursor) (i : Offset) (h : i < s.stop) : Char :=
  Char.ofUInt8 (s.text.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le h s.stop_le))

@[inline] def char? (s : Cursor) (i : Offset) : Option Char :=
  if h : i < s.stop then some (s.char i h) else none

end Cursor

instance : Input Cursor Char Offset where
  pos := Cursor.pos
  next s := { s with pos := s.pos + 1 }
  curr s := (s.char? s.pos).getD default
  hasNext s := s.pos < s.stop
  next' s _ := { s with pos := s.pos + 1 }
  curr' s h := s.char s.pos (of_decide_eq_true h)

/-- A parser that keeps its state when it fails, so that it is possible to recover. -/
abbrev P := Parsec Cursor

namespace P

/-- Get something from the state. -/
@[inline] def state (f : Cursor → α) : P α := fun s => .success s (f s)

@[inline] def modify (f : Cursor → Cursor) : P Unit := fun s => .success (f s) ()

def position : P Offset := state (·.pos)

def setPosition (i : Offset) : P Unit := modify ({ · with pos := i })

/-- Skip some bytes, but not more than there are. -/
def advance (n : Nat) : P Unit := modify fun s => { s with pos := min s.stop (s.pos + n) }

def setRestart (r : Option Offset) : P Unit := modify ({ · with restart := r })

def failAt (sp : Span) (msg : String) : P α := fun s => .error { s with failure := sp } (.other msg)

def failHere (msg : String) : P α := do failAt (.empty (← position)) msg

def report (e : Diagnostic) : P Unit := modify fun s => { s with errors := s.errors.push e }

def warning (sp : Span) (msg : String) : P Unit := report (.warning sp msg)

def reportHere (msg : String) : P Unit := do report (.error (.empty (← position)) msg)

def textOf (sp : Span) : P String.Slice := state fun s => sp.slice s.text

/-- The character after the given number of bytes. -/
def peekAt (k : Nat) : P (Option Char) := state fun s => s.char? (s.pos + k)

/-- The range from the current position to the end of the file. -/
def toEnd : P Span := state fun s => ⟨s.pos, s.stop⟩

/-- Run a parser without consuming input. -/
def lookahead (p : P α) : P α := do
  let i ← position
  let a ← p
  setPosition i
  return a

/-- Run a parser and return its failure. The parser may have consumed input. -/
def catching (p : P α) : P (Except Diagnostic α) := fun s =>
  match p s with
  | .success s a => .success s (.ok a)
  | .error s e => .success s (.error (.error s.failure (toString e)))

/-- Parse as if the file ended at the given position. -/
def truncatedAt (stop : Offset) (p : P α) : P α := fun s =>
  let short := { s with stop := min stop s.stop, stop_le := Nat.le_trans (Nat.min_le_right ..) s.stop_le }
  let restore (t : Cursor) : Cursor := { s with
    pos := t.pos, restart := t.restart, errors := t.errors, failure := t.failure }
  match p short with
  | .success t a => .success (restore t) a
  | .error t e => .error (restore t) e

/-- Repeat a parser until it returns nothing. -/
partial def many (p : P (Option α)) (acc : Array α := #[]) : P (Array α) := do
  match ← p with
  | some a => many p (acc.push a)
  | none => return acc

/-- Skip characters while they satisfy a condition. -/
partial def takeWhile (f : Char → Bool) : P Span := do
  let i ← position
  let rec go : P Unit := do
    if let some _ ← peekWhen? f then skip; go
  go
  return ⟨i, ← position⟩

/-- Run a parser in the middle of a file, and return its result and the errors it recovered from. -/
def runAt (src : Source) (i : Offset) (p : P α) : Except Diagnostic α × Array Diagnostic :=
  match p { text := src.text, pos := i, stop := src.size, stop_le := Nat.le_refl _, restart := some 0 } with
  | .success s a => (.ok a, s.errors)
  | .error s e => (.error (.error s.failure (toString e)), s.errors)

end P

namespace Parser

open P

/-! ### Lexical structure -/

def isSpace (c : Char) : Bool := c == ' ' || c == '\n'
def identStart (c : Char) : Bool := c.isAlpha || c == '_'
def identRest (c : Char) : Bool := c.isAlphanum || c == '_'
def lispIdent (c : Char) : Bool := identRest c || "!%&*/:<=>?^~+-.@".contains c
def isHexDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def digitValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- Is this the start of a comment, that is not a documentation comment? -/
private def atComment : P Bool :=
  return (← peekAt 0) == some '-' && (← peekAt 1) == some '-' && (← peekAt 2) != some '|'

/-- Skip whitespace and comments. -/
partial def ws : P Unit := do
  match ← peek? with
  | some ' ' | some '\n' => skip; ws
  | some '\t' =>
    let sp ← takeWhile (· == '\t')
    report (.error sp "tabs are not permitted in MM0 files")
    ws
  | some '\r' =>
    let i ← position
    skip
    report (.error ⟨i, i + 1⟩ "carriage return (windows style newlines) are not permitted in MM0 files")
    ws
  | some '-' =>
    if ← atComment then
      discard <| takeWhile (· != '\n')
      advance 1
      ws
  | _ => return

/-- Parse a character, and return the position after it. -/
def char? (c : Char) : P (Option Offset) := do
  let some _ ← peekWhen? (· == c) | return none
  skip
  let i ← position
  ws
  return some i

def has (c : Char) : P Bool := return (← char? c).isSome

def char (c : Char) : P Offset := do
  let some i ← char? c | failHere s!"expecting '{c}'"
  return i

private def keywords : List String := [
  "sort", "delimiter", "term", "axiom", "theorem", "def", "input", "output", "prefix",
  "infixl", "infixr", "coercion", "notation", "do", "import", "exit"]

/-- Parse an identifier or `_`. -/
def ident_? : P (Option Name) := do
  let some _ ← peekWhen? identStart | return none
  let span ← takeWhile identRest
  let text ← textOf span
  if (← state (·.restart)).isNone && keywords.iter.any (text == ·.toSlice) then setRestart span.start
  ws
  return some { span, text := text.copy }

def ident? : P (Option Name) := return (← ident_?).filter (·.text != "_")

def required (msg : String) (p : P (Option α)) : P α := do
  let some a ← p | failHere msg
  return a

def name : P Name := required "expecting identifier" ident?
def name_ : P Name := required "expecting identifier" ident_?

def keyword (msg : String) (f : String → Option α) : P α :=
  required msg do return (← ident_?).bind (f ·.text)

/-- Parse consecutive lines of the form `--| text`, and return the position after them. -/
partial def docComment? (acc : Option (String × Offset) := none) : P (Option (String × Offset)) := do
  if (← peekAt 0) == some '-' && (← peekAt 1) == some '-' && (← peekAt 2) == some '|' then
    advance 3
    let i ← position
    discard <| takeWhile (· != '\n')
    advance 1
    let stop ← position
    let line ← textOf ⟨i, stop⟩
    discard <| takeWhile (· == ' ')
    docComment? (some ((acc.map (·.1)).getD "" ++ line, stop))
  else
    if acc.isSome then ws
    return acc

def formula? : P (Option Formula) := do
  let some _ ← peekWhen? (· == '$') | return none
  let sp ← toEnd
  skip
  discard <| takeWhile (· != '$')
  if (← peek?).isNone then
    setPosition sp.start
    failAt sp "unclosed formula literal"
  skip
  let i ← position
  ws
  return some ⟨sp.start, i⟩

/-- Parse a string literal, and return its position. -/
partial def string : P (Span × ByteArray) := do
  let whole ← toEnd
  unless (← peek?) == some '"' do failHere "expected an string literal"
  skip
  let bytes ← go whole .empty
  let i ← position
  ws
  return (⟨whole.start, i⟩, bytes)
where
  next (whole : Span) : P Char := do
    let some c ← peek? | setPosition whole.start; failAt whole "unclosed string literal"
    skip
    return c
  go (whole : Span) (acc : ByteArray) : P ByteArray := do
    match ← next whole with
    | '"' => return acc
    | '\\' => match ← next whole with
      | '\\' => go whole (acc.push '\\'.toUInt8)
      | 'n' => go whole (acc.push '\n'.toUInt8)
      | 'r' => go whole (acc.push '\r'.toUInt8)
      | '"' => go whole (acc.push '"'.toUInt8)
      | 'x' | 'X' =>
        let i ← position
        match ← peekAt 0, ← peekAt 1 with
        | some a, some b =>
          if isHexDigit a && isHexDigit b then
            advance 2
            go whole (acc.push (16 * digitValue a + digitValue b).toUInt8)
          else
            warning ⟨i - 2, i + 2⟩ "invalid hex escape"
            setPosition (i - 1)
            go whole (acc.push '\\'.toUInt8)
        | _, _ => unknown whole acc
      | _ => unknown whole acc
    | c => go whole (acc.push c.toUInt8)
  unknown (whole : Span) (acc : ByteArray) : P ByteArray := do
    let i ← position
    warning ⟨i - 2, i⟩ "unknown escape sequence"
    setPosition (i - 1)
    go whole (acc.push '\\'.toUInt8)

def number : P (Span × Nat) := do
  let start ← position
  let n ← match ← peekAt 0, ← peekAt 1 with
    | some '0', some 'x' | some '0', some 'X' => advance 2; digits 16 isHexDigit
    | _, _ => digits 10 Char.isDigit
  let stop ← position
  ws
  return (⟨start, stop⟩, n)
where
  digits (base : Nat) (isDigit : Char → Bool) : P Nat := do
    let sp ← takeWhile isDigit
    if sp.length == 0 then failHere "expected a number"
    return (← textOf sp).chars.fold (fun n c => base * n + digitValue c) 0

/-! ### S-expressions -/

private def isAtom (x : Atom) (e : SExpr) : Bool :=
  match e.kind with
  | .atom y => x == y
  | _ => false

private def dottedList (es : List SExpr) : Option SExpr → SExprKind
  | none => .list es
  | some e => match e.kind with
    | .dottedList es' e => .dottedList (es ++ es') e
    | .list es' => .list (es ++ es')
    | _ => .dottedList es e

/-- The operands of `b op c op d`, if every operator is the given one. -/
private def operands (op : SExpr) : List SExpr → Option (List SExpr)
  | [b] => some [b]
  | b :: op' :: bs => match op.kind, op'.kind with
    | .atom x, .atom y => if x == y then (b :: ·) <$> operands op bs else none
    | _, _ => none
  | [] => none

/-- Interpret `{a op b op c}` as `(op a b c)`, and other long lists as `(:nfx ...)`. -/
private def curlyTransform (start : Offset) (dotted : Bool) : List SExpr → List SExpr
  | es@(a :: op :: rest@(_ :: _)) =>
    match if dotted then none else operands op rest with
    | some args => op :: a :: args
    | none => ⟨⟨start, start + 1⟩, .atom ":nfx"⟩ :: es
  | es => es

mutual

partial def sexpr : P SExpr := do
  let start ← position
  if let some (doc, _) ← docComment? then
    let e ← sexpr
    return ⟨⟨start, e.span.stop⟩, .doc doc e⟩
  let e ← sexprDot
  if isAtom "." e then failAt e.span "'.' is not a valid s-expression"
  return e

/-- Parse an s-expression, or the dot in a dotted list. -/
private partial def sexprDot : P SExpr := do
  let start ← position
  let quoted (q : Atom) : P SExpr := do
    skip
    let e ← sexpr
    return ⟨⟨start, e.span.stop⟩, .list [⟨⟨start, start + 1⟩, .atom q⟩, e]⟩
  let list (curly : Bool) (close : Char) : P SExpr := do skip; ws; sexprList start curly close
  match ← peek? with
  | some '\'' => quoted "quote"
  | some ',' => quoted "unquote"
  | some '(' => list false ')'
  | some '[' => list false ']'
  | some '{' => list true '}'
  | some '"' => let (sp, s) ← string; return ⟨sp, .string s⟩
  | some '#' =>
    skip
    let k ← name
    let sp : Span := ⟨k.span.start - 1, k.span.stop⟩
    match k.text with
    | "t" => return ⟨sp, .bool true⟩
    | "f" => return ⟨sp, .bool false⟩
    | "undef" => return ⟨sp, .undef⟩
    | k => failAt sp s!"unknown keyword '{k}'"
  | some '$' => let f ← required "expected an s-expression" formula?; return ⟨f, .formula f⟩
  | c =>
    if c.any Char.isDigit then
      let (sp, n) ← number
      return ⟨sp, .number n⟩
    let sp ← takeWhile lispIdent
    if sp.length == 0 then failHere "expected an s-expression"
    let x ← textOf sp
    ws
    return ⟨sp, .atom x.copy⟩

private partial def sexprList (start : Offset) (curly : Bool) (close : Char) (acc : Array SExpr := #[]) :
    P SExpr := do
  let finish (stop : Offset) (tail : Option SExpr) : SExpr :=
    let es := acc.toList
    ⟨⟨start, stop⟩, dottedList (if curly then curlyTransform start tail.isSome es else es) tail⟩
  if let some stop ← char? close then return finish stop none
  let e ← sexprDot
  if isAtom "." e then
    if acc.isEmpty then failAt e.span "(. x) partial dotted list is invalid"
    let e ← sexpr
    return finish (← char close) (some e)
  else if !curly && isAtom "@" e then
    let e ← sexprList e.span.start false close
    return ⟨⟨start, e.span.stop⟩, .list (acc.push e).toList⟩
  else sexprList start curly close (acc.push e)

end

/-! ### Declarations -/

/-- Parse modifiers, and the identifier that follows them. -/
private partial def modifiers (ms : Modifiers := ∅) : P (Modifiers × Option Name) := do
  let x ← ident_?
  let some m := x.bind fun x => Modifier.all.find? (toString · == x.text) | return (ms, x)
  if ms.has m then reportHere "double modifier"
  modifiers (insert m ms)

private def type : P TypeExpr := do
  if let some f ← formula? then return .formula f
  return .dep ⟨← name, (← P.many ident?).toList⟩

private def binderGroup? : P (Option (List Binder)) := do
  let start ← position
  let curly ← has '{'
  unless curly do unless ← has '(' do return none
  let locals ← P.many do
    if ← has '.' then return some (← name_, true)
    return (← ident_?).map (·, false)
  let type ← if ← has ':' then some <$> type else pure none
  let span := ⟨start, ← char (if curly then '}' else ')')⟩
  if let (some (.formula _), true) := (type, curly) then failAt span "formulas must be in regular binders"
  let kind (x : Name) (dummy : Bool) : LocalKind :=
    if x.text == "_" then .anon else if dummy then .dummy else if curly then .bound else .reg
  return some <| Iter.toList <| locals.iter.map fun (x, dummy) =>
    { span, name := some x, kind := kind x dummy, type }

private def binders : P (List Binder) := return ((← P.many binderGroup?).iter.flatMap (·.iter)).toList

/-- Parse `t1 > t2 > t3`, and return the last type separately. -/
private partial def arrows (acc : Array TypeExpr := #[]) : P (Array TypeExpr × TypeExpr) := do
  let t ← type
  if ← has '>' then arrows (acc.push t) else return (acc, t)

private def optionalType : P (Option TypeExpr) := do
  if ← has ':' then some <$> type else return none

private def decl (mods : Modifiers) (sp : Span) (kind : DeclKind) : P DeclStmt := do
  let some kind := kind.withModifiers? mods | failAt sp "invalid modifiers for this keyword"
  let name ← name_
  let bis ← binders
  let (hyps, type) ← if ← has ':' then
      let (tys, t) ← arrows
      let hyps := tys.iter.map fun t => { span := t.span, name := none, kind := .anon, type := some t }
      pure (hyps.toList, some t)
    else pure ([], none)
  let value ← if ← has '=' then some <$> sexpr else pure none
  if type.isNone && value.isNone then failHere "type or value expected"
  return { kind, name, binders := bis ++ hyps, type, value }

/-- The positions of the words in a formula. -/
private partial def words (f : Formula) : P (Array Span) := do
  let start ← position
  setPosition (f.start + 1)
  let ws ← truncatedAt (f.stop - 1) <| P.many do
    discard <| takeWhile isSpace
    let w ← takeWhile (!isSpace ·)
    return if w.length == 0 then none else some w
  setPosition start
  return ws

private def constant : P ConstExpr := do
  let f ← required "expected a constant" formula?
  match ← words f with
  | #[] => failAt f "constant is empty"
  | #[x] =>
    let text := (← textOf x).copy
    if h : text = "" then failAt f "constant is empty" else return ⟨f, x, ⟨text, h⟩⟩
  | xs => failAt (xs[0]!.to xs.back!) "constant contains embedded whitespace"

private def prec : P Prec := do
  if let some _ ← peekWhen? Char.isDigit then
    let (sp, n) ← number
    if n ≥ UInt32.size then failAt sp "precedence out of range"
    return .num n.toUInt32
  keyword "expected number or 'max'" fun x => if x == "max" then some .max else none

private def simpleNota (kind : NotaKind) : P SimpleNota := do
  let name ← name
  discard <| char ':'
  let const ← constant
  keyword "expected 'prec'" fun x => if x == "prec" then some () else none
  return { kind, name, const, prec := ← prec }

private def literal? : P (Option LiteralExpr) := do
  if ← has '(' then
    let c ← constant
    discard <| char ':'
    let p ← prec
    discard <| char ')'
    return some (.const c p)
  return (← ident?).map .var

private def genNota : P GenNota := do
  let name ← name
  let binders ← binders
  let type ← optionalType
  discard <| char '='
  let lits := (← P.many literal?).toList
  let prec ← if ← has ':' then
      let p ← prec
      let right ← keyword "expected 'lassoc' or 'rassoc'" fun
        | "lassoc" => some false
        | "rassoc" => some true
        | _ => none
      pure (some (p, right))
    else pure none
  return { name, binders, type, lits, prec }

/-- The characters in a delimiter command. -/
private def delimiters (f : Formula) : P (List Char) := do
  let ws ← words f
  for w in ws do
    if w.length > 1 then report (.error w "delimiter must have one character")
  let text ← state (·.text)
  return (ws.iter.flatMap fun w => (w.slice text).bytes.map Char.ofUInt8).toList

/-! ### Statements -/

mutual

partial def stmt? : P (Option Stmt) := do
  let start ← position
  let nested (kind : Stmt → StmtKind) (stop : Offset) (msg : String) : P (Option Stmt) := do
    let some s ← stmt? | failAt ⟨start, stop⟩ msg
    return some ⟨⟨start, s.span.stop⟩, kind s⟩
  if let some (doc, stop) ← docComment? then
    return ← nested (.doc doc) stop "statement expected after doc comment"
  if ← has '@' then
    let e ← sexpr
    return ← nested (.annot e) e.span.stop "statement expected after annotation"
  let (mods, kw) ← modifiers
  setRestart none
  match kw with
  | some k => command start mods k
  | none =>
    if mods.isEmpty && (← peek?).isNone then return none
    failHere "expected command keyword"

private partial def command (start : Offset) (mods : Modifiers) (k : Name) : P (Option Stmt) := do
  let finish (kind : StmtKind) : P (Option Stmt) := return some ⟨⟨start, ← char ';'⟩, kind⟩
  let noModifiers (msg : String) : P Unit := unless mods.isEmpty do report (.error k.span msg)
  let decl (kind : DeclKind) : P (Option Stmt) := do finish (.decl (← decl mods k.span kind))
  let nota {α} (p : P α) (kind : α → StmtKind) : P (Option Stmt) := do
    noModifiers "notation commands do not take modifiers"
    finish (kind (← p))
  let inout (kind : Name → List SExpr → StmtKind) : P (Option Stmt) := do
    noModifiers "input/output commands do not take modifiers"
    let x ← name
    discard <| char ':'
    let es ← P.many do
      if ← lookahead (has ';') then return none
      some <$> sexpr
    finish (kind x es.toList)
  match k.text with
  | "sort" =>
    let sortMods := mods.filter Modifier.ofSort.contains
    unless sortMods == mods do reportHere "sorts do not take visibility modifiers"
    let x ← name
    finish (.sort x sortMods)
  | "delimiter" =>
    unless mods.isEmpty do reportHere "'delimiter' does not take modifiers"
    let left ← delimiters (← required "expected formula" formula?)
    let right ← if let some f ← formula? then delimiters f else pure left
    finish (.delimiter left right)
  | "term" => decl .term
  | "axiom" => decl .axiom
  | "theorem" => decl (.theorem false)
  | "def" => decl (.def .public)
  | "input" => inout .input
  | "output" => inout .output
  | "prefix" => nota (simpleNota .prefix) .simpleNota
  | "infixl" => nota (simpleNota (.infix false)) .simpleNota
  | "infixr" => nota (simpleNota (.infix true)) .simpleNota
  | "coercion" => nota (kind := id) do
    let x ← name
    discard <| char ':'
    let source ← name
    discard <| char '>'
    return .coercion x source (← name)
  | "notation" => nota genNota .notation
  | "do" =>
    noModifiers "do blocks do not take modifiers"
    let es ← if ← has '{' then P.many do
        if ← has '}' then return none
        some <$> sexpr
      else pure #[← sexpr]
    finish (.do es.toList)
  | "import" =>
    noModifiers "import statements do not take modifiers"
    let (sp, file) ← string
    finish (.import sp file)
  | "exit" =>
    noModifiers "exit does not take modifiers"
    discard <| char ';'
    report (.error k.span "early exit on 'exit' command")
    return none
  | x =>
    setPosition start
    failAt k.span s!"unknown command '{x}'"

end

/-- Parse a statement that begins at the last keyword in a statement that failed to parse. A keyword
in the middle of a statement probably means that the statement was not finished. -/
private partial def restart? (start : Offset) : P (Option (Option Stmt)) := do
  let some i ← state (·.restart) | return none
  setPosition i
  setRestart none
  match ← catching stmt? with
  | .error _ => restart? start
  | .ok s =>
    let stop ← position
    setPosition start
    if let .error e ← truncatedAt i (catching stmt?) then report e
    setPosition stop
    return some s

/-- Skip to the end of the statement, or the next keyword. Like in mm0-rs, the character after a
space is not checked, so a keyword is only found directly after another word. -/
private partial def skipStmt (afterSpace : Bool := false) : P Unit := do
  let some c ← peek? | return
  if afterSpace then next c
  else if c == ';' then skip; ws
  else if (← ident_?).isNone then next c
  else if (← state (·.restart)).isNone then skipStmt
where
  next (c : Char) : P Unit := do
    skip
    skipStmt (isSpace c)

/-- Parse a statement, skipping over text that does not parse. -/
private partial def stmtRecover? : P (Option Stmt) := do
  let start ← position
  setRestart none
  match ← catching stmt? with
  | .ok s => return s
  | .error e =>
    if let some s ← restart? start then return s
    report e
    skipStmt
    stmtRecover?

end Parser

def AST.parse (source : Source) : AST :=
  match P.runAt source 0 (do P.setRestart none; Parser.ws; P.many Parser.stmtRecover?) with
  | (.ok stmts, errors) => { source, stmts, errors }
  | (.error e, _) => { source, stmts := #[], errors := #[e] }

end MM0
