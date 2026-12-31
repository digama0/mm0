import MM0.Syntax.Source

/-! Rendering of diagnostics as annotated source snippets.

The output is the same as that of the `annotate-snippets` library used by mm0-rs, specialized to
messages with exactly one unlabelled annotation:
```text
error: message
  --> file.mm1:12:3
   |
12 |   some code
   |   ^^^^
   |
   = note: file.mm1:10:1: related message
``` -/

namespace MM0.Snippet

/-! ### Rows of styled characters -/

private inductive Style where
  | plain | emphasis | red | yellow | blue | green
  deriving BEq, Inhabited

private def Style.ansi : Style → String
  | plain => ""
  | emphasis => "\x1b[1m"
  | red => "\x1b[1m\x1b[91m"
  | yellow => "\x1b[1m\x1b[33m"
  | blue => "\x1b[1m\x1b[94m"
  | green => "\x1b[1m\x1b[92m"

/-- A line of the output. -/
private abbrev Row := Array (Char × Style)

namespace Row

private def put (row : Row) (col : Nat) (style : Style) (s : String) : Row :=
  if s.isEmpty then row else
  let row := row ++ Array.replicate (col + s.length - row.size) (' ', Style.plain)
  (s.foldl (fun (i, row) c => (i + 1, row.setIfInBounds i (c, style))) (col, row)).2

private def fill (row : Row) (start stop : Nat) (style : Style) (c : Char) : Row :=
  if start < stop then row.put start style ("".pushn c (stop - start)) else row

/-- Build a row from left to right. -/
private def ofPieces (pieces : List (Style × String)) : Row :=
  pieces.foldl (fun row (style, s) => row.put row.size style s) #[]

private def render (row : Row) : String := Id.run do
  let mut out := ""
  let mut style := Style.plain
  for (c, style') in row do
    if style' != style then
      out := out ++ reset style ++ style'.ansi
      style := style'
    out := out.push c
  return out ++ reset style
where
  reset (style : Style) : String := if style == .plain then "" else "\x1b[0m"

end Row

/-! ### Horizontal scrolling -/

/-- The part of each line that is displayed. -/
private structure Margin where
  left : Nat
  right : Nat
  spanRight : Nat
  width : Nat

namespace Margin

private def make (whitespace spanLeft spanRight width maxLen : Nat) : Margin :=
  let ws := whitespace - 6
  let left := spanLeft - 6
  let right := spanRight + 6
  let l0 := if ws > 20 then ws - 16 else 0
  let r0 := max maxLen l0
  let (l, r) :=
    if r0 - l0 ≤ width then (l0, r0)
    else if right ≤ ws + width then (ws, ws + width)
    else if right ≤ left + width then
      let l := left - (width - (right - left)) / 2
      (l, l + width)
    else (left, right)
  { left := l, right := r, spanRight := right, width }

private def rightOf (m : Margin) (len : Nat) : Nat :=
  if len - m.left ≤ m.width then len else min len m.right

private def cutsRight (m : Margin) (len : Nat) : Bool :=
  let right := if m.right == m.spanRight then m.right - 6 else m.right
  right < len && m.left + m.width < len

end Margin

/-! ### Annotated lines -/

/-- The part of an annotation that is on a line, as a range of columns. -/
private inductive Mark where
  | none
  | through
  | single (a b : Nat)
  | first (a b : Nat)
  | last (a b : Nat)

private def Mark.columns? : Mark → Option (Nat × Nat)
  | single a b | first a b | last a b => some (a, b)
  | none | through => .none

private structure Line where
  num : Nat
  text : String.Slice
  /-- The position of the line in the snippet. -/
  start : Offset
  stop : Offset
  mark : Mark

private def Line.marked (l : Line) : Bool := l.mark.columns?.isSome

/-- Split some code into lines, and find the part of the annotation on each line. The other positions
are relative to the start of the code. -/
private partial def annotate (src : Source) (code : Span) (num : Nat) (sp : Span) (o : Offset := 0) : List Line :=
  if o ≥ code.length then [] else
    let part (a b : Offset) := src.slice ⟨code.start + a, code.start + b⟩
    let stop := Id.run do
      let mut i := o
      while i < code.length && src.byte? (code.start + i) != some 10 do i := i + 1
      return i
    let eol := if stop < code.length then 1 else 0
    let col (p : Offset) := (part o (min p stop)).positions.length
    let mark : Mark :=
      if sp.start > stop + eol then .none
      else if sp.start ≥ o && sp.stop ≤ stop + 1 then
        let a := col sp.start
        .single a (max (col sp.stop) (a + 1))
      else if sp.start ≥ o && sp.start ≤ stop && sp.stop > stop then
        let a := col sp.start
        .first a (a + 1)
      else if sp.start < o && sp.stop > stop + 1 then .through
      else if sp.start < o && sp.stop ≥ o then
        let a := col sp.stop - 1 + if sp.stop > stop then 1 else 0
        .last a (a + 1)
      else .none
    { num, text := part o stop, start := o, stop, mark }
      :: annotate src code (num + 1) sp (stop + eol)

/-- Elide the middle of long annotations. -/
private def foldLines (ls : List Line) : List (Option Line) :=
  match ls.dropWhile (!·.marked) with
  | [] => []
  | a :: rest =>
    let (mid, rest) := rest.span (!·.marked)
    match rest, mid with
    | [], _ => [some a]
    | b :: _, m :: _ :: _ :: _ :: _ => [some a, some m, none, mid.getLast?, some b]
    | b :: _, _ => (a :: mid ++ [b]).map some

private def levelStyle : ErrorLevel → Style × Char
  | .error => (.red, '^')
  | .warning => (.yellow, '-')
  | .info => (.blue, '-')

private def titleRow (level : ErrorLevel) (msg : String) : Row :=
  .ofPieces <| ((levelStyle level).1, toString level) ::
    if msg.isEmpty then [] else [(.plain, ": "), (.emphasis, msg)]

/-- Render a message that is not about a source file. -/
def renderTitle (level : ErrorLevel) (msg : String) : String := (titleRow level msg).render

private def splitLines (s : String) : List String :=
  let ls := s.splitOn "\n"
  if ls.getLast? == some "" then ls.dropLast else ls

/-- Larger than any column. -/
private def noColumn : Nat := 2 ^ 63 - 1

/-- How the lines of a snippet are laid out. -/
private structure Layout where
  numWidth : Nat
  /-- Does the annotation have a line on the left that connects its first and last line? -/
  multiline : Bool
  margin : Margin
  color : Style
  mark : Char

namespace Layout

private def gutter (l : Layout) : Nat := l.numWidth + 3
private def codeCol (l : Layout) : Nat := if l.multiline then l.gutter + 2 else l.gutter
private def bar (l : Layout) : Row := Row.put #[] (l.numWidth + 1) .blue "|"

private def renderLine (l : Layout) (line : Line) : List Row :=
  let text := line.text.replace "\t" "    "
  let len := text.utf8ByteSize
  let left := min l.margin.left len
  let visible := ((text.drop left).take (l.margin.rightOf len - left)).copy
  let num := toString line.num
  let row := (Row.put #[] 0 .blue ("".pushn ' ' (l.numWidth - num.length) ++ num ++ " |")).put l.codeCol .plain visible
  let row := if l.margin.left > 0 then row.put l.codeCol .blue "..." else row
  let row := if l.margin.cutsRight len then row.put (l.codeCol + visible.length - 3) .blue "..." else row
  let column (a : Nat) := l.codeCol + a - left
  let connect (row : Row) := row.put l.gutter l.color "|"
  let rule (a : Nat) (row : Row) := row.fill (l.gutter + 1) (column a + 1) l.color '_'
  let underline (a b : Nat) (row : Row) :=
    (List.range' a (b - a)).foldl (fun row p => row.put (column p) l.color l.mark.toString) row
  match line.mark with
  | .none => [row]
  | .through => [connect row]
  | .single a b => [row, underline a b l.bar]
  | .first a b =>
    if (text.take a).all ' ' then [row.put l.gutter l.color "/"]
    else [row, underline a b (rule a l.bar)]
  | .last a b => [connect row, underline a b (connect (rule a l.bar))]

end Layout

/-- Render a message, given the text that is displayed for a position in another file. -/
def render (showPos : FileSpan → String) (file : FileRef) (src : Source) (e : Diagnostic) : String :=
  let (start, startLine) := src.lineStart e.span.start
  let (_, endLine) := src.lineStart e.span.stop
  let stop := (src.lineOffset? (endLine + 1)).getD src.size
  let folded := endLine ≥ startLine + 5
  let sp : Span := ⟨e.span.start - start, e.span.stop - start⟩
  -- When folding, the last line loses its line terminator
  let isTerminated := start < stop && src.byte? (stop - 1) == some 10
  let code : Span := ⟨start, if folded && e.span.stop ≤ stop && isTerminated then stop - 1 else stop⟩
  let lines := annotate src code (startLine + 1) sp
  let shown := if folded then foldLines lines else lines.map some
  let numWidth := (shown.filterMap id).foldl (fun w l => max w (toString l.num).length) 0
  let columns := lines.filterMap (·.mark.columns?)
  let indents := (lines.filter (·.text.contains (· != ' '))).map fun l => (l.text.takeWhile ' ').positions.length
  let layout : Layout := {
    numWidth
    multiline := shown.any fun | some { mark := .first .., .. } => true | _ => false
    margin := .make (indents.foldl min noColumn) (columns.foldl (fun a c => min a c.1) noColumn)
      (columns.foldl (fun b c => max b c.2) 0) (137 - (toString (startLine + 1 + lines.length)).length)
      (lines.foldl (fun n l => max n (l.stop - l.start)) 0)
    color := (levelStyle e.level).1
    mark := (levelStyle e.level).2 }
  let (line, col) :=
    match (shown.filterMap id).find? fun l => l.start ≤ sp.start && sp.start ≤ l.stop with
    | some l => (l.num, (src.slice ⟨start + l.start, e.span.start⟩).positions.length + 1)
    | none => (1, 1)
  let origin := (Row.put #[] numWidth .blue "-->").put (numWidth + 4) .plain s!"{file.rel}:{line}:{col}"
  let body := shown.flatMap fun
    | none => [(Row.ofPieces [(.blue, "...")]).put layout.gutter layout.color "|"]
    | some l => layout.renderLine l
  let pad (n : Nat) := "".pushn ' ' (numWidth + n)
  let note : FileSpan × String → List Row := fun (pos, msg) =>
    match splitLines s!"{showPos pos}: {msg}" with
    | [] => []
    | l :: ls => .ofPieces [(.plain, pad 1), (.blue, "= "), (.green, "note"), (.plain, ": " ++ l)] ::
      ls.map fun l => .ofPieces [(.plain, pad 9 ++ l)]
  let rows := titleRow e.level e.message :: origin :: layout.bar :: body ++ [layout.bar] ++ e.related.flatMap note
  "\n".intercalate (rows.map Row.render)

end MM0.Snippet
