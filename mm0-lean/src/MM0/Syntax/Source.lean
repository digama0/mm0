import Std.Data.Iterators
/-! Source files, positions inside of them, and diagnostics attached to positions. -/

namespace MM0

/-! ### Bytes and text -/

/-- Decode UTF-8, where every byte that is not part of a character is replaced. -/
def decode (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some s => s
  | none => Id.run do
    let mut s := ""
    let mut i := 0
    while i < bytes.size do
      let c := bytes.utf8DecodeChar? i
      s := s.push (c.getD '\ufffd')
      i := i + (c.map (·.utf8Size)).getD 1
    return s

/-! ### Positions -/

/-- A byte offset in a source file. -/
abbrev Offset := Nat

/-- A half-open range of byte offsets. -/
structure Span where
  start : Offset
  stop : Offset
  deriving BEq, Hashable, Inhabited, Repr

namespace Span

/-- An empty range. -/
def empty (i : Offset) : Span := ⟨i, i⟩

def length (sp : Span) : Nat := sp.stop - sp.start

/-- The text in a range, without copying it. Only if the range begins or ends in the middle of a
character, then that character has to be replaced. -/
def slice (sp : Span) (text : String) : String.Slice :=
  let part? := do text.slice? (← text.pos? ⟨sp.start⟩) (← text.pos? ⟨sp.stop⟩)
  part?.getD (decode (text.toUTF8.extract sp.start sp.stop)).toSlice

/-- The range from the start of the first range to the end of the second. -/
def to (a b : Span) : Span := ⟨a.start, b.stop⟩

end Span

/-- A source file, with its canonical path and the path that is displayed to the user. -/
structure FileRef where
  path : System.FilePath
  rel : String
  deriving Inhabited

namespace FileRef

instance : BEq FileRef where beq a b := a.path == b.path
instance : Hashable FileRef where hash a := hash a.path

/-- The last component of the path. -/
def name (f : FileRef) : String := f.path.fileName.getD ""

/-- Refer to a file by its canonical path, displaying it relative to the working directory. -/
def ofPath (path : System.FilePath) : IO FileRef := do
  return ⟨path, "/".intercalate (go (← IO.currentDir).components path.components)⟩
where
  go : List String → List String → List String
    | a :: as, b :: bs => if a == b then go as bs else up (a :: as) ++ b :: bs
    | as, bs => up as ++ bs
  up := List.map fun _ => ".."

end FileRef

structure FileSpan where
  file : FileRef
  span : Span
  deriving BEq, Inhabited

/-- The contents of a file, with the offsets that begin a line (except the first). -/
structure Source where
  text : String
  lines : Array Offset
  deriving Inhabited

namespace Source

def ofString (text : String) : Source where
  text
  lines := text.utf8ByteSize.fold (init := #[]) fun i h ls =>
    if text.getUTF8Byte ⟨i⟩ h == 10 then ls.push (i + 1) else ls

/-- The number of bytes. -/
def size (src : Source) : Nat := src.text.utf8ByteSize

@[inline] def byte? (src : Source) (i : Offset) : Option UInt8 :=
  if h : i < src.text.utf8ByteSize then some (src.text.getUTF8Byte ⟨i⟩ h) else none

def slice (src : Source) (sp : Span) : String.Slice := sp.slice src.text

/-- The offset at which a (0-based) line starts. -/
def lineOffset? (src : Source) : Nat → Option Offset
  | 0 => some 0
  | n + 1 => src.lines[n]?

/-- The offset of the start of the line that contains an offset, and the (0-based) line number. -/
def lineStart (src : Source) (o : Offset) : Offset × Nat := Id.run do
  let mut lo := 0
  let mut hi := src.lines.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if src.lines[mid]! ≤ o then lo := mid + 1 else hi := mid
  return ((src.lineOffset? lo).getD 0, lo)

/-- Convert an offset to a 0-based line and column, where columns are bytes. -/
def position (src : Source) (o : Offset) : Nat × Nat :=
  let (start, line) := src.lineStart o
  (line, o - start)

/-- Like `position`, but columns are UTF-16 code units. -/
def positionUtf16 (src : Source) (o : Offset) : Nat × Nat :=
  let (start, line) := src.lineStart o
  (line, (src.slice ⟨start, o⟩).chars.fold (fun n c => n + if c.toNat > 0xffff then 2 else 1) 0)

/-- The offset of a line and column as given by `positionUtf16`. Columns after the end of the line are
at its end. -/
def offsetUtf16 (src : Source) (line col : Nat) : Offset :=
  match src.lineOffset? line with
  | none => src.size
  | some start =>
    let stop := (src.lines[line]?.map (· - 1)).getD src.size
    go start col (src.slice ⟨start, stop⟩).chars.toList
where
  go (o : Offset) : Nat → List Char → Offset
    | 0, _ | _, [] => o
    | n, c :: cs => go (o + c.utf8Size) (n - if c.toNat > 0xffff then 2 else 1) cs

/-- Replace a part of a file. -/
def replace (src : Source) (sp : Span) (text : String) : Source :=
  .ofString s!"{src.slice ⟨0, sp.start⟩}{text}{src.slice ⟨sp.stop, src.size⟩}"

end Source

/-! ### Diagnostics -/

inductive ErrorLevel where
  | info | warning | error
  deriving BEq, Ord

instance : LE ErrorLevel := leOfOrd
instance : Max ErrorLevel := maxOfLe

instance : ToString ErrorLevel where
  toString
    | .info => "info"
    | .warning => "warning"
    | .error => "error"

/-- A message about a position in the current file, with notes about related positions. -/
structure Diagnostic where
  level : ErrorLevel := .error
  span : Span
  message : String
  related : List (FileSpan × String) := []

namespace Diagnostic

def error (span : Span) (message : String) (related : List (FileSpan × String) := []) : Diagnostic :=
  { span, message, related }

def warning (span : Span) (message : String) : Diagnostic := { level := .warning, span, message }

def info (span : Span) (message : String) : Diagnostic := { level := .info, span, message }

end Diagnostic

end MM0
