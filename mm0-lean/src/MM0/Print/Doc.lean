/-! A small pretty printing library, which makes the same layout choices as mm0-rs. -/

namespace MM0

inductive Doc where
  | nil
  | text (s : String)
  | append (a b : Doc)
  /-- A line break that is replaced by the given text if the group fits on one line. -/
  | lineOr (s : String)
  | group (d : Doc)
  | nest (n : Nat) (d : Doc)
  deriving Inhabited

namespace Doc

instance : Append Doc := ⟨append⟩
instance : EmptyCollection Doc := ⟨nil⟩
instance : Coe String Doc := ⟨text⟩

/-- A newline or a space. -/
def line : Doc := lineOr " "

/-- Like `line`, but this decides independently of its context. -/
def softline : Doc := group line

/-- Like `softline`, but without a space. -/
def softbreak : Doc := group (lineOr "")

/-- Remove an outer group, so that the contents can be put in a larger group. -/
def ungroup : Doc → Doc
  | group d => d
  | d => d

def join (ds : List Doc) : Doc := ds.foldl (· ++ ·) nil

private inductive Mode where
  | broken | flat

private abbrev Todo := List (Nat × Mode × Doc)

/-- Does the rest of the line fit, after the group that is being tested? -/
private partial def restFits (width pos : Nat) (todo : Todo) : List Doc → Bool
  | [] => match todo with
    | [] => true
    | (_, _, d) :: todo => restFits width pos todo [d]
  | d :: ds => match d with
    | nil => restFits width pos todo ds
    | text s => let pos := pos + s.length; pos ≤ width && restFits width pos todo ds
    | append a b => restFits width pos todo (a :: b :: ds)
    | lineOr _ => true
    | group d | nest _ d => restFits width pos todo (d :: ds)

/-- Does the line fit, if the documents in the list are on one line? -/
private partial def fits (width pos : Nat) (todo : Todo) : List Doc → Bool
  | [] => restFits width pos todo []
  | d :: ds => match d with
    | nil => fits width pos todo ds
    | text s | lineOr s => let pos := pos + s.length; pos ≤ width && fits width pos todo ds
    | append a b => fits width pos todo (a :: b :: ds)
    | group d | nest _ d => fits width pos todo (d :: ds)

private partial def layout (width : Nat) (out : String) (pos : Nat) : Todo → String
  | [] => out
  | (i, mode, d) :: todo => match d, mode with
    | nil, _ => layout width out pos todo
    | text s, _ | lineOr s, .flat => layout width (out ++ s) (pos + s.length) todo
    | append a b, _ => layout width out pos ((i, mode, a) :: (i, mode, b) :: todo)
    | lineOr _, .broken =>
      -- The indentation of a line is that of the first thing on it
      let j := match todo with | (j, _) :: _ => j | [] => i
      layout width (out ++ "\n".pushn ' ' j) j todo
    | group d, .broken =>
      layout width out pos ((i, if fits width pos todo [d] then .flat else .broken, d) :: todo)
    | group d, .flat => layout width out pos ((i, mode, d) :: todo)
    | nest n d, _ => layout width out pos ((i + n, mode, d) :: todo)

/-- Display a document in 80 columns. -/
def render (d : Doc) : String := layout 80 "" 0 [(0, .broken, d)]

end Doc

end MM0
