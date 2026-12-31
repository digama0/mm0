import MM0.Print.Doc
import MM0.Env.Basic
import MM0.Lisp.Print

/-! Pretty printing of expressions and proofs, using the notations in the environment. -/

namespace MM0

/-- What is needed for pretty printing. -/
structure Pretty where
  env : Env
  source : Source

namespace Pretty

/-- A document, and how it behaves when it is next to other tokens. -/
private structure Piece where
  /-- Can this be written without a space on the left, or on the right? -/
  left : Bool := false
  right : Bool := false
  /-- Is it a single token? -/
  small : Bool := false
  doc : Doc
  deriving Inhabited

private def Piece.map (f : Doc → Doc) (p : Piece) : Piece := { p with doc := f p.doc }

private def appendWith (sep : Doc) (a b : Piece) : Piece :=
  { left := a.left, right := b.right, doc := a.doc ++ sep ++ b.doc }

private instance : Append Piece where
  append a b := appendWith (if a.right || b.left then .softbreak else .softline) a b

private def word (s : String) : Piece := { small := true, doc := s }

private def token (p : Pretty) (tk : Token) : Piece where
  left := p.env.parser.right.contains tk.front
  right := p.env.parser.left.contains tk.back
  small := true
  doc := tk

private def isSmall (v : Val) : BaseIO Bool :=
  return match ← v.unwrap with
    | .list es => es.isEmpty
    | .dotted .. | .atomMap _ | .goal _ => false
    | _ => true

/-- Add arguments to a function. Every argument after the first large one is on its own line. -/
private def app (hd : Piece) : List Piece → Piece
  | [] => hd
  | e :: es =>
    if e.small then app (appendWith .softline hd e) es
    else (e :: es).foldl (appendWith .line) hd

/-- Match an application of a term to the right number of arguments. -/
private def termArgs? (p : Pretty) (e : Val) : BaseIO (Option (Atom × List Val)) := do
  let some (hd :: args) ← e.list? | return none
  let some t ← hd.atom? | return none
  return if (p.env.term? t).any (·.arity == args.length) then some (t, args) else none

mutual

private partial def expr (p : Pretty) (e : Val) : BaseIO (Prec × Piece) := do
  let pe := p.env.parser
  let other : BaseIO (Prec × Piece) := do
    return (.max, { small := ← isSmall e, doc := ← lisp p e })
  let some (t, args) ← termArgs? p e | other
  let nota := pe.declNota.getD t {}
  if nota.coe then
    if let arg :: _ := args then return ← expr p arg
  match nota.tokens with
  | (tk, true) :: _ =>
    let some info := pe.infixes[tk]? | other
    let some doc ← infix? p t info args | other
    return (prec pe tk, doc.map fun d => .group (.nest 2 d))
  | (tk, false) :: _ =>
    let lits := pe.prefixes[tk]?.elim [] NotaInfo.lits
    return (prec pe tk, ← lits.foldlM (init := token p tk) fun doc l => return doc ++ (← literal p args l))
  | [] =>
    if args.isEmpty then return (.max, word t)
    let docs ← args.mapM (exprParen p .max)
    return (.app, (app (word t) docs).map fun d => .group (.nest 2 d))
where
  prec (pe : ParserEnv) (tk : Token) : Prec := pe.consts[tk]?.elim .max (·.2)

private partial def exprParen (p : Pretty) (q : Prec) (e : Val) : BaseIO Piece := do
  let (q', doc) ← expr p e
  return if q' < q then token p "(" ++ doc ++ token p ")" else doc

private partial def literal (p : Pretty) (args : List Val) : Literal → BaseIO Piece
  | .var i q => exprParen p q (args[i]?.getD .undef)
  | .const tk => return token p tk

/-- Display an infix operator, collecting nested applications on the associative side. -/
private partial def infix? (p : Pretty) (t : Atom) (info : NotaInfo) (args : List Val) :
    BaseIO (Option Piece) := do
  let l :: op :: rest := info.lits | return none
  let nested (i : Nat) (q : Prec) : BaseIO Piece := do
    let e := args[i]?.getD .undef
    if let some (t', args') ← termArgs? p e then
      if t == t' then
        if let some doc ← infix? p t info args' then return doc
    return (← exprParen p q e).map .group
  let groups (doc : Piece) (lits : List Literal) : BaseIO Piece :=
    lits.foldlM (init := doc) fun doc l => return doc ++ (← literal p args l).map .group
  let last := rest.getLast?
  if info.right == some true then
    let some (.var i q) := last | return none
    let doc ← groups (← operator args (← literal p args l) op) rest.dropLast
    return some (appendWith .line doc (← nested i q))
  else
    let .var i q := l | return none
    let doc ← operator args (← nested i q) op
    let some last := last | return some doc
    return some (appendWith .line (← groups doc rest.dropLast) ((← literal p args last).map .group))
where
  /-- Punctuation does not have a space on the left if it is allowed. -/
  operator (args : List Val) (doc : Piece) (op : Literal) : BaseIO Piece := do
    let doc' ← literal p args op
    let punctuation := match op with | .const tk => [",", ";", ".", ":"].contains tk | _ => false
    return appendWith (if punctuation && (doc.right || doc'.left) then .softbreak else .softline) doc doc'

private partial def lisp (p : Pretty) (e : Val) : BaseIO Doc := do
  match ← e.unwrap with
  | .list _ | .dotted .. =>
    let (hd :: es, r) ← e.elements | nonList (← e.elements).2
    let thm := (← hd.atom?).bind p.env.thm?
    let (hd, rest) ← match thm.filter (·.arity ≤ es.length) with
      | some t =>
        let docs ← (t.args.types.zip es).mapM fun (ty, arg) => match ty with
          | .bound _ => return { small := true, doc := ← lisp p arg }
          | .reg .. => return { small := ← isSmall arg, doc := (← exprParen p .max arg).doc }
        pure (.group (app (word t.name) docs).doc, es.drop t.arity)
      | none => pure (← lisp p hd, es)
    let mut doc := hd
    for e in rest do doc := doc ++ (.line ++ (← lisp p e))
    unless ← r.isNil do doc := doc ++ (" ." ++ .line ++ (← lisp p r) : Doc)
    return .group (.nest 2 ("(" ++ doc ++ ")"))
  | v => return .text (← v.print p.source)
where
  nonList (r : Val) : BaseIO Doc := do if ← r.isNil then return "()" else lisp p r

end

/-- Pretty print a value. -/
def text (p : Pretty) (e : Val) : BaseIO String := return (← expr p e).2.doc.render

private def formula (p : Pretty) (e : Val) : BaseIO Doc := return (← exprParen p (.num 0) e).doc

/-- An expression as it would be written in a formula, with dollar signs. -/
def delimited (p : Pretty) (e : Val) (close : String := " $") : BaseIO Doc :=
  return .group ("$ " ++ (← formula p e).ungroup ++ close)

def formulaText (p : Pretty) (e : Val) : BaseIO String := return (← delimited p e).render

def unifyError (p : Pretty) (e1 e2 : Val) : BaseIO String := do
  let d1 ← formula p e1
  let d2 ← formula p e2
  return Doc.render <| .group <|
    "failed to unify:" ++ .line ++ d1 ++ .nest 2 (.line ++ "=?=") ++ .line ++ d2

/-- The error when a theorem application, or the subproof with the given number, does not prove what
it should. -/
def substError (p : Pretty) (subproof : Option Nat) (thm proved : Val) (hyps : List Val) (ret : Val) :
    BaseIO String := do
  let proved ← delimited p proved
  let hyps ← hyps.mapM (delimited p)
  let ret ← delimited p ret
  let thm ← formula p thm
  let (msg, e1, e2) := match subproof with
    | some i => (s!"Subproof {i + 1} of", proved, hyps[i]?.getD .nil)
    | none => ("Theorem application", ret, proved)
  let «section» (msg : String) (e : Doc) : Doc := .nest 2 (msg ++ .line ++ e)
  let statement := .group (.group thm ++ ":" ++ .line ++ .join (hyps.map fun h => h ++ " >" ++ .line) ++ ret)
  return Doc.render <| .nest 2 (msg ++ .line ++ statement) ++ .line ++
    «section» "proved" e1 ++ .line ++ «section» "but was supposed to prove" e2

end Pretty

end MM0
