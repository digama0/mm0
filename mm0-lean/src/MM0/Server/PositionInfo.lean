import MM0.Env.MathParser

/-! Finding out what is at a position in a file. -/

namespace MM0

inductive PosKind where
  | sort
  | term
  | var (b : Binder)
  /-- An atom, which can refer to a lisp global, and if it is quoted also to a declaration. -/
  | atom (quoted : Bool)
  | file

/-- A name in a file. -/
structure PosInfo where
  span : Span
  text : String
  kind : PosKind

namespace PosInfo

private structure Scope where
  source : Source
  env : ParserEnv
  vars : Std.HashMap Atom Binder := ∅

variable (sc : Scope)

private def Scope.push (sc : Scope) (b : Binder) : Scope :=
  b.name.elim sc fun x => { sc with vars := sc.vars.insert x.text b }

private def name (kind : PosKind) (x : Name) : PosInfo := ⟨x.span, x.text, kind⟩

private def variable? (x : Name) : List PosInfo := (sc.vars[x.text]?.map fun b => name (.var b) x).toList

private def atom (quoted : Bool) (span : Span) (x : Atom) : PosInfo :=
  ⟨span, x, sc.vars[x]?.elim (.atom quoted) .var⟩

mutual

private partial def lisp (quoted : Bool) (e : SExpr) : List PosInfo :=
  match e.kind with
  | .atom x => [atom sc quoted e.span x]
  | .list [⟨_, .atom "quote"⟩, e] => lisp true e
  | .list [⟨_, .atom "unquote"⟩, e] => lisp false e
  | .list es => es.flatMap (lisp quoted)
  | .dottedList es r => es.flatMap (lisp quoted) ++ lisp quoted r
  | .doc _ e => lisp quoted e
  | .formula f => formula f
  | .number _ | .string _ | .bool _ | .undef => []

private partial def formula (f : Formula) : List PosInfo :=
  match (QExpr.parse { mm0Mode := false, checkParens := false, env := sc.env } sc.source f).1 with
  | .ok e => qexpr e
  | .error _ => []

private partial def qexpr : QExpr → List PosInfo
  | .ident _ x es => atom sc true x.span x.text :: es.flatMap qexpr
  -- Coercions do not have a token
  | .app sp tk t es => atom sc true (if tk.length == 0 then sp else tk) t :: es.flatMap qexpr
  | .unquote _ e => lisp false e

end

private def type : TypeExpr → List PosInfo
  | .dep ⟨s, ds⟩ => name .sort s :: ds.flatMap (variable? sc)
  | .formula f => formula sc f

/-- The names in some binders, and in the rest of a statement where they are in scope. -/
private def binders (sc : Scope) : List Binder → (Scope → List PosInfo) → List PosInfo
  | [], rest => rest sc
  | b :: bs, rest =>
    (b.name.map (name (.var b))).toList ++ b.type.elim [] (type sc) ++ binders (sc.push b) bs rest

/-- All names in a statement. -/
private partial def stmt (s : Stmt) : List PosInfo :=
  match s.kind with
  | .sort x _ => [name .sort x]
  | .decl d => name .term d.name ::
    binders sc d.binders fun sc => d.type.elim [] (type sc) ++ d.value.elim [] (lisp sc false)
  | .delimiter .. => []
  | .simpleNota n => [name .term n.name]
  | .coercion x s t => [name .term x, name .sort s, name .sort t]
  | .notation n => name .term n.name :: binders sc n.binders fun sc =>
    n.type.elim [] (type sc) ++ n.lits.flatMap fun | .var x => variable? sc x | .const .. => []
  | .output _ es | .input _ es | .do es => es.flatMap (lisp sc false)
  | .annot e s => lisp sc false e ++ stmt s
  | .doc _ s => stmt s
  | .import sp path => [⟨sp, decode path, .file⟩]

/-- The name at a position, and the statement that contains it. -/
def find? (ast : AST) (env : ParserEnv) (o : Offset) : Option (Stmt × PosInfo) := do
  let isIn (sp : Span) := sp.start ≤ o && o < sp.stop
  let touches (sp : Span) := sp.start ≤ o && o ≤ sp.stop
  let s ← ast.stmts.find? (touches ·.span)
  let infos := stmt { source := ast.source, env } s
  return (s, ← infos.find? (isIn ·.span) <|> infos.find? (touches ·.span))

end PosInfo

end MM0
