import NonEmpty.String.Basic
import MM0.Syntax.Source

/-! The surface syntax of MM0 and MM1 files. -/

namespace MM0

export NonEmpty.String (NonEmptyString)

/-- The name of a sort, term, theorem, variable or lisp function. -/
abbrev Atom := String

/-- An identifier, and where it was written. -/
structure Name where
  span : Span
  text : Atom
  deriving Inhabited

/-! ### Modifiers -/

inductive Modifier where
  | pure | strict | provable | free | pub | abstract | «local»
  deriving DecidableEq

namespace Modifier

def all : List Modifier := [pure, strict, provable, free, pub, abstract, «local»]

instance : ToString Modifier where
  toString
    | pure => "pure"
    | strict => "strict"
    | provable => "provable"
    | free => "free"
    | pub => "pub"
    | abstract => "abstract"
    | «local» => "local"

/-- The modifiers of sorts, in the order of their bits in MMB files. -/
def ofSort : List Modifier := [pure, strict, provable, free]

end Modifier

/-- A set of modifiers. -/
structure Modifiers where
  has : Modifier → Bool

namespace Modifiers

instance : EmptyCollection Modifiers := ⟨⟨fun _ => false⟩⟩
instance : Singleton Modifier Modifiers := ⟨fun m => ⟨(· == m)⟩⟩
instance : Insert Modifier Modifiers := ⟨fun m ms => ⟨fun m' => m' == m || ms.has m'⟩⟩

def toList (ms : Modifiers) : List Modifier := Modifier.all.filter ms.has
def ofList (ms : List Modifier) : Modifiers := ⟨ms.contains⟩

instance : BEq Modifiers := ⟨fun a b => a.toList == b.toList⟩
instance : Inhabited Modifiers := ⟨∅⟩

def isEmpty (ms : Modifiers) : Bool := ms.toList.isEmpty

/-- Keep only some of the modifiers. Functions are evaluated, so that sets do not grow. -/
def filter (ms : Modifiers) (p : Modifier → Bool) : Modifiers := ofList (ms.toList.filter p)

end Modifiers

/-- Where a definition can be used and unfolded. -/
inductive DefAccess where
  | «public» | abstract | «local»
  deriving DecidableEq

def DefAccess.ofModifiers? (ms : Modifiers) : Option DefAccess :=
  match ms.toList with
  | [] => some .public
  | [.abstract] => some .abstract
  | [.local] => some .local
  | _ => none

/-- Is a theorem public, if it has these modifiers? -/
def Modifiers.isPublic? (ms : Modifiers) : Option Bool :=
  match ms.toList with
  | [] => some false
  | [.pub] => some true
  | _ => none

/-- The kinds of declarations, with the modifiers that are allowed for them. -/
inductive DeclKind where
  | term
  | axiom
  | theorem (isPublic : Bool)
  | def (access : DefAccess)

namespace DeclKind

/-- Add modifiers to a kind that does not have any, if they are allowed. -/
def withModifiers? (ms : Modifiers) : DeclKind → Option DeclKind
  | .def _ => (DefAccess.ofModifiers? ms).map .def
  | .theorem _ => ms.isPublic?.map .theorem
  | k => if ms.isEmpty then some k else none

def modifier? : DeclKind → Option Modifier
  | .theorem true => some .pub
  | .def .abstract => some .abstract
  | .def .local => some .local
  | _ => none

/-- The keyword, with its modifier. -/
instance : ToString DeclKind where
  toString k :=
    let keyword := match k with
      | .term => "term"
      | .axiom => "axiom"
      | .theorem _ => "theorem"
      | .def _ => "def"
    k.modifier?.elim keyword (s!"{·} {keyword}")

end DeclKind

/-! ### Expressions -/

/-- A formula, including the dollar signs. It is parsed during elaboration. -/
abbrev Formula := Span

mutual

structure SExpr where
  span : Span
  kind : SExprKind

inductive SExprKind where
  | atom (x : Atom)
  | list (es : List SExpr)
  | dottedList (es : List SExpr) (tail : SExpr)
  | number (n : Int)
  | string (s : ByteArray)
  | bool (b : Bool)
  | doc (text : String) (e : SExpr)
  | undef
  | formula (f : Formula)

end

instance : Inhabited SExpr := ⟨⟨default, .undef⟩⟩

/-- A parsed formula. Applications that come from notations have the token as their head. -/
inductive QExpr where
  | ident (span : Span) (x : Name) (args : List QExpr)
  | app (span : Span) (token : Span) (term : Atom) (args : List QExpr)
  | unquote (span : Span) (e : SExpr)
  deriving Inhabited

namespace QExpr

def span : QExpr → Span
  | ident sp .. | app sp .. | unquote sp _ => sp

def withSpan (sp : Span) : QExpr → QExpr
  | ident _ x args => ident sp x args
  | app _ tk t args => app sp tk t args
  | unquote _ e => unquote sp e

end QExpr

/-! ### Declarations -/

structure DepType where
  sort : Name
  deps : List Name

inductive TypeExpr where
  | dep (ty : DepType)
  | formula (f : Formula)

def TypeExpr.span : TypeExpr → Span
  | formula f => f
  | dep ⟨s, ds⟩ => s.span.to (ds.getLastD s).span

inductive LocalKind where
  | bound | reg | dummy | anon
  deriving BEq

def LocalKind.isBound (k : LocalKind) : Bool := k == bound || k == dummy

structure Binder where
  span : Span
  name : Option Name
  kind : LocalKind
  type : Option TypeExpr

/-- The position of the name of a binder, or the whole binder if it has none. -/
def Binder.nameSpan (b : Binder) : Span := (b.name.map Name.span).getD b.span

structure DeclStmt where
  kind : DeclKind
  name : Name
  binders : List Binder
  type : Option TypeExpr
  value : Option SExpr

/-! ### Notations -/

inductive Prec where
  | num (n : UInt32)
  | max
  deriving DecidableEq, Inhabited

namespace Prec

instance : ToString Prec where
  toString
    | num n => toString n
    | max => "max"

protected def le : Prec → Prec → Bool
  | _, max => true
  | max, num _ => false
  | num m, num n => m ≤ n

instance : LE Prec := ⟨(Prec.le · ·)⟩
instance : LT Prec := ⟨fun p q => ¬ q ≤ p⟩
instance (p q : Prec) : Decidable (p ≤ q) := inferInstanceAs (Decidable (_ = true))
instance (p q : Prec) : Decidable (p < q) := inferInstanceAs (Decidable (¬ _))
instance : Min Prec := minOfLe

/-- The precedence of function application. -/
def app : Prec := num 1024

end Prec

/-- A constant in a notation, with the position of the formula it was written in. -/
structure ConstExpr where
  formula : Formula
  span : Span
  token : NonEmptyString

inductive NotaKind where
  | prefix
  | infix (right : Bool)

structure SimpleNota where
  kind : NotaKind
  name : Name
  const : ConstExpr
  prec : Prec

inductive LiteralExpr where
  | const (c : ConstExpr) (p : Prec)
  | var (x : Name)

structure GenNota where
  name : Name
  binders : List Binder
  type : Option TypeExpr
  lits : List LiteralExpr
  /-- The precedence, and whether the notation is right associative. -/
  prec : Option (Prec × Bool)

/-! ### Statements -/

mutual

structure Stmt where
  span : Span
  kind : StmtKind

inductive StmtKind where
  | sort (x : Name) (mods : Modifiers)
  | decl (d : DeclStmt)
  | delimiter (left right : List Char)
  | simpleNota (n : SimpleNota)
  | coercion (x source target : Name)
  | notation (n : GenNota)
  | output (kind : Name) (es : List SExpr)
  | input (kind : Name) (es : List SExpr)
  | annot (e : SExpr) (s : Stmt)
  | doc (text : String) (s : Stmt)
  | do (es : List SExpr)
  | import (path : Span) (file : ByteArray)

end

/-- All statements, including those nested in annotations and doc comments. -/
partial def Stmt.nested (s : Stmt) : List Stmt :=
  s :: match s.kind with
    | .annot _ s | .doc _ s => s.nested
    | _ => []

structure AST where
  source : Source
  stmts : Array Stmt
  errors : Array Diagnostic

end MM0
