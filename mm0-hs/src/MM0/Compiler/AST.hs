-- | The surface syntax of MM0 and MM1 files.
module MM0.Compiler.AST where

import qualified Data.ByteString as B
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.Source

-- | An identifier or token, and where it was written.
data Name = Name { nSpan :: !Span, nText :: !T.Text } deriving (Eq, Show)

data AST = AST {
  astSource :: Source,
  astStmts :: [Stmt],
  astErrors :: [Diagnostic] }

data Modifier = Pure | Strict | Provable | Free | Pub | Abstract | Local
  deriving (Eq, Ord, Enum, Bounded)

instance Show Modifier where
  show = \case
    Pure -> "pure"
    Strict -> "strict"
    Provable -> "provable"
    Free -> "free"
    Pub -> "pub"
    Abstract -> "abstract"
    Local -> "local"

type Modifiers = S.Set Modifier

-- | Modifiers as they are written before a keyword, with a trailing space.
showModifiers :: Modifiers -> T.Text
showModifiers = foldMap (T.pack . (++ " ") . show)

sortModifiers :: Modifiers
sortModifiers = S.fromList [Pure, Strict, Provable, Free]

data DeclKind = DKTerm | DKAxiom | DKTheorem | DKDef deriving (Eq)

allowedVisibility :: DeclKind -> Modifiers -> Bool
allowedVisibility k mods = S.null mods || case k of
  DKDef -> mods `elem` (S.singleton <$> [Abstract, Local])
  DKTheorem -> mods == S.singleton Pub
  _ -> False

data Stmt = Stmt { stSpan :: !Span, stKind :: StmtKind }

data StmtKind =
    Sort Name Modifiers
  | Decl Decl
  | Delimiter B.ByteString B.ByteString
  | SimpleNota SimpleNota
  | Coercion Name Name Name
  | Notation GenNota
  | Output Name [SExpr]
  | Input Name [SExpr]
  | Annot SExpr Stmt
  | DocComment T.Text Stmt
  | Do [SExpr]
  | Import Span B.ByteString

data Decl = MkDecl {
  dMods :: Modifiers,
  dKind :: DeclKind,
  dName :: Name,
  dBinders :: [Binder],
  dType :: Maybe Type,
  dValue :: Maybe SExpr }

data LocalKind = LBound | LReg | LDummy | LAnon deriving (Eq)

isBoundLocal :: LocalKind -> Bool
isBoundLocal k = k == LBound || k == LDummy

data Binder = Binder {
  bSpan :: !Span,
  bLocal :: Maybe Name,
  bKind :: LocalKind,
  bType :: Maybe Type }

-- | The position of the name of a binder, or the whole binder if it has none.
binderSpan :: Binder -> Span
binderSpan b = maybe (bSpan b) nSpan (bLocal b)

data Type = TDep AtDepType | TFormula Formula
data AtDepType = AtDepType { tSort :: Name, tDeps :: [Name] }

typeSpan :: Type -> Span
typeSpan (TFormula f) = f
typeSpan (TDep (AtDepType s ds)) = Span (spStart (nSpan s)) (spEnd (nSpan (last (s : ds))))

-- | A formula, including the dollar signs. It is parsed during elaboration.
type Formula = Span

data Prec = Prec !Int | PrecMax deriving (Eq, Ord)

instance Show Prec where
  show (Prec n) = show n
  show PrecMax = "max"

-- | A constant in a notation, with the position of the formula it was written in.
data Const = Const { cFormula :: Formula, cToken :: Name }

data NotaKind = NKPrefix | NKInfix { nkRight :: Bool } deriving (Eq)
data SimpleNota = MkSimpleNota NotaKind Name Const Prec

data Literal = LConst Const Prec | LVar Name

data GenNota = GenNota {
  gnName :: Name,
  gnBinders :: [Binder],
  gnType :: Maybe Type,
  gnLits :: [Literal],
  gnPrec :: Maybe (Prec, Bool) }

data SExpr = SExpr { seSpan :: !Span, seKind :: SExprKind }

data SExprKind =
    SAtom T.Text
  | SList [SExpr]
  | SDottedList [SExpr] SExpr
  | SNumber Integer
  | SString B.ByteString
  | SBool Bool
  | SDoc T.Text SExpr
  | SUndef
  | SFormula Formula

-- | A parsed formula. Applications that come from notations have the token as their head.
data QExpr = QExpr { qSpan :: !Span, qKind :: QExprKind }
data QExprKind =
    QIdent Name [QExpr]
  | QApp Span T.Text [QExpr]
  | QUnquote SExpr

-- | All statements, including those nested in annotations and doc comments.
nested :: Stmt -> [Stmt]
nested s = s : case stKind s of
  Annot _ s' -> nested s'
  DocComment _ s' -> nested s'
  _ -> []
