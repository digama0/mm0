-- | Finding out what is at a position in a file.
module MM0.Compiler.PositionInfo (PosInfo(..), InfoKind(..), positionInfo) where

import Data.List (find)
import qualified Data.HashMap.Strict as H
import qualified Data.Text as T
import MM0.Compiler.AST
import MM0.Compiler.Env hiding (Decl, Literal, Sort)
import MM0.Compiler.MathParser
import MM0.Compiler.Source

data InfoKind =
    SortInfo
  | VarInfo Binder
  | TermInfo
  -- | An atom, which can refer to a lisp global, and if it is quoted also to a declaration.
  | AtomInfo Bool
  | FileInfo

data PosInfo = PosInfo { piSpan :: Span, piText :: T.Text, piKind :: InfoKind }

type Vars = H.HashMap T.Text Binder

-- | Get the thing at a position, and the statement that contains it.
positionInfo :: Env -> AST -> Offset -> Maybe (Stmt, PosInfo)
positionInfo env ast o = do
  st <- find (contains . stSpan) (astStmts ast)
  (st, ) <$> find (contains . piSpan) (statement env (astSource ast) st)
  where contains (Span a b) = a <= o && o <= b

-- | Everything that has information in a statement.
statement :: Env -> Source -> Stmt -> [PosInfo]
statement env src = go where
  go st = case stKind st of
    Sort _ _ -> []
    Decl d -> binders H.empty (dBinders d) $ \vars ->
      foldMap (type' vars) (dType d) ++ foldMap (lisp vars False) (dValue d)
    Delimiter _ _ -> []
    SimpleNota (MkSimpleNota _ x _ _) -> [info TermInfo x]
    Coercion x s1 s2 -> [info TermInfo x, info SortInfo s1, info SortInfo s2]
    Notation n -> info TermInfo (gnName n) : binders H.empty (gnBinders n) (\vars ->
      foldMap (type' vars) (gnType n) ++ concat [variable vars x | LVar x <- gnLits n])
    Output _ es -> concatMap (lisp H.empty False) es
    Input _ es -> concatMap (lisp H.empty False) es
    Annot e st' -> lisp H.empty False e ++ go st'
    DocComment _ st' -> go st'
    Do es -> concatMap (lisp H.empty False) es
    Import sp path -> [PosInfo sp (decode path) FileInfo]

  info k (Name sp x) = PosInfo sp x k
  variable vars x = [info (VarInfo b) x | Just b <- [H.lookup (nText x) vars]]

  binders :: Vars -> [Binder] -> (Vars -> [PosInfo]) -> [PosInfo]
  binders vars [] k = k vars
  binders vars (b : bs) k = foldMap (\x -> [info (VarInfo b) x]) (bLocal b) ++
    foldMap (type' vars) (bType b) ++
    binders (maybe id (\x -> H.insert (nText x) b) (bLocal b) vars) bs k

  type' vars = \case
    TDep (AtDepType s ds) -> info SortInfo s : concatMap (variable vars) ds
    TFormula f -> formula vars f

  formula vars f = foldMap (expr vars) (fst (parseFormula False False (eParser env) src f))

  expr vars (QExpr sp e) = case e of
    QIdent x es -> head' (nSpan x) (nText x) ++ concatMap (expr vars) es
    QApp hd x es -> head' hd x ++ concatMap (expr vars) es
    QUnquote e' -> lisp vars False e'
    where head' hd x = atom vars True (if spanLen hd == 0 then sp else hd) x

  atom vars quoted sp x = [PosInfo sp x (maybe (AtomInfo quoted) VarInfo (H.lookup x vars))]

  lisp vars quoted (SExpr sp e) = case e of
    SAtom x -> atom vars quoted sp x
    SList [SExpr _ (SAtom "quote"), e'] -> lisp vars True e'
    SList [SExpr _ (SAtom "unquote"), e'] -> lisp vars False e'
    SList es -> concatMap (lisp vars quoted) es
    SDottedList es r -> concatMap (lisp vars quoted) (es ++ [r])
    SDoc _ e' -> lisp vars quoted e'
    SFormula f -> formula vars f
    _ -> []
