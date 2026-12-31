-- | Displaying declarations in the same format as they are written in a file.
module MM0.Compiler.Signature (showSort, showBinder, showVar, showDecl, showDeclType) where

import Data.List.NonEmpty (NonEmpty(..), groupWith)
import qualified Data.List.NonEmpty as NE
import Data.Maybe
import qualified Data.Text as T
import qualified Data.Vector as V
import MM0.Compiler.AST (Binder(..), LocalKind(..), Name(..), isBoundLocal, showModifiers, typeSpan)
import MM0.Compiler.Doc
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Pretty
import MM0.Compiler.Source

showSort :: Sort -> T.Text
showSort s = showModifiers (sMods s) <> "sort " <> sName s <> ";"

-- | A binder that was written in a file, without its parentheses if it is not a bound variable.
showBinder :: Source -> Binder -> T.Text
showBinder src b = if isBoundLocal (bKind b) then "{" <> s <> "}" else s where
  s = (if bKind b == LDummy then "." else "") <> maybe "_" nText (bLocal b) <>
    maybe "" ((": " <>) . sliceText src . typeSpan) (bType b)

-- | The type of a variable in a declaration with the given arguments.
showVar :: [VarDecl] -> Atom -> Maybe T.Text
showVar args a = listToMaybe [render maxBound (binderGroup args (v :| [])) | v@(Just a', _) <- args, a == a']

-- | Display variables that have the same type.
binderGroup :: [VarDecl] -> NonEmpty VarDecl -> Doc
binderGroup args vs = case snd (NE.head vs) of
  BoundType s -> text ("{" <> names <> ": " <> s <> "}")
  RegType s ds -> text ("(" <> names <> ": " <> dependentType args s ds <> ")")
  where names = T.unwords (map (fromMaybe "_" . fst) (NE.toList vs))

dependentType :: [VarDecl] -> Atom -> Deps -> T.Text
dependentType args s ds = T.unwords (s : selectDeps ds [fromMaybe "_" a | (a, BoundType _) <- args])

binders :: [VarDecl] -> Doc
binders args = mconcat [softline <> binderGroup args g | g <- groupWith snd args]

-- | The type of a term, or the statement of a theorem.
declType :: Pretty -> Decl -> IO Doc
declType p = \case
  TermD t -> return $ text (uncurry (dependentType (tArgs t)) (tRet t))
  ThmD t -> do
    let heap = heapToLisp exprToLisp (argNames (thArgs t)) (thHeap t) :: V.Vector LispVal
        formula = exprDelim p . exprToLisp heap
    hyps <- mapM (formula . snd) (thHyps t)
    ret <- formula (thRet t)
    return $ group (mconcat [h <> text " >" <> line | h <- hyps] <> ret)

showDecl :: Pretty -> Decl -> IO T.Text
showDecl p d = do
  ty <- declType p d
  val <- case d of
    TermD Term {tArgs = args, tKind = DefDecl (Just e)} ->
      (\e' -> text " =" <> line <> e') <$> exprDelim p (defToLisp args e)
    _ -> return mempty
  return $ render 80 $ group $ text (keyword <> " " <> name) <>
    nest 2 (binders args' <> text ":" <> sep <> ty <> val <> text ";")
  where
  (keyword, name, args', sep) = case d of
    TermD t -> (case tKind t of
      TermDecl -> "term"
      DefDecl _ -> showModifiers (tVis t) <> "def", tName t, tArgs t, text " ")
    ThmD t -> (case thKind t of
      Axiom -> "axiom"
      Theorem _ -> showModifiers (thVis t) <> "theorem", thName t, thArgs t, line)

-- | The type of a declaration on one line, with the arguments if it is a term.
showDeclType :: Pretty -> Decl -> IO T.Text
showDeclType p d = render maxBound . (args <>) <$> declType p d where
  args = case d of
    TermD t | not (null (tArgs t)) -> binders (tArgs t) <> text ": "
    _ -> mempty
