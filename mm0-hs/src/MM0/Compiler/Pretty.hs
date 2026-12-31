-- | Pretty printing of expressions and proofs, using the notations in the environment.
module MM0.Compiler.Pretty (Pretty, newPretty, ppText, ppFormula, exprNoDelim, exprDelim, unifyError, substError) where

import Control.Monad
import qualified Data.HashMap.Strict as H
import Data.List (unsnoc)
import qualified Data.Text as T
import qualified Data.Set as S
import MM0.Compiler.AST (Prec(..))
import MM0.Compiler.Doc
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.MathParser (appPrec)
import MM0.Compiler.Print
import MM0.Compiler.Source

-- | A document, and how it behaves when it is next to other tokens.
data Pp = Pp {
  -- | Can this be written without a space on the left, or on the right?
  ppLeft, ppRight :: !Bool,
  -- | Is it a single token?
  ppSmall :: !Bool,
  ppDoc :: Doc }

data Pretty = Pretty { pEnv :: Env, pSource :: Source }

newPretty :: Env -> Source -> Pretty
newPretty = Pretty

-- | Pretty print a value to 80 columns.
ppText :: Pretty -> LispVal -> IO T.Text
ppText p e = render 80 . ppDoc . snd <$> ppExpr p e

token :: Pretty -> T.Text -> Pp
token p tk = Pp (T.head tk `S.member` peDelimsR pe) (T.last tk `S.member` peDelimsL pe) True (text tk)
  where pe = eParser (pEnv p)

word :: T.Text -> Pp
word = Pp False False True . text

appendWith :: Doc -> Pp -> Pp -> Pp
appendWith sp a b = Pp (ppLeft a) (ppRight b) False (ppDoc a <> sp <> ppDoc b)

append :: Pp -> Pp -> Pp
append a b = appendWith (if ppRight a || ppLeft b then softline_ else softline) a b

mapDoc :: (Doc -> Doc) -> Pp -> Pp
mapDoc f p = p {ppDoc = f (ppDoc p)}

isSmall :: LispVal -> IO Bool
isSmall v = unwrap v >>= \case
  List es -> return (null es)
  DottedList _ _ -> return False
  AtomMap _ -> return False
  Goal _ -> return False
  _ -> return True

exprParen :: Pretty -> Prec -> LispVal -> IO Pp
exprParen p q e = do
  (q', doc) <- ppExpr p e
  return $ if q > q' then token p "(" `append` doc `append` token p ")" else doc

-- | Add arguments to a function. After the first large argument, every argument is on its own line.
app :: Pp -> [Pp] -> Pp
app hd [] = hd
app hd (e : es)
  | ppSmall e = app (appendWith softline hd e) es
  | otherwise = foldl (appendWith line) hd (e : es)

lit :: Pretty -> [LispVal] -> Literal -> IO Pp
lit p args = \case
  VarLit i q -> exprParen p q (args !! i)
  ConstLit tk -> return (token p tk)

appendLit :: Pretty -> [LispVal] -> Pp -> Literal -> IO Pp
appendLit p args doc l = do
  doc2 <- lit p args l
  let punct = case l of ConstLit tk -> tk `elem` [",", ";", ".", ":"]; _ -> False
  return $ appendWith (if punct && (ppRight doc || ppLeft doc2) then softline_ else softline) doc doc2

appendGroups :: Pretty -> [LispVal] -> Pp -> [Literal] -> IO Pp
appendGroups p args = foldM (\doc l -> append doc . mapDoc group <$> lit p args l)

-- | Display an infix operator, collecting nested applications on the associative side.
infixl', infixr' :: Pretty -> Atom -> [Literal] -> [LispVal] -> IO (Maybe Pp)
infixl' p t lits args = case lits of
  VarLit i q : op : rest -> do
    l <- getTermArgs p (args !! i) >>= \case
      Just (t', args') | t == t' -> infixl' p t lits args'
      _ -> return Nothing
    l' <- maybe (mapDoc group <$> exprParen p q (args !! i)) return l
    doc <- appendLit p args l' op
    Just <$> case unsnoc rest of
      Nothing -> return doc
      Just (most, end) -> do
        doc' <- appendGroups p args doc most
        appendWith line doc' . mapDoc group <$> lit p args end
  _ -> return Nothing
infixr' p t lits args = case lits of
  l : op : rest | Just (most, VarLit i q) <- unsnoc rest -> do
    doc <- lit p args l
    doc' <- appendLit p args doc op
    doc'' <- appendGroups p args doc' most
    r <- getTermArgs p (args !! i) >>= \case
      Just (t', args') | t == t' -> infixr' p t lits args'
      _ -> return Nothing
    Just . appendWith line doc'' <$> maybe (mapDoc group <$> exprParen p q (args !! i)) return r
  _ -> return Nothing

-- | Match an application of a term to the right number of arguments.
getTermArgs :: Pretty -> LispVal -> IO (Maybe (Atom, [LispVal]))
getTermArgs p e = asList e >>= \case
  Just (hd : args) -> asAtom hd >>= \case
    Just a | Just t <- getTerm (pEnv p) a, length args == length (tArgs t) -> return $ Just (a, args)
    _ -> return Nothing
  _ -> return Nothing

ppExpr :: Pretty -> LispVal -> IO (Prec, Pp)
ppExpr p e = getTermArgs p e >>= \case
  Nothing -> other
  Just (t, args) -> case H.lookup t (peDeclNota pe) of
    Just (True, _) | arg : _ <- args -> ppExpr p arg
    Just (_, (tk, infx) : _) -> do
      let prec = maybe PrecMax snd (H.lookup tk (peConsts pe))
      if infx then case H.lookup tk (peInfixes pe) of
          Just info -> do
            doc <- (if niRassoc info == Just True then infixr' else infixl') p t (niLits info) args
            maybe other (return . (prec, ) . mapDoc (group . nest 2)) doc
          Nothing -> other
        else do
          docs <- mapM (lit p args) (maybe [] niLits (H.lookup tk (pePrefixes pe)))
          return (prec, foldl append (token p tk) docs)
    _ | null args -> return (PrecMax, word t)
      | otherwise -> do
        docs <- mapM (exprParen p PrecMax) args
        return (appPrec, mapDoc (group . nest 2) (app (word t) docs))
  where
  pe = eParser (pEnv p)
  other = do
    small <- isSmall e
    doc <- ppLisp p e
    return (PrecMax, Pp False False small doc)

ppLisp :: Pretty -> LispVal -> IO Doc
ppLisp p e = unwrap e >>= \case
  List _ -> list
  DottedList _ _ -> list
  _ -> text <$> printLisp (pSource p) e
  where
  list = elements e >>= \case
    ([], r) -> isNil r >>= \case
      True -> return (text "()")
      False -> ppLisp p r
    (hd : es, r) -> do
      thm <- (>>= getThm (pEnv p)) <$> asAtom hd
      (doc, rest) <- case thm of
        Just t | n <- length (thArgs t), length es >= n -> do
          let (args, rest) = splitAt n es
          docs <- zipWithM (\(_, ty) arg -> case ty of
            BoundType _ -> (True, ) <$> ppLisp p arg
            RegType _ _ -> (,) <$> isSmall arg <*> (ppDoc <$> exprParen p PrecMax arg)) (thArgs t) args
          return (group (appDoc (text (thName t)) docs), rest)
        _ -> (, es) <$> ppLisp p hd
      docs <- mapM (ppLisp p) rest
      nil <- isNil r
      end <- if nil then return mempty else ((text " ." <> line) <>) <$> ppLisp p r
      return $ group $ nest 2 $
        text "(" <> foldl (\a b -> a <> (line <> b)) doc docs <> end <> text ")"
  appDoc hd [] = hd
  appDoc hd ((small, d) : ds)
    | small = appDoc (hd <> (softline <> d)) ds
    | otherwise = foldl (\a (_, b) -> a <> (line <> b)) hd ((small, d) : ds)

exprNoDelim :: Pretty -> LispVal -> IO Doc
exprNoDelim p e = ppDoc <$> exprParen p (Prec 0) e

-- | An expression as it would be written in a formula, with dollar signs.
exprDelim :: Pretty -> LispVal -> IO Doc
exprDelim p e = (\d -> group (text "$ " <> ungroup d <> text " $")) <$> exprNoDelim p e

ppFormula :: Pretty -> LispVal -> IO T.Text
ppFormula p e = render 80 <$> exprDelim p e

unifyError :: Pretty -> LispVal -> LispVal -> IO T.Text
unifyError p e1 e2 = do
  d1 <- exprNoDelim p e1
  d2 <- exprNoDelim p e2
  return $ render 80 $ group $
    text "failed to unify:" <> line <> d1 <> nest 2 (line <> text "=?=") <> line <> d2

-- | The error when a theorem application or subproof does not prove what it should.
substError :: Pretty -> Maybe Int -> LispVal -> LispVal -> [LispVal] -> LispVal -> IO T.Text
substError p i thm proved hyps ret = do
  proved' <- exprDelim p proved
  hyps' <- mapM (exprDelim p) hyps
  ret' <- exprDelim p ret
  thm' <- exprNoDelim p thm
  let (msg, e1, e2) = case i of
        Just n -> (text ("Subproof " <> showT (n + 1) <> " of"), proved', hyps' !! n)
        Nothing -> (text "Theorem application", ret', proved')
      section m e = nest 2 (text m <> line <> e)
      statement = group (group thm' <> text ":" <> line <>
        mconcat [h <> text " >" <> line | h <- hyps'] <> ret')
  return $ render 80 $
    nest 2 (msg <> line <> statement) <> line <>
    section "proved" e1 <> line <> section "but was supposed to prove" e2
