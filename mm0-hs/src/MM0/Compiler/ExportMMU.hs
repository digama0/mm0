-- | Writing an environment as a proof file in text format.
module MM0.Compiler.ExportMMU (exportMMU) where

import Control.Monad
import Control.Monad.State.Strict
import Data.Bits
import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Lazy as BL
import Data.Char (isDigit)
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as M
import Data.List (intersperse)
import Data.Maybe
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import qualified Data.Vector as V
import MM0.Compiler.AST (Modifier(..), showModifiers)
import MM0.Compiler.Env
import MM0.Compiler.Lisp

name :: Atom -> BB.Builder
name = T.encodeUtf8Builder

sepBy :: BB.Builder -> [BB.Builder] -> BB.Builder
sepBy s = mconcat . intersperse s

list :: [BB.Builder] -> BB.Builder
list es = "(" <> sepBy " " es <> ")"

exportMMU :: Env -> BL.ByteString
exportMMU env = BB.toLazyByteString $ foldMap write (toList (eStmts env)) where
  write = \case
    SortS s -> "(sort " <> name s <> foldMap ((" " <>) . name . T.strip . showModifiers . S.singleton)
      (S.toList (sMods (eSorts env H.! s))) <> ")\n\n"
    DeclS a -> (case eDecls env H.! a of TermD t -> writeTerm t; ThmD t -> writeThm env t) <> ")\n\n"
    GlobalS _ -> mempty
    OutputS _ -> "(output string)\n\n"

writeTerm :: Term -> BB.Builder
writeTerm t = mconcat [
  "(", if tVis t == S.singleton Local then "local " else "", case tKind t of TermDecl -> "term"; _ -> "def",
  " ", name (tName t), " ", bis, " (", name (fst (tRet t)), " ", deps bvs (snd (tRet t)), ")",
  case tKind t of
    DefDecl (Just (Expr heap e)) ->
      let (e', ds) = runState (writeHeap (tArgs t) heap >>= \es -> writeExpr es e) M.empty
      in "\n" <> dummies ds <> "\n" <> e'
    _ -> mempty]
  where (bis, bvs) = binders (tArgs t)

deps :: [Maybe Atom] -> Deps -> BB.Builder
deps bvs ds = list [maybe (error "you can only depend on variables with names") name a |
  (i, a) <- zip [0 ..] bvs, testBit ds i]

-- | Write the arguments of a declaration, and get the bound variables.
binders :: [VarDecl] -> (BB.Builder, [Maybe Atom])
binders args = (list (map binder args), bvs) where
  bvs = [a | (a, BoundType _) <- args]
  binder (a, ty) = "(" <> maybe "_" name a <> " " <> name (varSort ty) <> (case ty of
    BoundType _ -> ""
    RegType _ ds -> " " <> deps bvs ds) <> ")"

-- * Expressions

type Dummies = M.Map Atom Atom

dummies :: Dummies -> BB.Builder
dummies ds = list ["(" <> name a <> " " <> name s <> ")" | (a, s) <- M.toList ds]

type WriteExpr = State Dummies

writeExpr :: V.Vector BB.Builder -> ExprNode -> WriteExpr BB.Builder
writeExpr heap = \case
  ERef i -> return (heap V.! i)
  EDummy a s -> name a <$ modify' (M.insert a s)
  EApp t es -> list . (name t :) <$> mapM (writeExpr heap) es

writeHeap :: [VarDecl] -> Heap ExprNode -> WriteExpr (V.Vector BB.Builder)
writeHeap args = foldM (\es e -> V.snoc es <$> writeExpr es e) (V.fromList (map argName args)) . V.drop (length args)

argName :: VarDecl -> BB.Builder
argName = maybe mempty name . fst

-- * Theorems

writeThm :: Env -> Thm -> BB.Builder
writeThm env t = "(" <> kind <> " " <> name (thName t) <> " " <> fst (binders (thArgs t)) <> hyps <>
    "\n  " <> ret <> proof where
  isAxiom = case thKind t of Axiom -> True; _ -> False
  kind | isAxiom = "axiom"
       | thVis t == S.singleton Pub = "theorem"
       | otherwise = "local theorem"
  ((heap, hs, ret), ds) = flip runState M.empty $ do
    es <- writeHeap (thArgs t) (thHeap t)
    (es,,) <$> mapM (mapM (writeExpr es)) (thHyps t) <*> writeExpr es (thRet t)
  hyps | null hs = " ()"
       | otherwise = "\n  (" <> sepBy "\n   " (map hyp hs) <> ")"
  hyp (h, e) = if isAxiom then e else "(" <> maybe "_" name h <> " " <> e <> ")"
  proof = case thKind t of
    Axiom -> mempty
    Theorem Nothing -> error ("proof " ++ T.unpack (thName t) ++ " missing")
    Theorem (Just p) ->
      let (p', ds') = runState (writeProofs env t (V.take (length (thArgs t)) heap) firstLet p) ds
      in "\n" <> dummies ds' <> "\n" <> p'
  -- The names of the subproofs are different from the names of the hypotheses and variables
  firstLet = maximum $ 1 : [read (T.unpack n) + 1 :: Integer |
    a <- mapMaybe fst (thArgs t) ++ mapMaybe fst (thHyps t) ++ M.keys ds,
    Just n <- [T.stripPrefix "H" a], not (T.null n), T.all isDigit n]

-- | Some text, with the lines that follow it and their indentation.
data Block = Block BB.Builder [(Int, BB.Builder)]

instance Semigroup Block where
  Block a ls <> Block b ls' = case ls of
    [] -> Block (a <> b) ls'
    _ -> let (n, l) = last ls in Block a (init ls ++ [(n, l <> b)] ++ ls')

instance Monoid Block where
  mempty = Block mempty []

text :: BB.Builder -> Block
text s = Block s []

-- | Put text on a new line, and indent it.
indented :: Block -> Block
indented (Block a ls) = Block mempty ((1, a) : [(n + 1, l) | (n, l) <- ls])

renderBlock :: Block -> BB.Builder
renderBlock (Block a ls) = a <> foldMap (\(n, l) -> "\n" <> BB.stringUtf8 (replicate (2 * n) ' ') <> l) ls

-- | Write a proof. The parts that are used more than once are written first, with @:let@.
writeProofs :: Env -> Thm -> V.Vector BB.Builder -> Integer -> Proof -> WriteExpr BB.Builder
writeProofs env t args firstLet (MkProof heap _ p) = do
  (es, lets, _) <- foldM addHeap (V.map text args, [], firstLet) (V.drop (V.length args) heap)
  p' <- writeProof env t heap es p
  return $ mconcat (reverse lets) <> renderBlock p' <> foldMap (const ")") lets
  where
  addHeap (es, lets, n) e = do
    e' <- writeProof env t heap es e
    let h = "H" <> BB.integerDec n
    return $ if isProof e
      then (V.snoc es (text h), "(:let " <> h <> " " <> renderBlock e' <> "\n" : lets, n + 1)
      else (V.snoc es e', lets, n)
  isProof = \case NThm {} -> True; NConv {} -> True; _ -> False

writeProof :: Env -> Thm -> Heap ProofNode -> V.Vector Block -> ProofNode -> WriteExpr Block
writeProof env t heap es = go where
  go = \case
    NRef i -> return (es V.! i)
    NDummy a s -> text (name a) <$ modify' (M.insert a s)
    NHyp i _ -> return $ text $ maybe (error "a nameless hyp can't be referred to") name (fst (thHyps t !! i))
    NTerm f as -> parens . (text (name f) <>) . foldMap (text " " <>) <$> mapM go as
    NThm f _ as -> do
      let nargs = maybe 0 (length . thArgs) (getThm env f)
      (as', ps) <- splitAt nargs <$> mapM go as
      return $ parens (text (name f <> " ") <> blocks as' <> foldMap indented ps)
    NConv e c p -> do
      e' <- go e
      c' <- go c
      p' <- go p
      return $ parens (text ":conv " <> e' <> indented c' <> indented p')
    NRefl e -> go e
    NSym c -> parens . (text ":sym " <>) <$> go c
    NCong f cs -> parens . (text (name f) <>) . foldMap indented <$> mapM go cs
    NUnfold f as e c -> do
      as' <- mapM go as
      ds <- mapM go (M.elems (unfoldedDummies f e))
      c' <- go c
      return $ parens (text (":unfold " <> name f <> " ") <> blocks as' <> text " " <> blocks ds <> indented c')
  parens b = text "(" <> b <> text ")"
  blocks bs = parens (mconcat (intersperse (text " ") bs))
  unfoldedDummies f e = case tKind <$> getTerm env f of
    Just (DefDecl (Just e')) -> dummyValues e' heap e
    _ -> M.empty

-- | Find the values of the dummy variables in an unfolded definition.
dummyValues :: Expr -> Heap ProofNode -> ProofNode -> M.Map Atom ProofNode
dummyValues (Expr heap e0) pheap p0 = fst (execState (go e0 p0) (M.empty, IS.empty)) where
  go e p = case e of
    ERef i -> do
      checked <- gets (IS.member i . snd)
      unless checked $ modify' (fmap (IS.insert i)) >> go (heap V.! i) p
    EDummy a _ -> modify' $ \(m, s) -> (M.insert a p m, s)
    EApp _ es -> case deref p of
      NTerm _ ps -> zipWithM_ go es ps
      _ -> error "unfolded expression does not match the definition"
  deref = \case NRef i -> deref (pheap V.! i); p -> p
