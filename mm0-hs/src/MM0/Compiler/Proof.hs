{-# LANGUAGE DeriveGeneric #-}
-- | Converting lisp expressions and proofs to the representation used in the environment.
--
-- Equal subexpressions are identified, and the ones that are used more than once are put in a heap.
module MM0.Compiler.Proof (
  Builder, newBuilder, withContext, addExpr, addHyp, addProofExpr,
  isShared, buildExprs, buildProofs,
  -- * Building proofs from nodes
  Node(..), newNodeBuilder, addNode, addTheorem, addUnfold, isConv, asConv, reuse) where

import Control.Monad
import Control.Monad.IO.Class
import Data.Bits
import qualified Data.HashMap.Strict as H
import Data.Hashable
import Data.IORef
import Data.Foldable (toList)
import qualified Data.Sequence as Q
import Data.Sequence (Seq, (|>))
import qualified Data.Text as T
import qualified Data.Vector as V
import GHC.Generics (Generic)
import System.Mem.StableName
import MM0.Compiler.AST (Modifier(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Monad
import MM0.Compiler.Source

-- | A node of an expression, proof or conversion, where children are identified by number.
data Node =
    Var !Int
  | Dummy !Atom !Atom
  | Term' !Atom [Int]
  | Hyp !Int !Int
  | Thm' !Atom [Int] !Int
  | Conv !Int !Int !Int
  | Refl !Int
  | Sym !Int
  | Cong !Atom [Int]
  | Unfold !Atom [Int] !Int !Int
  deriving (Eq, Generic)

instance Hashable Node

isConvNode :: Node -> Bool
isConvNode = \case
  Refl _ -> True
  Sym _ -> True
  Cong _ _ -> True
  Unfold {} -> True
  _ -> False

data Kind = ExprK | ProofK | ConvK deriving (Eq)

data Entry = Entry {
  eNode :: !Node,
  -- | Is this used more than once?
  eShared :: !Bool,
  eVars :: !Deps }

-- | The result of converting a value, or 'Nothing' while it is being converted.
type Cache = H.HashMap (StableName LispVal) (Maybe Int)

data BState = BState {
  bsIndex :: !(H.HashMap Node Int),
  bsEntries :: !(Seq Entry),
  bsExprs, bsProofs, bsConvs :: !Cache,
  bsHyps :: !(H.HashMap Atom Int),
  bsNextVar :: !Deps }

data Builder = Builder {
  bEnv :: Env,
  bLocal :: LocalContext,
  -- | The declaration that is being converted, which is used for the positions of errors.
  bSpan :: FileSpan,
  bVars :: H.HashMap Atom Int,
  bState :: IORef BState }

newBuilder :: FileSpan -> LocalContext -> [VarDecl] -> Elab Builder
newBuilder fsp lc args = (\b -> b {bLocal = lc, bVars = vars}) <$> newNodeBuilder fsp args where
  vars = H.fromList [(a, i) | (i, (_, Just a, _)) <- zip [0 ..] (toList (lcVarOrder lc))]

-- | A builder where only the arguments of the declaration have been added.
newNodeBuilder :: FileSpan -> [VarDecl] -> Elab Builder
newNodeBuilder fsp args = getEnv >>= \env -> Builder env emptyContext fsp H.empty <$> liftIO (newIORef st) where
  st = BState (H.fromList [(Var i, i) | i <- [0 .. length args - 1]]) entries H.empty H.empty H.empty H.empty next
  (entries, next) = foldl arg (Q.empty, 1) (zip [0 ..] args)
  arg (es, bv) (i, (_, ty)) = case ty of
    BoundType _ -> (es |> Entry (Var i) True bv, bv * 2)
    RegType _ ds -> (es |> Entry (Var i) True ds, bv)

-- | Continue in the current environment, with a different local context.
withContext :: FileSpan -> LocalContext -> Builder -> Elab Builder
withContext fsp lc b = (\env -> b {bEnv = env, bLocal = lc, bSpan = fsp}) <$> getEnv

entry :: Builder -> Int -> Elab Entry
entry b i = liftIO $ (\st -> Q.index (bsEntries st) i) <$> readIORef (bState b)

reuse :: Builder -> Int -> Elab Int
reuse b i = i <$ liftIO (modifyIORef' (bState b) $ \st ->
  st {bsEntries = Q.adjust' (\e -> e {eShared = True}) i (bsEntries st)})

-- | Add a node, or find an equal node.
addNode :: Builder -> Node -> Elab Int
addNode b node = do
  st <- liftIO $ readIORef (bState b)
  case H.lookup node (bsIndex st) of
    Just i -> reuse b i
    Nothing -> do
      let i = Q.length (bsEntries st)
          vars j = eVars (Q.index (bsEntries st) j)
          (deps, next) = case node of
            Var j -> (vars j, bsNextVar st)
            Dummy _ _ -> (bsNextVar st, bsNextVar st * 2)
            Term' _ es -> (foldl (\a j -> a .|. vars j) 0 es, bsNextVar st)
            _ -> (0, bsNextVar st)
      liftIO $ writeIORef (bState b) $! st {
        bsIndex = H.insert node i (bsIndex st),
        bsEntries = bsEntries st |> Entry node False deps,
        bsNextVar = next }
      return i

-- | Convert an expression in a declaration.
addExpr :: Builder -> LispVal -> Elab Int
addExpr b = cached b ExprK (exprNode b)

-- | Add a hypothesis, given its position in the list of hypotheses and its statement.
addHyp :: Builder -> Atom -> Int -> Int -> Elab Int
addHyp b a i e = do
  n <- addNode b (Hyp i e)
  n <$ liftIO (modifyIORef' (bState b) $ \st -> st {bsHyps = H.insert a n (bsHyps st)})

-- | Convert a proof.
addProofExpr :: Builder -> LispVal -> Elab Int
addProofExpr b = addKind b ProofK

addKind :: Builder -> Kind -> LispVal -> Elab Int
addKind b k = cached b k (proofNode b k)

-- | Convert each value at most once.
cached :: Builder -> Kind -> (Maybe FileSpan -> LispVal -> Elab Int) -> LispVal -> Elab Int
cached b k f v = do
  fsp <- liftIO $ fspanOf v
  v' <- liftIO $ unwrap v
  name <- liftIO $ makeStableName $! v'
  cache <- liftIO $ getCache <$> readIORef (bState b)
  let set i = liftIO $ modifyIORef' (bState b) $ \st -> setCache (H.insert name i (getCache st)) st
  case H.lookup name cache of
    Just (Just i) -> reuse b i
    Just Nothing -> throwB b fsp "cyclic proof"
    Nothing -> do
      set Nothing
      i <- f fsp v'
      i <$ set (Just i)
  where
  getCache = case k of ExprK -> bsExprs; ProofK -> bsProofs; ConvK -> bsConvs
  setCache c st = case k of
    ExprK -> st {bsExprs = c}
    ProofK -> st {bsProofs = c}
    ConvK -> st {bsConvs = c}

throwB :: Builder -> Maybe FileSpan -> T.Text -> Elab a
throwB b fsp = throwAt (spanFrom (bSpan b) fsp)

variableNode :: Builder -> Maybe FileSpan -> Atom -> Elab Node
variableNode b fsp a = case H.lookup a (bVars b) of
  Just i -> return (Var i)
  Nothing -> case H.lookup a (lcVars (bLocal b)) of
    Just (LocalVar True (InferBound s _))
      | hasMod (bEnv b) s Strict || hasMod (bEnv b) s Free ->
        throwB b fsp ("dummy variable {" <> a <> ": " <> s <> "} not permitted for sort")
      | otherwise -> return (Dummy a s)
    _ -> throwB b fsp ("variable '" <> a <> "' not found")

unassigned :: Builder -> Maybe FileSpan -> LispVal -> InferTarget -> Elab a
unassigned b fsp v tgt = display v >>= \s -> throwB b fsp (s <> ": " <> displayTarget tgt)

usesSorry :: Builder -> Maybe FileSpan -> Elab a
usesSorry b fsp = throwE $ warnAt (spanFrom (bSpan b) fsp) "proof uses sorry"

badExpr :: Builder -> Maybe FileSpan -> LispVal -> Elab a
badExpr b fsp v = display v >>= \s -> throwB b fsp ("bad expression " <> s)

exprNode :: Builder -> Maybe FileSpan -> LispVal -> Elab Int
exprNode b fsp v = case v of
  Atom ":sorry" -> usesSorry b fsp
  Atom a -> variableNode b fsp a >>= addNode b
  MVar _ tgt -> unassigned b fsp v tgt
  _ -> liftIO (elements v) >>= \case
    ([], _) -> badExpr b fsp v
    (hd : es, r) -> do
      a <- expectAtom (bSpan b) hd
      case getTerm (bEnv b) a of
        Nothing -> throwOn (bSpan b) hd ("term '" <> a <> "' not declared")
        Just _ -> do
          ns <- mapM (addExpr b) es
          nil <- liftIO $ isNil r
          unless nil $ badExpr b fsp v
          addNode b (Term' a ns)

proofNode :: Builder -> Kind -> Maybe FileSpan -> LispVal -> Elab Int
proofNode b kind fsp v = case v of
  Atom ":sorry" -> usesSorry b fsp
  Atom a -> case kind of
    ExprK -> variableNode b fsp a >>= addNode b
    ConvK -> variableNode b fsp a >>= addNode b >>= addNode b . Refl
    ProofK -> case H.lookup a (lcProofs (bLocal b)) of
      Nothing -> throwB b fsp ("hypothesis '" <> a <> "' not found")
      Just (_, p) -> do
        hyp <- liftIO $ (\st -> H.lookup a (bsHyps st)) <$> readIORef (bState b)
        case (hyp, p) of
          (Just i, Atom a') | a == a' -> reuse b i
          _ -> addKind b ProofK p
  MVar _ tgt -> unassigned b fsp v tgt
  Goal ty -> display ty >>= \s -> throwB b fsp ("|- " <> s)
  _ -> liftIO (elements v) >>= \case
    ([], _) -> badExpr b fsp v
    (hd : es, r) -> do
      a <- expectAtom (bSpan b) hd
      nil <- liftIO $ isNil r
      let format msg = display v >>= \s -> throwB b fsp ("incorrect " <> msg <> " " <> s)
      case (a, es) of
        _ | Just d <- H.lookup a (eDecls (bEnv b)) -> case d of
          TermD _ -> do
            ns <- mapM (addKind b ExprK) es
            convs <- mapM (isConv b) ns
            if or convs then Cong a <$> mapM (asConv b) ns >>= addNode b
              else addNode b (Term' a ns)
          ThmD t -> theoremNode b fsp v hd t es
        (":conv", [tgt, c, p]) | nil -> do
          tgt' <- addKind b ExprK tgt
          c' <- addKind b ConvK c >>= asConv b
          p' <- addKind b ProofK p
          addNode b (Conv tgt' c' p')
        (":conv", _) -> format ":conv format"
        (":sym", [c]) | nil -> addKind b ConvK c >>= asConv b >>= addNode b . Sym
        (":sym", _) -> format ":sym format"
        (":unfold", [t, xs, c]) | nil -> unfoldNode b t xs c
        (":unfold", [t, xs, _, c]) | nil -> unfoldNode b t xs c
        (":unfold", _) -> format ":unfold format"
        _ -> throwOn (bSpan b) hd ("term/theorem '" <> a <> "' not declared")

isConv :: Builder -> Int -> Elab Bool
isConv b i = isConvNode . eNode <$> entry b i

asConv :: Builder -> Int -> Elab Int
asConv b i = isConv b i >>= \c -> if c then return i else addNode b (Refl i)

unfoldNode :: Builder -> LispVal -> LispVal -> LispVal -> Elab Int
unfoldNode b t xs c = do
  a <- liftIO (asAtom t) >>= \case
    Just a | Just _ <- getTerm (bEnv b) a -> return a
    _ -> throwOn (bSpan b) t "expected a term"
  ns <- liftIO (fst <$> elements xs) >>= mapM (addKind b ExprK)
  addKind b ConvK c >>= asConv b >>= addUnfold b a ns

-- | Unfold a term with the given arguments, given a conversion from the result.
addUnfold :: Builder -> Atom -> [Int] -> Int -> Elab Int
addUnfold b a ns c = do
  mapM_ (reuse b) ns
  _ <- addNode b (Term' a ns)
  side <- convSide b False c
  addNode b (Unfold a ns side c)

-- | The left or right hand side of a conversion.
convSide :: Builder -> Bool -> Int -> Elab Int
convSide b right i = (eNode <$> entry b i) >>= \case
  Refl e -> reuse b e
  Sym c -> convSide b (not right) c
  Cong t cs -> mapM (convSide b right) cs >>= addNode b . Term' t
  Unfold t es _ c | right -> convSide b True c
                  | otherwise -> addNode b (Term' t es)
  _ -> return i

theoremNode :: Builder -> Maybe FileSpan -> LispVal -> LispVal -> Thm -> [LispVal] -> Elab Int
theoremNode b fsp v hd t es = do
  let nargs = length (thArgs t)
  ns <- zipWithM (\i -> addKind b (if i < nargs then ExprK else ProofK)) [0 ..] es
  when (length ns /= nargs + length (thHyps t)) $
    display v >>= \s -> throwB b fsp ("incorrect number of theorem arguments: " <> s)
  vars <- mapM (fmap eVars . entry b) (take nargs ns)
  -- The pairs of arguments that must not have variables in common
  let disjoint = go [] (zip [0 ..] (snd <$> thArgs t)) where
        go _ [] = []
        go bvs ((i, ty) : rest) = case ty of
          BoundType _ -> [(j, i) | j <- [0 .. i - 1]] ++ go (bvs ++ [i]) rest
          RegType _ ds -> [(j, i) | (k, j) <- zip [0 ..] bvs, not (testBit ds k)] ++ go bvs rest
      bad = [(i, j) | (i, j) <- disjoint, (vars !! i) .&. (vars !! j) /= 0]
  unless (null bad) $ do
    msgs <- forM bad $ \(i, j) -> do
      ei <- pretty (es !! i)
      ej <- pretty (es !! j)
      let arg k = maybe "_" id (fst (thArgs t !! k))
      return $ "\n  (" <> arg i <> ", " <> arg j <> ") -> (" <> ei <> ", " <> ej <> ")"
    throwOn (bSpan b) hd ("disjoint variable violation at " <> thName t <> T.concat msgs)
  addTheorem b t ns

-- | Apply a theorem to arguments and subproofs.
addTheorem :: Builder -> Thm -> [Int] -> Elab Int
addTheorem b t ns = do
  rhs <- substNode b (take (length (thArgs t)) ns) (thHeap t) (thRet t)
  addNode b (Thm' (thName t) ns rhs)

-- | Substitute into the conclusion of a theorem.
substNode :: Builder -> [Int] -> Heap ExprNode -> ExprNode -> Elab Int
substNode b args heap e0 = do
  cache <- liftIO $ newIORef (H.fromList (zip [0 ..] args))
  let go = \case
        ERef i -> H.lookup i <$> liftIO (readIORef cache) >>= \case
          Just n -> reuse b n
          Nothing -> do
            n <- go (heap V.! i)
            n <$ liftIO (modifyIORef' cache (H.insert i n))
        EApp t es -> mapM go es >>= addNode b . Term' t
        EDummy a s -> addNode b (Dummy a s)
  go e0

-- * Extracting the results

isShared :: Builder -> Int -> Elab Bool
isShared b i = eShared <$> entry b i

-- | Get the heap, and a function that finds the node with a given number.
build :: (Node -> (Int -> a) -> a) -> (Int -> a) -> Builder -> Elab (Heap a, Int -> a)
build conv ref b = do
  es <- liftIO $ V.fromList . toList . bsEntries <$> readIORef (bState b)
  let heapIndex = V.prescanl (\n e -> if eShared e then n + 1 else n) (0 :: Int) es
      nodes = V.map (\e -> conv (eNode e) child) es
      child i = if eShared (es V.! i) then ref (heapIndex V.! i) else nodes V.! i
      heap = V.map snd (V.filter (eShared . fst) (V.zip es nodes))
  return (heap, child)

buildExprs :: Builder -> Elab (Heap ExprNode, Int -> ExprNode)
buildExprs = build conv ERef where
  conv n f = case n of
    Var i -> ERef i
    Dummy a s -> EDummy a s
    Term' t es -> EApp t (map f es)
    _ -> error "expression contains a proof"

buildProofs :: Builder -> Elab (Heap ProofNode, Int -> ProofNode)
buildProofs = build conv NRef where
  conv n f = case n of
    Var i -> NRef i
    Dummy a s -> NDummy a s
    Term' t es -> NTerm t (map f es)
    Hyp i e -> NHyp i (f e)
    Thm' t es r -> NThm t (f r) (map f es)
    Conv t c p -> NConv (f t) (f c) (f p)
    Refl e -> NRefl (f e)
    Sym c -> NSym (f c)
    Cong t cs -> NCong t (map f cs)
    Unfold t es e c -> NUnfold t (map f es) (f e) (f c)
