-- | Checking declarations before they are added to the environment.
module MM0.Compiler.Verify (VerifyError(..), verifyMessage, verifyDecl) where

import Control.Exception
import Control.Monad
import Data.Bits
import qualified Data.HashMap.Strict as H
import Data.IORef
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Vector as V
import qualified Data.Vector.Mutable as VM
import MM0.Compiler.AST (Modifier(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Pretty

data VerifyError =
    UsesSorry
  -- | This is an error, but the declaration is added anyway.
  | TooManyVars
  | VerifyError T.Text
  deriving (Show)

instance Exception VerifyError

verifyMessage :: VerifyError -> T.Text
verifyMessage = \case
  UsesSorry -> "Definition or theorem uses `sorry`"
  TooManyVars -> "Maximum number of bound variables exceeded (max " <> showT maxBoundVars <> ")"
  VerifyError msg -> msg

failWith :: T.Text -> IO a
failWith = throwIO . VerifyError

check :: Bool -> T.Text -> IO ()
check b msg = unless b $ failWith msg

verifyDecl :: Env -> Pretty -> Decl -> IO (Either VerifyError ())
verifyDecl env p = try . \case
  TermD t -> verifyTerm env t
  ThmD t -> verifyThm env p t

getSort :: Env -> Atom -> IO Sort
getSort env s = maybe (failWith ("sort " <> s <> " is not in the environment")) return (H.lookup s (eSorts env))

sortHas :: Env -> Atom -> Modifier -> IO Bool
sortHas env s m = S.member m . sMods <$> getSort env s

-- | The sort of an expression, whether it is a bound variable, and the variables in it.
data ExprType = ExprType { _etSort :: !Atom, _etBound :: !Bool, etDeps :: !Deps }

-- | Check the arguments of a declaration, and return the next unused variable.
checkArgs :: Env -> [VarDecl] -> IO (Deps, [ExprType])
checkArgs env = go 1 where
  go bv [] = return (bv, [])
  go bv ((_, ty) : rest) = case ty of
    BoundType s -> do
      strict <- sortHas env s Strict
      check (not strict) "Bound variable declared in a `strict` sort"
      checkVar bv
      fmap (ExprType s True bv :) <$> go (bv * 2) rest
    RegType s ds -> do
      _ <- getSort env s
      check (ds < bv) "A variable depends on a bound variable which has not yet been declared."
      fmap (ExprType s False ds :) <$> go bv rest

checkVar :: Deps -> IO ()
checkVar bv = when (bv >= bit maxBoundVars) $ throwIO TooManyVars

checkDummy :: Env -> IORef (H.HashMap Atom Deps, Deps) -> Atom -> Atom -> IO Deps
checkDummy env ref a s = do
  strict <- sortHas env s Strict
  check (not strict) "Bound variable declared in a `strict` sort"
  free <- sortHas env s Free
  check (not free) "Dummy variable declared in a `free` sort"
  (m, bv) <- readIORef ref
  check (not (H.member a m)) ("Dummy " <> a <> " declared more than once")
  checkVar bv
  bv <$ writeIORef ref (H.insert a bv m, bv * 2)

termNamed :: Env -> Atom -> IO Term
termNamed env t = maybe (failWith ("term " <> t <> " is not in the environment")) return (getTerm env t)

-- | Check an expression in a declaration. Dummy variables are only allowed in definitions.
checkExpr :: Env -> Heap ExprNode -> Maybe (IORef (H.HashMap Atom Deps, Deps)) -> V.Vector ExprType ->
  ExprNode -> IO ExprType
checkExpr env _ dummies types = go where
  go = \case
    ERef i -> return (types V.! i)
    EDummy a s -> case dummies of
      Nothing -> failWith "Dummy variable in a theorem declaration"
      Just ref -> ExprType s True <$> checkDummy env ref a s
    EApp t es -> do
      td <- termNamed env t
      check (length es == length (tArgs td)) "Expression or proof store has structural issues"
      (bvs, deps) <- foldM (arg t) ([], 0) (zip es (snd <$> tArgs td))
      let (s, ds) = tRet td
      return $ ExprType s False (foldl (.|.) deps (selectDeps ds bvs))
  arg t (bvs, deps) (e, ty) = do
    ExprType s bv ds <- go e
    check (s == varSort ty) ("at " <> t <> ": " <> sortError (varSort ty) s)
    case ty of
      BoundType _ -> do
        check bv ("at " <> t <> ": Expected bound variable, got expression")
        return (bvs ++ [ds], deps)
      RegType _ ds2 -> return (bvs, deps .|. foldl (\d b -> d .&. complement b) ds (selectDeps ds2 bvs))

sortError :: Atom -> Atom -> T.Text
sortError s1 s2 = "Expected sort " <> s1 <> ", got " <> s2

-- | Check each element of the heap after the arguments.
checkHeap :: Env -> Maybe (IORef (H.HashMap Atom Deps, Deps)) -> [ExprType] -> Heap ExprNode -> IO (V.Vector ExprType)
checkHeap env dummies args heap = do
  types <- VM.new (V.length heap)
  zipWithM_ (VM.write types) [0 ..] args
  forM_ [length args .. V.length heap - 1] $ \i -> do
    known <- V.unsafeFreeze (VM.take i types)
    checkExpr env heap dummies known (heap V.! i) >>= VM.write types i
  V.unsafeFreeze types

verifyTerm :: Env -> Term -> IO ()
verifyTerm env t = do
  check (case tKind t of
    TermDecl -> S.null (tVis t)
    DefDecl _ -> tVis t `S.isSubsetOf` S.fromList [Local, Abstract]) "invalid visibility"
  (bv, args) <- checkArgs env (tArgs t)
  let (s, ds) = tRet t
  isPure <- sortHas env s Pure
  check (ds < bv) "A variable depends on a bound variable which has not yet been declared."
  check (not isPure) "Term declared in a `pure` sort"
  case tKind t of
    TermDecl -> return ()
    DefDecl Nothing -> throwIO UsesSorry
    DefDecl (Just (Expr heap e)) -> do
      dummies <- Just <$> newIORef (H.empty, bv)
      types <- checkHeap env dummies args heap
      ExprType s' _ deps <- checkExpr env heap dummies types e
      check (s == s') (sortError s' s)
      check (deps .&. complement ds == 0) "Unaccounted dependencies"

-- | What an element of the heap of a proof is.
data Element =
    ExprEl ProofNode ExprType
  | ProofEl ProofNode
  | ConvEl

verifyThm :: Env -> Pretty -> Thm -> IO ()
verifyThm env p t = do
  check (case thKind t of
    Axiom -> S.null (thVis t)
    Theorem _ -> thVis t `S.isSubsetOf` S.singleton Pub) "invalid visibility"
  (bv, args) <- checkArgs env (thArgs t)
  types <- checkHeap env Nothing args (thHeap t)
  forM_ (map snd (thHyps t) ++ [thRet t]) $ \e -> do
    ExprType s _ _ <- checkExpr env (thHeap t) Nothing types e
    provable <- sortHas env s Provable
    check provable "Theorem hypothesis or conclusion not in a `provable` sort"
  case thKind t of
    Axiom -> return ()
    Theorem Nothing -> throwIO UsesSorry
    Theorem (Just pr) -> verifyProof env p t bv args pr

verifyProof :: Env -> Pretty -> Thm -> Deps -> [ExprType] -> Proof -> IO ()
verifyProof env p t bv0 args (MkProof heap hyps hd) = do
  dummies <- newIORef (H.empty, bv0)
  els <- VM.new (V.length heap)
  zipWithM_ (\i ty -> VM.write els i (ExprEl (NRef i) ty)) [0 ..] args
  foundHyps <- newIORef S.empty
  let
    lisp = proofToLisp (fst <$> thHyps t) heapLisp
    heapLisp = heapToLisp (proofToLisp (fst <$> thHyps t)) (argNames (thArgs t)) heap

    expr parent n = node n >>= \case
      ExprEl e ty -> return (e, ty)
      _ -> failWith ("at " <> parent <> ": Expected expression, got proof or conv")
    proof parent n = node n >>= \case
      ProofEl e -> return e
      _ -> failWith (maybe "" (\a -> "at " <> a <> ": ") parent <> "Expected proof, got expr or conv")

    -- | Check that an argument has the right type, for the given number and theorem.
    argument parent thm i ty (ExprType s bv _) = do
      let msg = "at " <> parent <> ": arg " <> showT (i + 1 :: Int) <> ": " <>
            maybe "" (\a -> "(in subproof for " <> a <> ") ") thm
      check (s == varSort ty) (msg <> sortError (varSort ty) s)
      case ty of
        BoundType _ -> check bv (msg <> "Expected bound variable, got expression")
        _ -> return ()

    node = \case
      NRef i -> VM.read els i
      n@(NDummy a s) -> ExprEl n . ExprType s True <$> checkDummy env dummies a s
      n@(NTerm a es) -> do
        td <- termNamed env a
        check (length es == length (tArgs td)) "Expression or proof store has structural issues"
        deps <- forM (zip3 [0 ..] es (snd <$> tArgs td)) $ \(i, e, ty) -> do
          (_, et) <- expr a e
          etDeps et <$ argument a Nothing i ty et
        return $ ExprEl n $ ExprType (fst (tRet td)) False (foldl (.|.) 0 deps)
      NHyp i e -> do
        found <- readIORef foundHyps
        check (S.notMember i found) ("Hypothesis " <> showT i <> " declared multiple times")
        writeIORef foundHyps (S.insert i found)
        return $ ProofEl (unref e)
      NThm a res es -> do
        td <- maybe (failWith ("theorem " <> a <> " is not in the environment")) return (getThm env a)
        let (as, ps) = splitAt (length (thArgs td)) es
            disjoint = "at " <> a <> ": Disjoint variable violation when applying theorem"
        ets <- forM (zip3 [0 ..] as (snd <$> thArgs td)) $ \(i, e, ty) -> do
          (e', et) <- expr a e
          (e', etDeps et, ty) <$ argument a Nothing i ty et
        let disj _ _ [] = return ()
            disj bvs prev ((_, d, ty) : rest) = case ty of
              BoundType _ -> check (all ((== 0) . (.&. d)) prev) disjoint >> disj (bvs ++ [d]) (d : prev) rest
              RegType _ ds -> do
                check (and [testBit ds i || b .&. d == 0 | (i, b) <- zip [0 ..] bvs]) disjoint
                disj bvs (d : prev) rest
        disj [] [] ets
        (res', _) <- expr a res
        unify <- unifier (thHeap td) [e | (e, _, _) <- ets]
        let mismatch i got = do
              let largs = map lisp as
                  (shyps, sret) = instantiate td largs
              msg <- substError p i (List (Atom a : largs)) (lisp got) shyps sret
              failWith ("at " <> a <> ": " <> msg)
        r <- unify (thRet td) res'
        unless r $ mismatch Nothing res'
        forM_ (zip3 [0 ..] ps (snd <$> thHyps td)) $ \(i, e, tgt) -> do
          h <- proof (Just a) e
          ok <- unify tgt h
          unless ok $ mismatch (Just i) h
        return $ ProofEl (unref res)
      NConv tgt c e -> do
        rhs <- proof Nothing e
        conv c (unref tgt) (unref rhs)
        return $ ProofEl (unref tgt)
      _ -> return ConvEl

    -- | Check that a conversion proves that two expressions are equal.
    conv c lhs rhs = case c of
      NRef i | i >= length args -> conv (heap V.! i) lhs rhs
      NRefl e -> unless (same e lhs && same e rhs) $ wrongConv Nothing lhs rhs
      NSym c' -> conv c' rhs lhs
      NCong a cs -> case (headNode lhs, headNode rhs) of
        (NTerm a1 ls, NTerm a2 rs) | a == a1 && a == a2 ->
          forM_ (zip3 cs ls rs) $ \(c', l, r) -> conv c' (unref l) (unref r)
        _ -> wrongConv (Just a) lhs rhs
      NUnfold a es sub c' -> case headNode lhs of
        NTerm a1 ls | a == a1 -> case tKind <$> getTerm env a of
          Just (DefDecl (Just (Expr dheap e))) -> do
            unless (and (zipWith same es ls)) $ wrongConv (Just a) lhs rhs
            unify <- unifier dheap (map unref es)
            ok <- unify e sub
            unless ok $ failWith ("at " <> a <> ": Conv proved the wrong thing")
            conv c' (unref sub) rhs
          _ -> failWith ("at " <> a <> ": Cannot unfold a non-definition")
        _ -> wrongConv (Just a) lhs rhs
      _ -> failWith "Expected conv, got expr or proof"

    wrongConv a lhs rhs = do
      l <- ppFormula p (lisp lhs)
      r <- ppFormula p (lisp rhs)
      failWith $ maybe "" (\a' -> "at " <> a' <> ": ") a <>
        "Conv proved the wrong thing: expected\n" <> l <> "\n  =\n" <> r

    unref = \case
      NRef i | NRef j <- heap V.! i, i /= j -> unref (NRef j)
      n -> n
    headNode n = case unref n of
      NRef i | i >= length args -> heap V.! i
      n' -> n'
    same a b = case (unref a, unref b) of
      (NRef i, NRef j) -> i == j
      (NTerm x xs, NTerm y ys) -> x == y && and (zipWith same xs ys)
      (NDummy x _, NDummy y _) -> x == y
      (NTerm _ _, NRef _) -> structural a b
      (NRef _, NTerm _ _) -> structural a b
      _ -> False
    structural a b = case (headNode a, headNode b) of
      (NTerm x xs, NTerm y ys) -> x == y && and (zipWith same xs ys)
      _ -> False

    -- | Match an expression in a declaration against its instance in the proof.
    unifier eheap eargs = do
      assigned <- newIORef (H.fromList (zip [0 ..] eargs))
      dummy <- newIORef H.empty
      let go e n = case e of
            ERef i -> H.lookup i <$> readIORef assigned >>= \case
              Just n' -> return (same n n')
              Nothing -> do
                ok <- go (eheap V.! i) n
                ok <$ modifyIORef' assigned (H.insert (i :: Int) (unref n))
            EDummy a _ -> H.lookup a <$> readIORef dummy >>= \case
              Just n' -> return (same n n')
              Nothing -> True <$ modifyIORef' dummy (H.insert a (unref n))
            EApp a es -> case headNode n of
              NTerm a' ns | a == a' && length es == length ns ->
                foldM (\ok (e', n') -> if ok then go e' n' else return False) True (zip es ns)
              _ -> return False
      return go

  forM_ [length args .. V.length heap - 1] $ \i -> do
    el <- node (heap V.! i)
    VM.write els i $ case el of
      ExprEl _ ty -> ExprEl (NRef i) ty
      _ -> el
  unify <- unifier (thHeap t) (map NRef [0 .. length args - 1])
  forM_ (zip3 [0 ..] hyps (snd <$> thHyps t)) $ \(i, h, tgt) -> do
    -- hypotheses that are not in the heap have not been checked yet
    case h of
      NRef _ -> return ()
      _ -> void $ node h
    case headNode h of
      NHyp j e | i == j -> do
        ok <- unify tgt e
        check ok ("Hypothesis " <> showT i <> " claims to have different types in the signature and body")
      _ -> failWith ("`hyps[" <> showT i <> "]` does not point to `Hyp(" <> showT i <> ", e)`")
  res <- proof Nothing hd
  ok <- unify (thRet t) res
  check ok "Theorem proved one thing but the signature claims something else"
