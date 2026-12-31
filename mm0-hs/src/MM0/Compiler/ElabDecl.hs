-- | Elaborating term, definition, axiom and theorem statements.
module MM0.Compiler.ElabDecl (elabDecl) where

import Control.Monad
import Control.Monad.IO.Class
import Control.Monad.Reader (asks)
import Data.Bits
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import Data.IORef
import Data.List (sort)
import qualified Data.Map.Strict as M
import Data.Maybe
import qualified Data.Sequence as Q
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.AST hiding (Annot, Decl)
import qualified MM0.Compiler.AST as A
import MM0.Compiler.AddDecl
import MM0.Compiler.Env hiding (Decl, Sort, Literal)
import MM0.Compiler.Eval
import MM0.Compiler.Lisp hiding (Do)
import MM0.Compiler.LispParser
import MM0.Compiler.LocalContext
import MM0.Compiler.Monad
import MM0.Compiler.Proof
import MM0.Compiler.Source

data ElabBinder = VarBinder (Maybe Atom) LocalVar | HypBinder (Maybe Atom) LispVal

-- | Report an error, and remember that the declaration cannot be added.
type Report = Diagnostic -> Elab ()

elabDecl :: Span -> A.Decl -> Maybe T.Text -> Elab ()
elabDecl full d doc = do
  mm0 <- asks cMM0Mode
  failed <- liftIO $ newIORef False
  let
    sp = nSpan (dName d)
    failWith e = liftIO (writeIORef failed True) >> report e
    unlessFailed m = liftIO (readIORef failed) >>= \b -> unless b m
    public = not mm0 && case dKind d of
      DKDef -> S.disjoint (dMods d) (S.fromList [Local, Abstract])
      DKTheorem -> S.member Pub (dMods d)
      _ -> True
  unless (S.null (dMods d)) $ warnMM0 sp "decl modifiers not allowed"
  setRef cLocal emptyContext
  hyps <- catMaybes <$> mapM (addBinder failWith public) (dBinders d)
  when (nText (dName d) == "_") $ warnMM0 sp "declaration name required"
  if dKind d `elem` [DKTerm, DKDef]
    then elabTermDecl mm0 full d doc public failWith unlessFailed hyps
    else elabThmDecl mm0 full d doc public failWith unlessFailed hyps
  setRef cLocal emptyContext

-- * Binders

-- | Elaborate a binder. Variables are added to the context, and hypotheses are returned.
addBinder :: Report -> Bool -> Binder -> Elab (Maybe (Binder, Maybe Atom, LispVal))
addBinder failWith public bi = tryE (elabBinder failWith public bi) >>= \case
  Left e -> Nothing <$ failWith e
  Right (HypBinder a e) -> return $ Just (bi, a, e)
  Right (VarBinder a v) -> do
    let sp = binderSpan bi
    env <- getEnv
    case lvType v of
      InferBound s _
        | hasMod env s Strict -> failWith $ errorAt sp (strictSort s)
        | lvDummy v && hasMod env s Free ->
          failWith $ errorAt sp ("free sort '" <> s <> "' does not admit dummy variables")
      _ -> return ()
    twice <- pushVar sp a v
    when twice $ failWith $ errorAt sp "variable occurs twice in binder list"
    return Nothing

strictSort :: Atom -> T.Text
strictSort s = "strict sort '" <> s <> "' does not admit bound variables"

elabBinder :: Report -> Bool -> Binder -> Elab ElabBinder
elabBinder failWith public bi = case bType bi of
  Nothing -> do
    let sp = binderSpan bi
        dummy = bKind bi == LDummy
    warnMM0 sp "variable missing sort"
    fsp <- fileSpan sp
    r <- newMVar Unknown (Just fsp)
    return $ VarBinder name $ LocalVar dummy $
      InferUnknown sp (isBoundLocal (bKind bi)) dummy (M.singleton UnknownCtx r)
  Just (TDep ty) -> VarBinder name <$> elabDepType failWith (bKind bi) ty
  Just (TFormula f) -> HypBinder name <$> elabFormula public f
  where
  name = if bKind bi == LAnon then Nothing else nText <$> bLocal bi

elabDepType :: Report -> LocalKind -> AtDepType -> Elab LocalVar
elabDepType failWith kind (AtDepType s ds) = do
  _ <- lookupSort (nSpan s) "sort not found" (nText s)
  if isBoundLocal kind then do
      unless (null ds) $ failWith $ errorAt (Span (spStart (nSpan (head' ds))) (spEnd (nSpan (last ds))))
        "dependencies not allowed in curly binders or dummy variables"
      return $ LocalVar (kind == LDummy) (InferBound (nText s) False)
    else do
      mapM_ dependency ds
      return $ LocalVar False (InferReg (nText s) (nText <$> ds) False)
  where
  head' = foldr const (error "impossible")
  dependency (Name sp y) = do
    v <- fromMaybe (newVar sp) . H.lookup y <$> getLocal lcVars
    case v of
      LocalVar dummy (InferUnknown src _ _ sorts) -> modifyLocal $ \lc -> lc {
        lcVars = H.insert y (LocalVar dummy (InferUnknown src True False sorts)) (lcVars lc)}
      LocalVar _ InferReg {} -> failWith $ errorAt sp "regular variables cannot depend on other regular variables"
      LocalVar True _ -> failWith $ errorAt sp "regular variables cannot depend on dummy variables"
      _ -> return ()

-- | Elaborate a statement in a provable sort.
elabFormula :: Bool -> Formula -> Elab LispVal
elabFormula public f = do
  e <- parseFormulaE f >>= evalQExpr
  elaborateTerm f public e AnyProvable

-- | Get the types of the arguments, once all types are known.
elabArgs :: Elab (Args, [VarDecl])
elabArgs = do
  lc <- getRef cLocal
  env <- getEnv
  fmap reverse <$> foldM (arg env lc) (emptyArgs, []) (toList (lcVarOrder lc))
  where
  arg env lc (ba, args) (sp, a, ty) = do
    let ty' = fromMaybe (error "impossible") (maybe (lvType <$> (a >>= (`H.lookup` lcVars lc))) Just ty)
    (t, ba') <- maybe (throwAt sp tooManyBoundVars) return (pushArg a ty' ba)
    case t of
      BoundType s | hasMod env s Strict -> throwAt sp (strictSort s)
      _ -> return (ba', (a, t) : args)

-- * Terms and definitions

elabTermDecl :: Bool -> Span -> A.Decl -> Maybe T.Text -> Bool -> Report -> (Elab () -> Elab ()) ->
  [(Binder, Maybe Atom, LispVal)] -> Elab ()
elabTermDecl mm0 full d doc public failWith unlessFailed hyps = do
  env <- getEnv
  forM_ hyps $ \(bi, _, _) -> failWith $ errorAt (bSpan bi) "term/def declarations have no hypotheses"
  ret <- case dType d of
    Nothing -> Nothing <$ warnMM0 sp "return type required"
    Just (TFormula f) -> throwAt f "sort expected"
    Just (TDep ty) -> do
      v <- elabDepType failWith LAnon ty
      let s = nText (tSort ty)
      when (hasMod env s Pure) $ failWith $
        errorAt (nSpan (tSort ty)) ("pure sort '" <> s <> "' cannot have term constructors")
      return $ Just (nSpan (tSort ty), s, isDeps (lvType v))
  case dValue d of
    Just v | dKind d == DKTerm -> failWith $ errorAt (seSpan v) "term declarations have no definition"
    Nothing | dKind d == DKDef && not mm0 -> report $ warnAt sp "def declaration missing value"
    _ -> return ()
  val <- fmap join $ forM (dValue d) $ \f -> reporting Nothing $ do
    case seKind f of
      SFormula _ -> return ()
      _ -> warnMM0 (seSpan f) "expected formula"
    e <- evalLisp False f
    Just . (seSpan f, ) <$> elaborateTerm (seSpan f) public e (maybe Unknown (\(_, s, _) -> RegVar s) ret)
  finalizeVars True (isJust val) >>= mapM_ failWith
  unlessFailed $ do
    (ba, args) <- elabArgs
    (ret', kind) <- case val of
      Nothing -> case ret of
        Nothing -> throwAt full "expected type or value"
        Just (_, s, ds) -> return ((s, setDeps ba ds),
          if dKind d == DKTerm then TermDecl else DefDecl Nothing)
      Just (vsp, v) -> elabValue ba args ret vsp v
    fsp <- fileSpan sp
    addTermDecl sp $ Term (nText (dName d)) 0 fsp full (dMods d) doc args ret' kind
  where sp = nSpan (dName d)

-- | Elaborate the value of a definition, and check it against the type.
elabValue :: Args -> [VarDecl] -> Maybe (Span, Atom, [Atom]) -> Span -> LispVal ->
  Elab ((Atom, Deps), TermKind)
elabValue ba args ret sp v = do
  s <- inferSort sp v
  lc <- getRef cLocal
  ba' <- maybe (throwAt sp tooManyBoundVars) return (pushDummies lc ba)
  env <- getEnv
  deps <- liftIO $ exprDeps env ba' v
  fsp <- fileSpan sp
  b <- newBuilder fsp lc args
  i <- addExpr b v
  (heap, node) <- buildExprs b
  let kind = DefDecl (Just (Expr heap (node i)))
      names p = "{" <> T.intercalate ", " (sort [a | (a, n) <- H.toList (argVars ba'),
        Just x <- [H.lookup a (lcVars lc)], p x, n .&. deps /= 0]) <> "}"
      isBound x = case lvType x of InferBound {} -> True; _ -> False
  case ret of
    Nothing -> do
      let dummies = names (\x -> isBound x && lvDummy x)
      when (dummies /= "{}") $ throwAt sp ("dummy variables " <> dummies <> " are unbound")
      return ((s, deps), kind)
    Just (rsp, s', ds) -> do
      when (s /= s') $ throwAt rsp ("type error: expected " <> s <> ", got " <> s')
      let n = setDeps ba' ds
          missing = T.intercalate ", " $ sort [a | (a, m) <- H.toList (argVars ba'),
            Just x <- [H.lookup a (lcVars lc)], isBound x, m .&. deps .&. complement n /= 0]
      when (deps .&. complement n /= 0) $
        throwAt rsp ("variables {" <> missing <> "} missing from dependencies")
      return ((s', n), kind)

-- * Axioms and theorems

elabThmDecl :: Bool -> Span -> A.Decl -> Maybe T.Text -> Bool -> Report -> (Elab () -> Elab ()) ->
  [(Binder, Maybe Atom, LispVal)] -> Elab ()
elabThmDecl mm0 full d doc public failWith unlessFailed hyps = do
  when (isNothing (dValue d)) $ forM_ (dBinders d) $ \bi ->
    when (bKind bi == LDummy) $ report $ warnAt (binderSpan bi) "useless dummy variable"
  ret <- case dType d of
    Nothing -> throwAt full "return type required"
    Just (TDep ty) -> throwAt (nSpan (tSort ty)) "expression expected"
    Just (TFormula f) -> elabFormula public f
  case dValue d of
    Just v | isAxiom -> failWith $ errorAt (seSpan v) "axiom declarations have no definition"
           | otherwise -> warnMM0 (seSpan v) "theorems should not have proofs"
    Nothing -> unless (isAxiom || mm0) $ report $ warnAt sp "theorem declaration missing value"
  finalizeVars False True >>= mapM_ failWith
  unlessFailed $ do
    (_, args) <- elabArgs
    fsp <- fileSpan sp
    lc <- getRef cLocal
    b <- newBuilder fsp lc args
    is <- forM hyps $ \(bi, a, e) -> do
      when (maybe False (`H.member` lcVars lc) a) $ throwAt (bSpan bi) "hypothesis shadows local variable"
      addExpr b e
    ir <- addExpr b ret
    (heap, node) <- buildExprs b
    check <- getOption oCheckProofs
    kind <- case dValue d of
      Nothing | isAxiom -> return Axiom
      Just e | check -> Theorem <$> reporting Nothing (elabThmProof b fsp (zip hyps is) ret e)
      _ -> return $ Theorem Nothing
    addThmDecl sp $ Thm (nText (dName d)) fsp full (dMods d) doc args heap
      [(a, node i) | ((_, a, _), i) <- zip hyps is] (node ir) kind
  where
  sp = nSpan (dName d)
  isAxiom = dKind d == DKAxiom

elabThmProof :: Builder -> FileSpan -> [((Binder, Maybe Atom, LispVal), Int)] -> LispVal -> SExpr ->
  Elab (Maybe Proof)
elabThmProof b0 fsp hyps ret e = do
  checkUnused <- getOption oUnusedVars
  hyps' <- fmap catMaybes $ forM (zip [0 ..] hyps) $ \(n, ((bi, ma, ty), i)) -> forM ma $ \a -> do
    h <- addHyp b0 a n i
    modifyLocal $ addProof a ty (Atom a)
    return (bSpan bi, checkUnused && not ("_" `T.isPrefixOf` a), h)
  gsp <- fileSpan (seSpan e)
  goal <- newRef (Annot gsp (Goal ret))
  modifyLocal $ \lc -> lc {lcGoals = Q.singleton (Ref goal)}
  elabProof e
  goals <- toList <$> takeGoals
  forM_ goals $ \g -> do
    ty <- liftIO (goalType g) >>= maybe (return "") pretty
    gsp' <- spanOf fsp g
    report $ errorAt gsp' ("|- " <> ty)
  if not (null goals) then return Nothing else do
    lc <- getRef cLocal
    b <- withContext fsp lc b0
    i <- addProofExpr b (Ref goal)
    forM_ hyps' $ \(hsp, check, h) -> do
      shared <- isShared b h
      when (check && not shared) $ report $ warnAt hsp "Unused hypothesis"
    (heap, node) <- buildProofs b
    return $ Just $ MkProof heap [node h | (_, _, h) <- hyps'] (node i)
