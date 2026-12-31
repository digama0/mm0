-- | Adding declarations to the environment, including those that come from lisp values.
module MM0.Compiler.AddDecl (
  addTermDecl, addPlainDecl, addThmDecl, addTerm, addThm, AwaitingProof, finishThm) where

import Control.Monad
import Control.Monad.IO.Class
import qualified Data.HashMap.Strict as H
import Data.Maybe
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.AST (DeclKind(..), Modifier(..), Modifiers, allowedVisibility)
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.LocalContext
import MM0.Compiler.Monad
import MM0.Compiler.Pretty (Pretty)
import MM0.Compiler.Proof
import MM0.Compiler.Source
import MM0.Compiler.Verify

-- | Check a declaration and add it to the environment.
-- Declarations that are named @_@ are only checked.
addTermDecl :: Span -> Term -> Elab ()
addTermDecl sp t = getPretty >>= \p -> add sp (Just p) (TermD t)

addThmDecl :: Span -> Thm -> Elab ()
addThmDecl sp t = getPretty >>= \p -> add sp (Just p) (ThmD t)

-- | Add a declaration from a file without notations, so expressions are not shown in errors.
addPlainDecl :: Span -> Decl -> Elab ()
addPlainDecl sp = add sp Nothing

add :: Span -> Maybe Pretty -> Decl -> Elab ()
add sp p d = do
  let name = case d of TermD t -> tName t; ThmD t -> thName t
  env <- getEnv
  env' <- either (throwE . redeclarationError sp) return (addDecl d env)
  unless (name /= "_" && H.member name (eDecls env)) $
    liftIO (verifyDecl env p d) >>= \case
      Left UsesSorry -> return ()
      Left TooManyVars | name /= "_" -> report $ errorAt sp tooManyBoundVars
      Left e -> throwAt sp ((if name == "_" then "" else "while adding " <> name <> ": ") <> verifyMessage e)
      Right () -> return ()
  when (name /= "_") $ modifyEnv (const env')

-- * Declarations from lisp

-- | A theorem whose proof is the result of a lisp function that has not been called yet.
data AwaitingProof = AwaitingProof {
  _apThm :: Thm,
  _apBuilder :: Builder,
  -- | The local context to restore.
  _apLocal :: LocalContext,
  _apHyps :: [Int] }

expectSort :: FileSpan -> LispVal -> Elab Atom
expectSort fsp e = do
  s <- expectAtom fsp e
  sp <- spanOf fsp e
  sName <$> lookupSort sp ("unknown sort '" <> s <> "'") s

syntaxError :: FileSpan -> T.Text -> LispVal -> Elab a
syntaxError fsp msg e = display e >>= \s -> throwOn fsp e (msg <> ": " <> s)

-- | Add the dummy variables of a definition or proof to the local context.
addDummies :: FileSpan -> LispVal -> LocalContext -> Elab LocalContext
addDummies fsp e lc = liftIO (unwrap e) >>= \case
  AtomMap m -> foldM (\lc' (a, s) -> dummy a s lc') lc (H.toList m)
  v -> liftIO (fst <$> elements v) >>= foldM pair lc
  where
  pair lc' d = liftIO (fst <$> elements d) >>= \case
    x : s : _ -> expectAtom fsp x >>= \a -> dummy a s lc'
    _ -> throwOn fsp d "invalid dummy arguments"
  dummy a s lc' = do
    s' <- expectSort fsp s
    return $ if a == "_" then lc'
      else lc' {lcVars = H.insert a (LocalVar True (InferBound s' True)) (lcVars lc')}

dependencies :: FileSpan -> Args -> LispVal -> Elab [Atom]
dependencies fsp ba vs = liftIO (fst <$> elements vs) >>= mapM (\v -> do
  a <- expectAtom fsp v
  unless (H.member a (argVars ba)) $ throwOn fsp v ("undeclared variable '" <> a <> "'")
  return a)

-- | Convert a list of binders, and get the resulting local context.
binders :: FileSpan -> LispVal -> Elab (Args, [VarDecl], LocalContext)
binders fsp e = do
  bis <- liftIO $ fst <$> elements e
  ((ba, args), lc) <- withLocal emptyContext $ foldM binder (emptyArgs, []) bis
  return (ba, reverse args, lc)
  where
  binder (ba, args) bi = liftIO (fst <$> elements bi) >>= \case
    x : s : rest -> do
      x' <- expectAtom fsp x
      let a = x' <$ guard (x' /= "_")
      s' <- expectSort fsp s
      ty <- case rest of
        [] -> return $ InferBound s' False
        vs : _ -> (\ds -> InferReg s' ds False) <$> dependencies fsp ba vs
      (ty', ba') <- maybe (throwAt (fsSpan fsp) tooManyBoundVars) return (pushArg a ty ba)
      sp <- spanOf fsp x
      _ <- pushVar sp a (LocalVar False ty)
      return (ba', (a, ty') : args)
    _ -> syntaxError fsp "binder syntax error" bi

visibility :: FileSpan -> DeclKind -> LispVal -> Elab Modifiers
visibility fsp kind e = do
  a <- liftIO $ asAtom e
  nil <- liftIO $ isNil e
  mods <- case a of
    _ | nil -> return S.empty
    Just "pub" -> return $ S.singleton Pub
    Just "abstract" -> return $ S.singleton Abstract
    Just "local" -> return $ S.singleton Local
    _ -> display e >>= \s -> throwOn fsp e ("expected visibility, got " <> s)
  unless (allowedVisibility kind mods) $ throwOn fsp e "invalid modifiers for this keyword"
  return mods

-- | Get the name of a new declaration.
newName :: FileSpan -> T.Text -> LispVal -> Elab (FileSpan, Atom)
newName fsp kind x = do
  nameSpan <- fromMaybe fsp <$> liftIO (fspanOf x)
  a <- liftIO (asAtom x) >>= maybe (throwAt (fsSpan nameSpan) "expected an atom") return
  exists <- H.member a . eDecls <$> getEnv
  when exists $ throwAt (fsSpan fsp) ("duplicate " <> kind <> " declaration '" <> a <> "'")
  return (nameSpan, a)

-- | Report an error in the value of a declaration, which is still added.
recover :: Atom -> Elab a -> Elab (Maybe a)
recover a m = tryE m >>= \case
  Right v -> return (Just v)
  Left e -> Nothing <$ report (errorAt (dSpan e) ("while adding " <> a <> ": " <> dMessage e))

-- | Add a term or definition from the arguments of @add-term!@.
addTerm :: FileSpan -> [LispVal] -> Elab ()
addTerm fsp es = do
  (x, args, ret, vis, val) <- case es of
    [x, args, ret] -> return (x, args, ret, S.empty, Nothing)
    [x, args, ret, vis, ds, val] ->
      (\mods -> (x, args, ret, mods, Just (ds, val))) <$> visibility fsp DKDef vis
    _ -> throwAt (fsSpan fsp) "expected 3 or 6 arguments"
  (nameSpan, a) <- newName fsp "term/def" x
  (ba, args', lc) <- binders fsp args
  isAtom <- isJust <$> liftIO (asAtom ret)
  ret' <- if isAtom then (, 0) <$> expectSort fsp ret else
    liftIO (fst <$> elements ret) >>= \case
      s : vs : _ -> (,) <$> expectSort fsp s <*> (setDeps ba <$> dependencies fsp ba vs)
      _ -> syntaxError fsp "syntax error" ret
  kind <- case val of
    Nothing -> return TermDecl
    Just (ds, v) -> fmap DefDecl $ recover a $ do
      lc' <- addDummies fsp ds lc
      b <- newBuilder fsp lc' args'
      i <- addExpr b v
      (heap, node) <- buildExprs b
      return $ Expr heap (node i)
  addTermDecl (fsSpan fsp) $ Term a 0 nameSpan (fsSpan fsp) vis Nothing args' ret' kind

-- | Add an axiom or theorem from the arguments of @add-thm!@. If the proof is a function, then
-- return it. In that case the local context is the one of the theorem, until 'finishThm' is called.
addThm :: FileSpan -> [LispVal] -> Elab (Maybe (AwaitingProof, LispVal))
addThm fsp es = do
  (x, args, hyps, ret, vis, proof) <- case es of
    [x, args, hyps, ret] -> return (x, args, hyps, ret, S.empty, Nothing)
    [x, args, hyps, ret, vis, pf] ->
      (\mods -> (x, args, hyps, ret, mods, Just pf)) <$> visibility fsp DKTheorem vis
    _ -> throwAt (fsSpan fsp) "expected 4 or 6 arguments"
  (nameSpan, a) <- newName fsp "axiom/theorem" x
  (_, args', lc0) <- binders fsp args
  let public = isNothing proof || S.member Pub vis
      statement e = spanOf fsp e >>= \sp -> elaborateTerm sp public e AnyProvable
  ((hyps', ret'), lc) <- withLocal lc0 $ do
    hs <- liftIO (fst <$> elements hyps) >>= mapM (\h -> liftIO (fst <$> elements h) >>= \case
      h' : ty : _ -> do
        h'' <- expectAtom fsp h'
        (h'' <$ guard (h'' /= "_"), ) <$> statement ty
      _ -> syntaxError fsp "syntax error" hyps)
    (hs, ) <$> statement ret
  finalizeVars True False >>= mapM_ throwE . listToMaybe
  b <- newBuilder fsp lc args'
  is <- mapM (addExpr b . snd) hyps'
  ir <- addExpr b ret'
  (heap, node) <- buildExprs b
  let thm = Thm a nameSpan (fsSpan fsp) vis Nothing args' heap
        (zip (fst <$> hyps') (node <$> is)) (node ir) Axiom
  check <- getOption oCheckProofs
  case proof of
    Nothing -> Nothing <$ addThmDecl (fsSpan fsp) thm
    Just _ | not check -> Nothing <$ addThmDecl (fsSpan fsp) thm {thKind = Theorem Nothing}
    Just pf -> do
      ips <- sequence [addHyp b h n i | (n, (Just h, _), i) <- zip3 [0 ..] hyps' is]
      let lc' = foldl (\l (h, ty) -> maybe id (\h' -> addProof h' ty (Atom h')) h l) lc hyps'
      old <- getRef cLocal
      let awaiting = AwaitingProof thm b old ips
      setRef cLocal lc'
      isFn <- liftIO $ isProc pf
      if isFn then do
          setGoals [Annot fsp (Goal ret')]
          return $ Just (awaiting, pf)
        else Nothing <$ finishThm awaiting fsp pf

-- | Add a theorem, given a list of the dummy variables and the proof.
finishThm :: AwaitingProof -> FileSpan -> LispVal -> Elab ()
finishThm (AwaitingProof t b old hyps) fsp e = do
  lc <- getRef cLocal
  setRef cLocal old
  proof <- recover (thName t) $ liftIO (asList e) >>= \case
    Just [ds, pf] -> do
      lc' <- addDummies fsp ds lc
      b' <- withContext fsp lc' b
      i <- addProofExpr b' pf
      (heap, node) <- buildProofs b'
      return $ MkProof heap (node <$> hyps) (node i)
    _ -> throwOn fsp e "bad proof format, expected (ds proof)"
  addThmDecl (fsSpan fsp) t {thKind = Theorem proof}
