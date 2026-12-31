-- | Elaborating expressions, and inferring the types of local variables.
module MM0.Compiler.LocalContext (
  elaborateTerm, inferSort, lookupSort, pushVar, newVar, freshVar, finalizeVars,
  Args, emptyArgs, argVars, pushArg, pushDummies, setDeps, exprDeps) where

import Control.Monad
import Control.Monad.IO.Class
import Control.Monad.Reader (asks)
import Data.Bits
import qualified Data.HashMap.Strict as H
import Data.List (find, sortOn)
import qualified Data.Map.Strict as M
import Data.Maybe
import qualified Data.Sequence as Q
import Data.Sequence ((|>))
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.AST (Modifier(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Monad
import MM0.Compiler.Source

-- * Elaborating expressions

-- | Elaborate an expression that was written at the given position. If the second argument is
-- true, then there is a warning for local definitions.
elaborateTerm :: Span -> Bool -> LispVal -> InferTarget -> Elab LispVal
elaborateTerm sp public e0 tgt0 = fileSpan sp >>= \fsp -> elabTerm fsp public e0 tgt0

elabTerm :: FileSpan -> Bool -> LispVal -> InferTarget -> Elab LispVal
elabTerm fsp public = expr where
  expr e tgt = liftIO (unwrap e) >>= \case
    Atom a -> do
      isVar <- H.member a <$> getLocal lcVars
      env <- getEnv
      if not isVar && isJust (getTerm env a) then application e e [] tgt else variable e a tgt
    v@(List _) -> list v
    v@(DottedList _ _) -> list v
    _ -> other
    where
    other = fallback e tgt
    list v = liftIO (asList v) >>= \case
      Just [e'] -> expr e' tgt
      Just (hd : es) -> application e hd es tgt
      _ -> other

  throw = throwOn fsp

  variable e a0 tgt = do
    vars <- getLocal lcVars
    let a = if a0 == "_" then freshVar vars else a0
    var <- maybe (newVar <$> spanOf fsp e) return (H.lookup a vars)
    let setType ty = modifyLocal $ \lc -> lc {lcVars = H.insert a var {lvType = ty} (lcVars lc)}
        used ty = setType (markUsed ty)
    case (lvType var, tgt) of
      (InferReg {}, BoundVar _) -> throw e "expected a bound variable, got regular variable"
      (ty@(InferBound s _), BoundVar s')
        | s == s' -> do
          used ty
          efsp <- liftIO $ fspanOf e
          return $ maybe id Annot efsp (Atom a)
        | otherwise -> used ty >> throw e (typeError s' s)
      (InferUnknown src mustBound d sorts, _) -> do
        let ctx = case tgt of
              BoundVar s -> SortCtx s
              RegVar s -> SortCtx s
              AnyProvable -> ProvableCtx
              Unknown -> UnknownCtx
            mustBound' = case tgt of BoundVar _ -> True; _ -> mustBound
        r <- maybe (newMVar tgt (Just fsp {fsSpan = src})) return (M.lookup ctx sorts)
        Ref r <$ setType (InferUnknown src mustBound' d (M.insert ctx r sorts))
      (ty, _) -> used ty >> coerce fsp e (isSort ty) (Atom a) tgt

  application e hd es tgt = do
    a <- liftIO (asAtom hd) >>= maybe (throw hd "expected an atom") return
    shadowed <- H.member a <$> getLocal lcVars
    when shadowed $ throw hd ("term '" <> a <> "' is shadowed by a local variable")
    env <- getEnv
    t <- maybe (throw hd ("term '" <> a <> "' not declared")) return (getTerm env a)
    sp <- spanOf fsp hd
    when (public && S.member Local (tVis t)) $
      report $ warnAt sp ("using private definition '" <> a <> "' in a public context")
    let nargs = length (tArgs t)
        badArgs = throwAt sp ("expected " <> showT nargs <> " arguments, got " <> showT (length es))
    es' <- zipWithM (\e' (_, ty) -> expr e' (varTarget ty)) es (tArgs t)
    when (length es /= nargs) badArgs
    hfsp <- liftIO $ fspanOf hd
    coerce fsp e (fst (tRet t)) (List (maybe id Annot hfsp (Atom a) : es')) tgt

  fallback e tgt = getGlobal "to-expr-fallback" >>= \case
    Nothing -> display e >>= \s -> throw e ("Not a valid expression: " <> s)
    Just f -> do
      call <- asks cCall
      sp <- spanOf fsp e
      res <- call sp f [maybe Undef Atom (targetSort tgt), e]
      s <- inferSortAt fsp res
      coerce fsp e s res tgt

markUsed :: InferSort -> InferSort
markUsed = \case
  InferBound s _ -> InferBound s True
  InferReg s ds _ -> InferReg s ds True
  ty -> ty

typeError :: Atom -> Atom -> T.Text
typeError expected got = "type error: expected " <> expected <> ", got " <> got

-- | Insert a coercion if an expression does not have the expected sort. The position is that of
-- the original expression.
coerce :: FileSpan -> LispVal -> Atom -> LispVal -> InferTarget -> Elab LispVal
coerce fsp src from e tgt = do
  srcSpan <- liftIO $ fspanOf src
  env <- getEnv
  let e' = maybe id respan srcSpan e
      to s | s == from = return e'
           | Just c <- getCoe env from s = return $ applyCoe srcSpan c e'
           | otherwise = throwOn fsp src (typeError s from)
  case tgt of
    Unknown -> return e'
    AnyProvable
      | hasMod env from Provable -> return e'
      | otherwise -> maybe (throwOn fsp src (typeError "provable sort" from)) to (coeProvable env from)
    RegVar s -> to s
    BoundVar _ -> display src >>= \s -> throwOn fsp src ("expected a variable, got " <> s)

-- | Get the sort of an expression that has been elaborated.
inferSort :: Span -> LispVal -> Elab Atom
inferSort sp e = fileSpan sp >>= (`inferSortAt` e)

inferSortAt :: FileSpan -> LispVal -> Elab Atom
inferSortAt fsp e = liftIO (unwrap e) >>= \case
  Atom a -> H.lookup a <$> getLocal lcVars >>= \case
    Just (LocalVar _ ty) | InferUnknown {} <- ty -> throwOn fsp e "variable has unknown type"
                         | otherwise -> return (isSort ty)
    Nothing -> throwOn fsp e "variable not found"
  List (hd : _) -> do
    a <- expectAtom fsp hd
    env <- getEnv
    maybe (throwOn fsp hd ("term '" <> a <> "' not declared")) (return . fst . tRet) (getTerm env a)
  _ -> throwOn fsp e "invalid expression"

lookupSort :: Span -> T.Text -> Atom -> Elab Sort
lookupSort sp msg s = H.lookup s . eSorts <$> getEnv >>= maybe (throwAt sp msg) return

-- * Local variables

-- | The first unused name of the form @_1@, @_2@, etc.
freshVar :: H.HashMap Atom LocalVar -> Atom
freshVar vars = name $ until (not . (`H.member` vars) . name) (+ 1) (1 :: Int)
  where name n = "_" <> showT n

-- | A variable that was used but not declared.
newVar :: Span -> LocalVar
newVar sp = LocalVar True (InferUnknown sp False True M.empty)

-- | Add a variable, and return true if the variable already exists.
pushVar :: Span -> Maybe Atom -> LocalVar -> Elab Bool
pushVar sp a v = do
  old <- getLocal lcVars
  modifyLocal $ \lc -> lc {
    lcVars = maybe id (`H.insert` v) a (lcVars lc),
    lcVarOrder = if lvDummy v then lcVarOrder lc
      else lcVarOrder lc |> (sp, a, maybe (Just (lvType v)) (const Nothing) a) }
  return $ maybe False (`H.member` old) a

-- | Decide the types of all variables, and return the errors. The first argument is whether
-- undeclared variables can become dummy variables.
finalizeVars :: Bool -> Bool -> Elab [Diagnostic]
finalizeVars dummy checkUnused = do
  vars <- getLocal lcVars
  let unknown = sortOn (\(_, _, src, _, _) -> spStart src)
        [(a, v, src, (mustBound, d), sorts) |
          (a, v@(LocalVar _ (InferUnknown src mustBound d sorts))) <- H.toList vars]
  (errs, new) <- unzip <$> mapM infer unknown
  unusedVars <- getOption oUnusedVars
  modifyLocal $ \lc -> lc {
    lcVarOrder = Q.fromList (sortOn (\(_, a, _) -> a) (catMaybes new)) <> lcVarOrder lc }
  when (checkUnused && unusedVars) $ do
    lc <- getRef cLocal
    forM_ (lcVarOrder lc) $ \case
      (sp, Just a, ty) | Just t <- maybe (lvType <$> H.lookup a (lcVars lc)) Just ty,
          known t, not (isUsed t), not ("_" `T.isPrefixOf` a) -> report $ warnAt sp "Unused variable"
      _ -> return ()
  return (concat errs)
  where
  known = \case InferUnknown {} -> False; _ -> True

  infer (a, v, src, (mustBound, d), sorts) = do
    env <- getEnv
    mm0 <- asks cMM0Mode
    fsp <- fileSpan src
    let candidates = [s | SortCtx s <- M.keys sorts]
        provable = M.member ProvableCtx sorts
        allowed s = not provable || isJust (coeProvable env s)
        single = \case [s] -> Just s; _ -> Nothing
        result = case candidates of
          [] | provable -> single (provableSorts env)
             | otherwise -> single (H.keys (eSorts env))
          [s] -> s <$ guard (allowed s)
          _ -> find (\s -> allowed s && and [s == s' || isJust (getCoe env s s') | s' <- candidates]) candidates
    case result of
      Nothing -> return ([errorAt src ("could not infer consistent type from {" <>
        T.intercalate ", " (["<provable>" | provable] ++ candidates) <> "}")], Nothing)
      Just s -> do
        forM_ (M.toList sorts) $ \(ctx, r) -> do
          let s' = case ctx of
                SortCtx t -> t
                ProvableCtx -> fromMaybe s (coeProvable env s)
                UnknownCtx -> s
          setLispRef r $ maybe id (applyCoe (Just fsp)) (guard (s /= s') >> getCoe env s s') (Atom a)
        let bound = dummy && lvDummy v || mustBound
            stillDummy = bound && dummy && d
            (l, r) = if bound then ("{", "}") else ("(", ")")
        modifyLocal $ \lc -> lc {lcVars = H.insert a (LocalVar (lvDummy v && stillDummy)
          (if bound then InferBound s True else InferReg s [] True)) (lcVars lc)}
        return ([warnAt src ("(MM0 mode) inferred " <> l <> a <> ": " <> s <> r <>
            ", type inference is not allowed in MM0 files") | mm0],
          (src, Just a, Nothing) <$ guard (not stillDummy && lvDummy v))

-- * Dependencies

-- | The variables that each variable of a declaration depends on.
data Args = Args {
  argVars :: H.HashMap Atom Deps,
  -- | The number of bound variables.
  _argBound :: !Int }

emptyArgs :: Args
emptyArgs = Args H.empty 0

pushBound :: Maybe Atom -> Args -> Maybe Args
pushBound a (Args m n) | n >= maxBoundVars = Nothing
                       | otherwise = Just $ Args (maybe id (`H.insert` bit n) a m) (n + 1)

setDeps :: Args -> [Atom] -> Deps
setDeps ba = foldl (\d a -> d .|. H.lookupDefault 0 a (argVars ba)) 0

-- | Add an argument, or return nothing if there are too many bound variables.
pushArg :: Maybe Atom -> InferSort -> Args -> Maybe (VarType, Args)
pushArg a ty ba = case ty of
  InferReg s ds _ -> let n = setDeps ba ds in
    Just (RegType s n, ba {argVars = maybe id (`H.insert` n) a (argVars ba)})
  _ -> (BoundType (isSort ty), ) <$> pushBound a ba

pushDummies :: LocalContext -> Args -> Maybe Args
pushDummies lc ba = foldM (flip (pushBound . Just)) ba
  [a | (a, LocalVar True (InferBound _ _)) <- sortOn fst (H.toList (lcVars lc))]

-- | The free variables of an expression.
exprDeps :: Env -> Args -> LispVal -> IO Deps
exprDeps env ba = go where
  go e = unwrap e >>= \case
    Atom a -> return $ setDeps ba [a]
    List (hd : es) -> (>>= getTerm env) <$> asAtom hd >>= \case
      Just t -> do
        ds <- mapM go es
        let args = zip (snd <$> tArgs t) ds
            bvs = [d | (BoundType _, d) <- args]
            remove d = foldl (\n b -> n .&. complement b) d
        return $ foldl (.|.) (union (selectDeps (snd (tRet t)) bvs))
          [remove d (selectDeps dep bvs) | (RegType _ dep, d) <- args]
      Nothing -> return 0
    _ -> return 0
  union = foldl (.|.) 0
