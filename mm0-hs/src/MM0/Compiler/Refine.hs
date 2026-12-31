{-# LANGUAGE BangPatterns, MagicHash, MultiWayIf #-}
-- | The proof elaborator, which is used by the @refine@ function.
--
-- It is a state machine, because it can be suspended to call lisp functions.
module MM0.Compiler.Refine (
  Task(..), State(..), Result(..), runRefine, inferType, inferTarget) where

import Control.Monad
import Control.Monad.IO.Class
import Control.Monad.Reader (asks)
import qualified Data.HashMap.Strict as H
import Data.IORef
import qualified Data.Sequence as Q
import Data.Sequence ((|>))
import qualified Data.Text as T
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)
import MM0.Compiler.AST (Modifier(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.LocalContext
import MM0.Compiler.Monad
import MM0.Compiler.Pretty
import MM0.Compiler.Source

-- | Which arguments of a theorem are given explicitly.
data InferMode = Regular | Explicit | BoundOnly

data RefineExpr =
  -- | An application, with the positions of the expression and of the head.
    App { _aSpan :: !Span, _aHeadSpan :: !Span, _aMode :: !InferMode, _aHead :: !Atom, _aArgs :: [LispVal] }
  -- | A type and a proof or expression.
  | Typed LispVal LispVal
  | Verbatim LispVal
  | Procedure

-- | A term or theorem that is being applied to arguments.
data Application a = Application {
  apSpan :: !Span,
  apHeadSpan :: !Span,
  apTarget :: a,
  -- | The arguments that have not been elaborated yet.
  apRest :: [LispVal],
  -- | The elaborated arguments in reverse order.
  apDone :: [LispVal] }

-- | What to do with the result of the current task.
data Task =
    AssignGoal LispVal [LispVal] [LispVal]
  -- | Add goals after the ones that are created before this task.
  | DeferGoals [LispVal]
  -- | The result is a proof of the second expression, and should be a proof of the first.
  | Coerce LispVal LispVal
  | CoerceTo LispVal
  -- | The result is a type that should be equal to the target, and the type of the proof.
  | TypedAt !Span LispVal LispVal
  | ProofOf LispVal
  | TermArg [VarType] !Atom (Application InferTarget)
  | TheoremArg InferMode [VarType] Thm (Application LispVal)
  | HypArg [LispVal] (Maybe LispVal) (Application LispVal)

data State =
  -- | Prove goals with proofs in order.
    Goals [LispVal] [LispVal]
  | RefineProof LispVal LispVal
  | RefineExpr InferTarget LispVal
  | TermArgs [VarType] !Atom (Application InferTarget)
  | TheoremArgs InferMode [VarType] Thm (Application LispVal)
  -- | The remaining hypotheses, and the conversion to the target if there are not too many arguments.
  | HypArgs [LispVal] (Maybe LispVal) (Application LispVal)
  | Return LispVal

data Result =
    Done LispVal
  -- | Call @refine-extra-args@ with a target, a proof, and extra arguments.
  | ExtraArgs LispVal LispVal [LispVal] [Task]
  -- | Call a procedure to prove a target.
  | CallProc LispVal LispVal [Task]

parseRefine :: FileSpan -> LispVal -> Elab RefineExpr
parseRefine fsp e = liftIO (unwrap e) >>= \case
  Atom a -> spanOf fsp e >>= \sp -> return $ App sp sp Regular a []
  Proc _ -> return Procedure
  List [] -> spanOf fsp e >>= \sp -> return $ App sp sp Regular "_" []
  v@(List _) -> list v
  v@(DottedList _ _) -> list v
  _ -> syntaxError
  where
  syntaxError = throwOn fsp e "refine: syntax error"
  list v = do
    sp <- spanOf fsp e
    liftIO (fst <$> elements v) >>= \case
      [] -> syntaxError
      hd : es -> do
        a <- liftIO (asAtom hd) >>= maybe (throwOn fsp hd "refine: expected an atom") return
        case (a, es) of
          ("!", t : es') -> app sp Explicit t es'
          ("!", []) -> throwOn fsp hd "!: expected at least one argument"
          ("!!", t : es') -> app sp BoundOnly t es'
          ("!!", []) -> throwOn fsp hd "!!: expected at least one argument"
          (":verb", [p]) -> return $ Verbatim p
          (":verb", _) -> throwOn fsp hd "verb: expected one argument"
          (":", [p, ty]) -> return $ Typed ty p
          (":", _) -> throwOn fsp hd "':' expected two arguments"
          _ -> app sp Regular hd es
  app sp mode t es = do
    -- The position of the whole expression is used if the head has no position
    sp' <- maybe sp id . spanWithin fsp <$> liftIO (fspanOf t)
    a <- liftIO (asAtom t) >>= maybe (throwOn fsp t "refine: expected an atom") return
    return $ App sp sp' mode a es

newGoal :: Span -> LispVal -> Elab LispVal
newGoal sp ty = do
  fsp <- fileSpan sp
  g <- Ref <$> newRef (Annot fsp (Goal ty))
  g <$ modifyLocal (\lc -> lc {lcGoals = lcGoals lc |> g})

-- | The sort of an expression, and whether it is a bound variable.
inferTarget :: Span -> LispVal -> Elab InferTarget
inferTarget sp e = do
  fsp <- fileSpan sp
  liftIO (unwrap e) >>= \case
    Atom x -> H.lookup x <$> getLocal lcVars >>= \case
      Just (LocalVar _ ty) -> return $ case ty of
        InferBound s _ -> BoundVar s
        InferReg s _ _ -> RegVar s
        InferUnknown {} -> Unknown
      Nothing -> throwOn fsp e ("unknown variable '" <> x <> "'")
    MVar _ tgt -> return tgt
    v | isList v -> liftIO (uncons v) >>= \case
          Nothing -> throwOn fsp e "not a term"
          Just (hd, _) -> do
            a <- expectAtom fsp hd
            env <- getEnv
            maybe (throwOn fsp hd ("unknown term '" <> a <> "'")) (return . RegVar . fst . tRet) (getTerm env a)
      | otherwise -> display e >>= \s -> throwOn fsp e ("not a proof: " <> s)

isList :: LispVal -> Bool
isList = \case List _ -> True; DottedList _ _ -> True; _ -> False

-- | The statement that is proved by a proof.
inferType :: Span -> LispVal -> Elab LispVal
inferType sp e = do
  fsp <- fileSpan sp
  liftIO (unwrap e) >>= \case
    Atom h -> H.lookup h <$> getLocal lcProofs >>=
      maybe (throwOn fsp e ("unknown hypothesis '" <> h <> "'")) (return . fst)
    Goal ty -> return ty
    v | isList v -> liftIO (fst <$> elements v) >>= \case
          [] -> throwOn fsp e "not a proof"
          hd : es -> expectAtom fsp hd >>= \case
            ":conv" | ty : _ <- es -> return ty
                    | otherwise -> throwOn fsp e "bad :conv"
            a -> do
              env <- getEnv
              t <- maybe (throwOn fsp hd ("unknown theorem '" <> a <> "'")) return (getThm env a)
              let nargs = length (thArgs t)
              when (length es < nargs) $ throwOn fsp e "not enough arguments"
              return $ snd (instantiate t (take nargs es))
      | otherwise -> display e >>= \s -> throwOn fsp e ("not a proof: " <> s)

coerceTerm :: Span -> InferTarget -> Atom -> Bool -> LispVal -> Elab LispVal
coerceTerm sp tgt s bound e = do
  env <- getEnv
  let to s' | s == s' = return e
            | Just c <- getCoe env s s' = (\fsp -> applyCoe (Just fsp) c e) <$> fileSpan sp
            | otherwise = throwAt sp ("type error: expected " <> s' <> ", got " <> s)
  case tgt of
    Unknown -> return e
    AnyProvable | hasMod env s Provable -> return e
                | otherwise -> maybe (throwAt sp ("type error: expected provable, got " <> s)) to (coeProvable env s)
    BoundVar s' | bound -> to s'
                | otherwise -> throwAt sp "type error: expected bound var, got regular"
    RegVar s' -> to s'

-- * Unification

-- | Convert a proof of the second type to the first type, if necessary.
coerceTo :: Span -> LispVal -> LispVal -> LispVal -> Elab LispVal
coerceTo sp tgt ty p = unify sp tgt ty >>= \c -> applyConv c tgt p

applyConv :: LispVal -> LispVal -> LispVal -> Elab LispVal
applyConv c tgt p = do
  def <- liftIO $ isDef c
  return $ if def then List [Atom ":conv", tgt, c, p] else p

-- | Unify two expressions, and return a conversion proof, or @#undef@ if they are identical.
unify :: Span -> LispVal -> LispVal -> Elab LispVal
unify sp e1 e2 = unify1 e1 e2 >>= \case
  Right c -> return c
  Left msg -> Atom ":sorry" <$ report (errorAt sp msg)

type Unify a = Elab (Either T.Text a)

unify1 :: LispVal -> LispVal -> Unify LispVal
unify1 e1 e2 = unifyCore e1 e2 >>= \case
  Left e -> do
    p <- getPretty
    msg <- liftIO $ unifyError p e1 e2
    return $ Left (msg <> "\n" <> e)
  r -> return r

data Assignment = NotMVar | Assigned | Cyclic | NotBound

-- | Get the reference that contains a metavariable.
asMVar :: LispVal -> IO (Maybe (LispRef, InferTarget))
asMVar v = case unannot v of
  Ref r -> readIORef (refCell r) >>= \v' -> case unannot v' of
    MVar _ tgt -> return $ Just (r, tgt)
    _ -> asMVar v'
  _ -> return Nothing

-- | Assign the first expression to be the second, if it is a metavariable.
assign :: LispVal -> LispVal -> Elab Assignment
assign mv e0 = liftIO (asMVar mv) >>= \case
  Nothing -> return NotMVar
  Just (r, tgt) -> do
    other <- liftIO $ asMVar e0
    let e = maybe e0 (Ref . fst) other
    cyclic <- liftIO $ occurs r e
    ok <- case tgt of
      BoundVar _ -> liftIO (unwrap e) >>= \case
        Atom a -> maybe False (\v -> case lvType v of InferBound {} -> True; _ -> False) .
          H.lookup a <$> getLocal lcVars
        MVar _ (BoundVar _) -> return True
        _ -> return False
      _ -> return True
    if | fmap fst other == Just r -> return Assigned
       | cyclic -> return Cyclic
       | not ok -> return NotBound
       | otherwise -> do
         efsp <- liftIO $ fspanOf e
         fsp <- liftIO $ readIORef (refCell r) >>= fspanOf
         Assigned <$ setLispRef r (maybe (maybe id Annot fsp e) (const e) efsp)
  where
  occurs r = \case
    Annot _ e -> occurs r e
    Ref r' | r == r' -> return True
           | otherwise -> readIORef (refCell r') >>= occurs r
    List es -> anyM (occurs r) es
    DottedList es e -> anyM (occurs r) es &&& occurs r e
    _ -> return False
  anyM f = foldr (\x b -> f x >>= \r -> if r then return True else b) (return False)

unifyCore :: LispVal -> LispVal -> Unify LispVal
unifyCore !e1 !e2
  | isTrue# (reallyUnsafePtrEquality# e1 e2) = return (Right Undef)
  | Just r1 <- asRef e1, asRef e2 == Just r1 = return (Right Undef)
  | otherwise = assign e1 e2 >>= \case
    Assigned -> return (Right Undef)
    Cyclic -> return cyclic
    r1 -> assign e2 e1 >>= \r2 -> case (r1, r2) of
      (_, Assigned) -> return (Right Undef)
      (_, Cyclic) -> return cyclic
      (NotBound, _) -> failed "type error: expected bound var, got " [e2]
      (_, NotBound) -> failed "type error: expected bound var, got " [e1]
      _ -> do
        v1 <- liftIO $ unwrap e1
        v2 <- liftIO $ unwrap e2
        case (v1, v2) of
          (Atom a1, Atom a2)
            | a1 == a2 -> return (Right Undef)
            | otherwise -> return $ Left ("variables do not match: " <> a1 <> " != " <> a2)
          (Atom _, _) -> mismatch
          (_, Atom _) -> mismatch
          _ -> terms
  where
  cyclic = Left "occurs-check failed, can't build infinite assignment"
  failed msg es = Left . (msg <>) . T.intercalate ", " <$> mapM display es
  mismatch = (\s1 s2 -> Left ("variable vs term: " <> s1 <> " != " <> s2)) <$> display e1 <*> display e2
  headAtom v = liftIO (uncons v) >>= \case
    Just (hd, _) -> fmap (hd, ) <$> liftIO (asAtom hd)
    Nothing -> return Nothing
  terms = headAtom e1 >>= \case
    Nothing -> failed "bad term: " [e1]
    Just (hd1, t1) -> headAtom e2 >>= \case
      Nothing -> failed "bad term: " [e2]
      Just (_, t2) -> do
        es1 <- liftIO $ drop 1 . fst <$> elements e1
        es2 <- liftIO $ drop 1 . fst <$> elements e2
        if t1 == t2 then congruence hd1 es1 es2 else unfoldTerms t1 es1 t2 es2

  congruence hd = go [] where
    go cs (x1 : xs1) (x2 : xs2) = unifyCore x1 x2 >>= \case
      Right c -> go ((c, x1) : cs) xs1 xs2
      Left e -> return (Left e)
    go cs [] [] = do
      cs' <- forM (reverse cs) $ \(c, x) -> (\d -> (d, if d then c else x)) <$> liftIO (isDef c)
      return $ Right $ if any fst cs' then List (hd : map snd cs') else Undef
    go _ _ _ = failed "bad terms: " [e1, e2]

  unfoldTerms t1 es1 t2 es2 = do
    env <- getEnv
    case (getTerm env t1, getTerm env t2) of
      (Nothing, _) -> failed "bad term: " [e1]
      (_, Nothing) -> failed "bad term: " [e2]
      (Just d1, Just d2)
        | def d2 && (tIndex d1 < tIndex d2 || not (def d1)) -> addMsg $ unfold True d2 es2 e2 e1
        | def d1 -> addMsg $ unfold False d1 es1 e1 e2
        | otherwise -> return $ Left msg
    where
    msg = "terms do not match: " <> t1 <> " != " <> t2
    addMsg = fmap (either (\e -> Left (msg <> "\n" <> e)) Right)
    def d = case tKind d of DefDecl _ -> True; _ -> False

  -- | Unfold a definition, and unify the result with the other expression.
  unfold sym d es e other = case tKind d of
    DefDecl (Just val)
      | length es < length (tArgs d) -> failed "bad term: " [e]
      | otherwise -> do
        let args = take (length (tArgs d)) es
        val' <- unfoldDef (\s -> Ref <$> newMVar (BoundVar s) Nothing) args val
        unify1 val' other >>= \case
          Left err -> return (Left err)
          Right c -> do
            changed <- liftIO $ isDef c
            let c' = List [Atom ":unfold", Atom (tName d), List args, if changed then c else val']
            return $ Right $ if sym then List [Atom ":sym", c'] else c'
    _ -> return $ Left ("not a definition: " <> tName d)

-- * The main loop

-- | Run until the proof is finished, or a lisp function has to be called.
runRefine :: Span -> [Task] -> State -> Elab Result
runRefine sp0 stack0 state0 = fileSpan sp0 >>= \fsp -> run fsp stack0 state0

run :: FileSpan -> [Task] -> State -> Elab Result
run fsp = go where
  mvar tgt sp = fmap Ref . newMVar tgt . Just =<< fileSpan sp

  go stack = \case
    Goals gs [] -> do
      modifyLocal $ \lc -> lc {lcGoals = lcGoals lc <> Q.fromList gs}
      go stack (Return Undef)
    Goals [] _ -> go stack (Return Undef)
    Goals (g : gs) (p : ps) -> liftIO (goalType g) >>= \case
      Just tgt -> go (AssignGoal g gs ps : stack) (RefineProof tgt p)
      Nothing -> go stack (Goals gs (p : ps))

    RefineProof tgt p -> parseRefine fsp p >>= \case
      App sp _ _ "?" _ -> do
        gsp <- fileSpan sp
        g <- newRef (Annot gsp (Goal tgt))
        go stack (Return (Ref g))
      App sp _ _ "_" [] -> newGoal sp tgt >>= go stack . Return
      App sp sp2 _ "_" es -> do
        ty <- mvar Unknown sp2
        g <- newGoal sp ty
        return $ ExtraArgs tgt g es stack
      App sp sp2 mode a es -> do
        hd <- (`Annot` Atom a) <$> fileSpan sp2
        hyp <- H.lookup a <$> getLocal lcProofs
        env <- getEnv
        case hyp of
          Just (ty, _) | null es -> coerceTo sp tgt ty hd >>= go stack . Return
                       | otherwise -> return $ ExtraArgs tgt hd es stack
          Nothing | Just t <- getThm env a ->
                    go stack $ TheoremArgs mode (snd <$> thArgs t) t (Application sp sp2 tgt es [hd])
                  | otherwise -> throwAt sp2 ("unknown theorem/hypothesis '" <> a <> "'")
      Typed ty p' -> do
        sp <- spanOf fsp p
        go (TypedAt sp tgt p' : stack) (RefineExpr Unknown ty)
      Verbatim p' -> do
        let sp = fsSpan fsp
        ty <- inferType sp p'
        coerceTo sp tgt ty p' >>= go stack . Return
      Procedure -> return $ CallProc tgt p stack

    RefineExpr tgt e -> tryE (parseRefine fsp e) >>= \case
      Right (App _ sp2 _ "_" _) -> mvar tgt sp2 >>= go stack . Return
      Right (App sp sp2 _ a es) -> do
        var <- H.lookup a <$> getLocal lcVars
        env <- getEnv
        let bound = case tgt of BoundVar _ -> True; _ -> False
        case (var, targetSort tgt) of
          (Just (LocalVar _ ty), _) | null es -> case ty of
            InferUnknown {} -> throwAt sp ("variable '" <> a <> "' has unknown type")
            InferBound s _ -> coerceTerm sp tgt s True (Atom a) >>= go stack . Return
            InferReg s _ _ -> coerceTerm sp tgt s False (Atom a) >>= go stack . Return
          _ | not bound, Just t <- getTerm env a ->
              go stack $ TermArgs (snd <$> tArgs t) (fst (tRet t)) (Application sp sp2 tgt es [Atom a])
          (_, Just s) | null es -> do
            _ <- lookupSort sp "bad sort" s
            modifyLocal $ \lc -> lc {lcVars = H.insert a (LocalVar True (InferBound s True)) (lcVars lc)}
            go stack (Return (Atom a))
          _ -> throwAt sp ("unknown term '" <> a <> "'")
      Right (Typed ty e') -> do
        sorts <- eSorts <$> getEnv
        liftIO (asAtom ty) >>= \case
          Just s | H.member s sorts -> go stack $
            RefineExpr (case tgt of BoundVar _ -> BoundVar s; _ -> RegVar s) e'
          _ -> throwAt (fsSpan fsp) "expected a sort"
      Right (Verbatim e') -> go stack (Return e')
      Right Procedure -> go stack (Return e)
      Left err -> getGlobal "to-expr-fallback" >>= \case
        Nothing -> throwE err
        Just f -> do
          call <- asks cCall
          tryE (call (fsSpan fsp) f [maybe Undef Atom (targetSort tgt), e]) >>=
            either (const (throwE err)) (go stack . Return)

    TermArgs (ty : tys) s app -> case apRest app of
      e : es -> go (TermArg tys s app {apRest = es} : stack) (RefineExpr (varTarget ty) e)
      [] -> mvar (varTarget ty) (apHeadSpan app) >>= go stack . TermArgs tys s . (`push` app)
    TermArgs [] s app ->
      coerceTerm (fsSpan fsp) (apTarget app) s False (result app) >>= go stack . Return

    TheoremArgs mode (ty : tys) t app -> case apRest app of
      e : es | explicit mode ty ->
        go (TheoremArg mode tys t app {apRest = es} : stack) (RefineExpr (varTarget ty) e)
      _ -> mvar (varTarget ty) (apHeadSpan app) >>= go stack . TheoremArgs mode tys t . (`push` app)
    TheoremArgs _ [] t app -> do
      let (hyps, ret) = instantiate t (drop 1 (reverse (apDone app)))
      conv <- if length (apRest app) <= length hyps
        then Just <$> unify (apHeadSpan app) (apTarget app) ret else return Nothing
      go stack (HypArgs hyps conv app)

    HypArgs (h : hs) conv app -> case apRest app of
      p : ps -> go (HypArg hs conv app {apRest = ps} : stack) (RefineProof h p)
      [] -> newGoal (apSpan app) h >>= go stack . HypArgs hs conv . (`push` app)
    HypArgs [] (Just c) app -> applyConv c (apTarget app) (result app) >>= go stack . Return
    HypArgs [] Nothing app -> return $ ExtraArgs (apTarget app) (result app) (apRest app) stack

    Return e -> case stack of
      [] -> return $ Done e
      task : rest -> resume rest e task

  resume stack e = \case
    DeferGoals gs -> do
      modifyLocal $ \lc -> lc {lcGoals = lcGoals lc <> Q.fromList gs}
      go stack (Return e)
    AssignGoal g gs ps -> do
      forM_ (asRef g) (`setLispRef` e)
      go stack (Goals gs ps)
    Coerce tgt c -> applyConv c tgt e >>= go stack . Return
    CoerceTo tgt -> do
      sp <- spanOf fsp e
      ty <- inferType sp e
      coerceTo sp tgt ty e >>= go stack . Return
    TypedAt sp tgt p -> do
      c <- unify sp tgt e
      go (Coerce tgt c : stack) (RefineProof e p)
    ProofOf p -> go stack (RefineProof e p)
    TermArg tys s app -> go stack (TermArgs tys s (push e app))
    TheoremArg mode tys t app -> go stack (TheoremArgs mode tys t (push e app))
    HypArg hs conv app -> go stack (HypArgs hs conv (push e app))

  push e app = app {apDone = e : apDone app}
  result = List . reverse . apDone
  explicit mode ty = case (mode, ty) of
    (Explicit, _) -> True
    (BoundOnly, BoundType _) -> True
    _ -> False
