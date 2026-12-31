{-# LANGUAGE MultiWayIf #-}
-- | Running lisp code.
module MM0.Compiler.Eval (evalLisp, evalDoc, evalQExpr, elabProof, callFunction, applyMerge, showState) where

import Control.Exception (Exception, catch, throwIO)
import Control.Monad
import Control.Monad.IO.Class
import Control.Monad.Reader (ReaderT(..))
import Data.Bits hiding (And, Xor)
import qualified Data.ByteString as B
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import Data.IORef
import Data.Maybe
import qualified Data.Sequence as Q
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Vector.Mutable as VM
import MM0.Compiler.AST (Modifier(..), Modifiers, QExpr(..), SExpr(..))
import MM0.Compiler.AddDecl
import MM0.Compiler.Env
import MM0.Compiler.InOut
import MM0.Compiler.Lisp
import MM0.Compiler.LispParser
import MM0.Compiler.LocalContext hiding (inferSort)
import MM0.Compiler.Mmc
import MM0.Compiler.Monad
import MM0.Compiler.Refine
import MM0.Compiler.Source

-- * Running code

-- | A function that is being called: the position of the call and the name of the function.
data Frame = Frame { frSpan :: !FileSpan, _frName :: T.Text }

data Cxt = Cxt {
  -- | The file that contains the current function.
  xFile :: !FileRef,
  -- | The expression that is being elaborated, where errors are reported.
  xOrigin :: !FileSpan,
  xFrames :: [Frame],
  -- | The number of values that have to be remembered.
  xDepth :: !Int }

-- | Thrown when the continuation with the given number is called.
data Jump = Jump !Int !Span deriving (Show)
instance Exception Jump

evalLisp :: Bool -> SExpr -> Elab LispVal
evalLisp global = evalDoc global ""

-- | Evaluate an expression, with a doc comment if it is a definition.
evalDoc :: Bool -> T.Text -> SExpr -> Elab LispVal
evalDoc global doc e = parseLisp global doc e >>= evaluate (seSpan e)

evalQExpr :: QExpr -> Elab LispVal
evalQExpr e = parseQExpr e >>= evaluate (qSpan e)

-- | Evaluate an expression and use the result to close the current goals.
elabProof :: SExpr -> Elab ()
elabProof e = parseRefine e >>= void . evaluate (seSpan e)

evaluate :: Span -> Ir -> Elab LispVal
evaluate _ (IConst v) = return v
evaluate sp ir = start sp $ \cx -> eval cx [] ir

callFunction :: Span -> LispVal -> [LispVal] -> Elab LispVal
callFunction sp f args = start sp $ \cx -> apply cx False (sp, sp) f args

start :: Span -> (Cxt -> Elab LispVal) -> Elab LispVal
start sp m = do
  fsp <- fileSpan sp
  let cx = Cxt (fsFile fsp) fsp [] 0
  ReaderT $ \c -> runReaderT (m cx) c `catch` \(Jump _ sp') ->
    runReaderT (throwCx cx sp' "continuation has expired") c

-- * Errors

here :: Cxt -> Span -> FileSpan
here cx = FileSpan (xFile cx)

-- | Make a message with a backtrace. The position is within a function with the given description.
-- If the position is good then it is where the message is displayed, if possible.
message :: Cxt -> Maybe (FileSpan, Bool, T.Text) -> ErrorLevel -> T.Text -> Elab Diagnostic
message cx pos0 level msg = do
  backtrace <- getOption oBacktrace
  let (pos, related) = foldl frame (pos0, []) (xFrames cx)
      frame (pos', info) (Frame fsp name) = case pos' of
        Nothing -> (Just (fsp, False, name), info)
        Just (sp, good, base) -> let (sp', other) = if good then (sp, fsp) else (fsp, sp) in
          (Just (sp', good, name), (other, base) : info)
      sp0 = spanFrom (xOrigin cx) ((\(fsp, _, _) -> fsp) <$> pos)
  return $ Diagnostic level sp0 msg (if reportActive backtrace level then reverse related else [])

throwPos :: Cxt -> Maybe (Span, Bool) -> T.Text -> Elab a
throwPos cx pos msg =
  message cx ((\(sp, good) -> (here cx sp, good, "error occurred here")) <$> pos) ELError msg >>= throwE

throwCx :: Cxt -> Span -> T.Text -> Elab a
throwCx cx sp = throwPos cx (Just (sp, False))

-- | Check that the program is not in an infinite loop.
heartbeat :: Cxt -> Elab ()
heartbeat cx = do
  getRef cDeadline >>= mapM_ (\t -> currentTime >>= \now -> when (t < now) $ throwPos cx Nothing "timeout")
  limit <- getOption oStackLimit
  when (xDepth cx >= limit) $ throwPos cx Nothing "stack overflow"

-- | The context inside a function. Tail calls reuse the frame of the function that they are in.
enter :: Bool -> Span -> T.Text -> FileRef -> Cxt -> Cxt
enter isTail sp name file cx
  | isTail, _ : _ <- xFrames cx = cx {xFile = file}
  | otherwise = cx {
    xFile = file,
    xFrames = Frame (here cx sp) name : xFrames cx,
    xDepth = xDepth cx + 1 }

enterBuiltin :: Bool -> Span -> Builtin -> Cxt -> Cxt
enterBuiltin isTail sp b cx = enter isTail sp ("(" <> builtinName b <> ")") (xFile cx) cx

deeper :: Int -> Cxt -> Cxt
deeper n cx = cx {xDepth = xDepth cx + n}

-- | The position of the outermost function call, or the given position.
baseSpan :: Cxt -> Span -> FileSpan
baseSpan cx sp = (xOrigin cx) {fsSpan = spanFrom (xOrigin cx) (Just fsp)}
  where fsp = if null (xFrames cx) then here cx sp else frSpan (last (xFrames cx))

-- * Evaluation

eval :: Cxt -> Locals -> Ir -> Elab LispVal
eval cx env = \case
  IConst v -> return v
  ILocal i -> return (env !! i)
  IGlobal sp a -> getGlobal a >>= \case
    Just v -> return v
    Nothing | Just b <- H.lookup a builtins -> return (Proc (Builtin b))
            | otherwise -> throwCx cx sp ("Reference to unbound variable '" <> a <> "'")
  IList sp is -> Annot (here cx sp) . List <$> evalArgs cx env is
  IDottedList is r -> do
    vs <- evalArgs cx env is
    dottedList vs <$> eval (deeper (length vs) cx) env r
  IApp isTail sp1 sp2 f is -> do
    f' <- eval cx env f
    let builtin = case f of IConst v | Proc (Builtin _) <- unannot v -> True; _ -> False
    args <- evalArgs (if builtin then cx else deeper 1 cx) env is
    apply cx isTail (sp1, sp2) f' args
  IIf c t f -> do
    b <- eval cx env c >>= liftIO . truthy
    eval cx env (if b then t else f)
  ILambda c -> (\i -> Proc (Closure (MkClosure i c env))) <$> newId
  IMatch isTail sp e brs -> do
    v <- eval cx env e
    match cx isTail env sp v brs
  ISeq is e -> evalItems cx env is >>= \(env', _) -> eval cx env' e
  IFocus sp is -> focus cx env sp is
  ISetMergeStrategy sp a e -> do
    exists <- H.member a . eLisp <$> getEnv
    unless exists $ throwCx cx sp ("unknown definition '" <> a <> "', cannot set merge strategy")
    s <- eval cx env e >>= liftIO . mergeStrategy
    Undef <$ modifyEnv (\ev -> ev {eLisp = H.adjust (\d -> d {ldMerge = s}) a (eLisp ev)})
  IGlobalDef full sp a doc e -> Undef <$ (eval cx env e >>= globalDef cx full sp a doc)
  IRefine e -> do
    v <- eval cx env e
    Undef <$ refineGoal cx v

evalArgs :: Cxt -> Locals -> [Item] -> Elab [LispVal]
evalArgs cx env is = snd <$> evalItems cx env is

-- | Evaluate items in sequence. The result is the final scope and the values of the expressions.
evalItems :: Cxt -> Locals -> [Item] -> Elab (Locals, [LispVal])
evalItems _ env [] = return (env, [])
evalItems cx env (i : is) = case i of
  Eval e -> do
    v <- eval cx env e
    fmap (v :) <$> evalItems (deeper 1 cx) env is
  Do e -> eval cx env e >> evalItems cx env is
  Def e -> eval cx env e >>= \v -> evalItems cx (v : env) is
  DefRef -> newRef Undef >>= \r -> evalItems cx (Ref r : env) is
  DefRec n e -> do
    v <- eval cx env e
    forM_ (asRef (env !! n)) (`setLispRef` v)
    evalItems cx (v : env) is

globalDef :: Cxt -> Span -> Span -> Atom -> Maybe T.Text -> LispVal -> Elab ()
globalDef cx full sp a doc v0 = do
  old <- H.lookup a . eLisp <$> getEnv
  v <- case old of
    Just d | Just s <- ldMerge d -> merge cx full (Just s) (ldValue d) v0
    _ -> return v0
  when (isDefStrict v) $ modifyEnv $ \env -> case H.lookup a (eLisp env) of
    Nothing -> env {
      eStmts = eStmts env Q.|> GlobalS a,
      eLisp = H.insert a (LispData (Just (here cx sp, full)) doc v Nothing) (eLisp env) }
    Just d -> env {eLisp = H.insert a d {ldValue = v, ldDoc = maybe (ldDoc d) Just doc} (eLisp env)}

-- * Function application

-- | Call a function, given the position of the application and of the function.
apply :: Cxt -> Bool -> (Span, Span) -> LispVal -> [LispVal] -> Elab LispVal
apply cx isTail sps@(sp1, sp2) f args = do
  heartbeat cx
  liftIO (unwrap f) >>= \case
    Proc p -> do
      let spec = procSpec p
      unless (validArity spec (length args)) $ throwCx cx sp1 (arityError spec)
      case p of
        Builtin b -> callBuiltin cx isTail sps b args
        Closure (MkClosure _ c env) -> do
          let name = maybe "[fn]" (\a -> "(" <> a <> ")") (codeName c)
              env' = case codeSpec c of
                Exact _ -> foldl (flip (:)) env args
                AtLeast n -> let (xs, ys) = splitAt n args in List ys : foldl (flip (:)) env xs
          eval (enter isTail sp1 name (fsFile (codePos c)) cx) env' (codeBody c)
        MatchCont (Continuation i valid) -> liftIO (readIORef valid) >>= \case
          True -> liftIO $ throwIO (Jump i sp2)
          False -> throwCx cx sp2 "continuation has expired"
        MergeMapProc s | [old, new] <- args -> mergeMap cx sp1 s old new
        MmcCompiler -> throwCx cx sp1 unsupported
        RefineCallback -> case args of
          [pf] -> do
            fsp <- fromMaybe (here cx sp1) <$> liftIO (fspanOf pf)
            tgt <- Ref <$> newMVar Unknown (Just fsp)
            refine cx isTail sp1 [] (RefineProof tgt pf)
          [tgt, pf] -> refine cx isTail sp1 [] (RefineProof tgt pf)
          _ -> throwCx cx sp1 "expected two arguments"
        ProofThunk a -> maybe Undef getProof . (`getThm` a) <$> getEnv
        _ -> return Undef
    _ -> throwCx cx sp1 "not a function, cannot apply"

-- | Call a function that was given as an argument, using its position if it has one.
applyArg :: Cxt -> Bool -> (Span, Span) -> LispVal -> [LispVal] -> Elab LispVal
applyArg cx isTail (sp1, sp2) f args = do
  sp <- maybe sp2 fsSpan <$> liftIO (fspanOf f)
  apply cx isTail (sp1, sp) f args

-- * Pattern matching

match :: Cxt -> Bool -> Locals -> Span -> LispVal -> [Branch] -> Elab LispVal
match cx _ _ sp v [] = display v >>= \s -> throwCx cx sp ("match failed: " <> s)
match cx isTail env sp v (Branch n pat hasCont body : brs) = do
  vars <- liftIO $ VM.replicate n Undef
  ok <- matchPattern (deeper 2 cx) env vars pat v
  if | not ok -> next
     | not hasCont -> bind vars >>= \env' -> eval cx env' body
     | otherwise -> do
       i <- newId
       valid <- liftIO $ newIORef True
       env' <- bind vars
       let run = Just <$> eval (deeper 1 cx) (Proc (MatchCont (Continuation i valid)) : env') body
       r <- ReaderT $ \c -> runReaderT run c `catch` \e@(Jump j _) -> do
         writeIORef valid False
         if i == j then return Nothing else throwIO e
       maybe next return r
  where
  next = match cx isTail env sp v brs
  bind vars = liftIO $ VM.foldl (flip (:)) env vars

matchPattern :: Cxt -> Locals -> VM.IOVector LispVal -> Pattern -> LispVal -> Elab Bool
matchPattern cx env vars = go where
  go p v = case p of
    PSkip -> return True
    PFail -> return False
    PVar i -> True <$ liftIO (VM.write vars i v)
    PEqVar i -> liftIO $ VM.read vars i >>= eqLisp v
    PMVarAny -> test $ \case MVar _ _ -> True; _ -> False
    PMVarUnknown -> test $ \case MVar _ t -> isNothing (targetSort t); _ -> False
    PMVar p1 p2 -> value >>= \case
      MVar _ (BoundVar s) -> go p1 (Atom s) &&& go p2 (Bool True)
      MVar _ (RegVar s) -> go p1 (Atom s) &&& go p2 (Bool False)
      _ -> return False
    PGoal p' -> value >>= \case
      Goal ty -> go p' ty
      _ -> return False
    PAtom a -> test $ \case Atom b -> a == b; _ -> False
    PString s -> test $ \case String t -> s == t; _ -> False
    PBool b -> test $ \case Bool c -> b == c; _ -> False
    PNumber n -> test $ \case Number m -> n == m; _ -> False
    PUndef -> test $ \case Undef -> True; _ -> False
    PQExprAtom a -> value >>= \case
      Atom b -> return (a == b)
      List [e] -> (== Just a) <$> liftIO (asAtom e)
      _ -> return False
    PDottedList ps r -> liftIO (takeList (length ps) v) >>= \case
      Just (es, e) -> allM id (zipWith go ps es) &&& go r e
      Nothing -> return False
    PList ps rest -> liftIO (takeList (length ps) v) >>= \case
      Just (es, e) -> liftIO (maybe (isNil e) (`listAtLeast` e) rest) &&& allM id (zipWith go ps es)
      Nothing -> return False
    PAnd ps -> allM id [go p' v | p' <- ps]
    POr ps -> foldr (\p' r -> go p' v >>= \b -> if b then return True else r) (return False) ps
    PNot p' -> not <$> go p' v
    PTest sp f -> do
      f' <- eval cx env f
      apply cx False (sp, sp) f' [v] >>= liftIO . truthy
    where
    value = liftIO (unwrap v)
    test f = f <$> value

-- | Split a list after the given number of elements.
takeList :: Int -> LispVal -> IO (Maybe ([LispVal], LispVal))
takeList 0 v = return $ Just ([], v)
takeList n v = uncons v >>= \case
  Just (e, v') -> fmap (\(es, r) -> (e : es, r)) <$> takeList (n - 1) v'
  Nothing -> return Nothing

-- * Merging

-- | Combine an old and a new value of a global definition.
applyMerge :: Span -> Maybe MergeStrategy -> LispVal -> LispVal -> Elab LispVal
applyMerge sp s old new = start sp $ \cx -> merge cx sp s old new

merge :: Cxt -> Span -> Maybe MergeStrategy -> LispVal -> LispVal -> Elab LispVal
merge cx sp s old new = case s of
  Nothing -> return new
  Just (MergeAtomMap s') -> mergeMap cx sp s' old new
  Just (MergeCustom f) -> apply cx False (sp, sp) f [old, new]

mergeMap :: Cxt -> Span -> Maybe MergeStrategy -> LispVal -> LispVal -> Elab LispVal
mergeMap cx sp s old new = liftIO (unwrap new) >>= \case
  Undef -> return old
  AtomMap m | H.null m -> return old
            | otherwise -> liftIO (unwrap old) >>= \case
    AtomMap m0 -> do
      let conflicts = if isNothing s then H.empty else H.intersection m m0
          cx' = enterBuiltin False sp MergeMap cx
      -- The new value is the first argument, like in mm0-rs
      merged <- H.traverseWithKey (\k v -> merge cx' sp s v (m0 H.! k)) conflicts
      let result = AtomMap (H.unions [merged, m, m0])
      updated <- liftIO $ modifyMap (const (merged `H.union` m `H.union` m0)) old
      return $ if updated then old else result
    _ -> throwCx cx sp "merge-map: not an atom-map"
  _ -> throwCx cx sp "merge-map: not an atom map"

-- | Change a map that is in a mutable reference. The result is false if there is no reference.
modifyMap :: (AtomMap -> AtomMap) -> LispVal -> IO Bool
modifyMap f v = case unannot v of
  Ref r -> readIORef (refCell r) >>= \v' -> case v' of
    _ | Just _ <- asRef v' -> modifyMap f v'
    _ | AtomMap m <- unannot v' -> True <$ writeIORef (refCell r) (AtomMap (f m))
    _ -> return False
  _ -> return False

-- * Tactics

-- | Run a proof elaboration task until it has a result, and call functions that it needs.
refine :: Cxt -> Bool -> Span -> [Task] -> State -> Elab LispVal
refine cx isTail sp tasks st = tryE (runRefine (fsSpan (xOrigin cx)) tasks st) >>= \case
  Left e -> throwPos cx (Just (dSpan e, True)) (dMessage e)
  Right (Done v) -> v <$ cleanMVars
  Right (ExtraArgs tgt e es tasks') -> do
    f <- fromMaybe (Proc (Builtin RefineExtraArgs)) <$> getGlobal "refine-extra-args"
    resume (CoerceTo tgt : tasks') f (Proc RefineCallback : tgt : e : es)
  Right (CallProc tgt f tasks') -> resume tasks' f [Proc RefineCallback, tgt]
  where
  cx' = enterBuiltin isTail sp Refine cx
  resume tasks' f args = do
    v <- apply (deeper 1 cx') False (sp, sp) f args
    refine cx' True sp tasks' (Return v)

-- | Use a value to close the current goals, if it is not @#undef@.
refineGoal :: Cxt -> LispVal -> Elab ()
refineGoal cx v = do
  def <- liftIO $ isDef v
  when def $ do
    sp <- spanOf (xOrigin cx) v
    gs <- toList <$> takeGoals
    void $ refine cx False sp [] (Goals gs [v])

focus :: Cxt -> Locals -> Span -> [Item] -> Elab LispVal
focus cx env0 sp is0 = toList <$> getLocal lcGoals >>= \case
  [] -> throwCx cx sp "no goals"
  g : gs -> do
    modifyLocal $ \lc -> lc {lcGoals = Q.singleton g}
    items env0 is0
    -- Goals are not checked if there are definitions, like in mm0-rs
    unless (any isDefinition is0) close
    Undef <$ setGoals gs
  where
  cx1 = deeper 1 cx
  isDefinition = \case Eval _ -> False; _ -> True
  items _ [] = return ()
  items env (i : is) = case i of
    Eval e -> eval cx1 env e >>= refineGoal cx1 >> items env is
    _ -> evalItems cx1 env [i] >>= \(env', _) -> items env' is
  close = do
    closer <- getLocal lcCloser
    def <- liftIO $ isDef closer
    goals <- toList <$> getLocal lcGoals
    if | def -> void $ apply cx1 False (sp, sp) closer []
       | null goals -> return ()
       | otherwise -> do
         st <- showState
         _ <- takeGoals
         forM_ goals $ \g -> do
           ty <- liftIO (goalType g) >>= maybe (return "") pretty
           gsp <- spanOf (here cx sp) g
           report $ errorAt gsp ("|- " <> ty)
         throwCx cx sp ("focused goal has not been solved\n\n" <> st)

-- | Show the hypotheses and goals.
showState :: Elab T.Text
showState = do
  lc <- getRef cLocal
  hyps <- forM (toList (lcProofOrder lc)) $ \(a, ty, _) -> (\s -> a <> ": " <> s <> "\n") <$> pretty ty
  goals <- forM (toList (lcGoals lc)) $ \g -> liftIO (goalType g) >>=
    maybe (return "") (fmap (\s -> "|- " <> s <> "\n") . pretty)
  return $ T.concat (hyps ++ goals)

-- * Declarations

-- | The dummy variables and proof of a theorem.
getProof :: Thm -> LispVal
getProof t = case thKind t of
  Theorem (Just pr) -> List [dummiesToLisp (proofDummies pr), proofToLisp names heap (prHead pr)]
    where heap = heapToLisp (proofToLisp names) (argNames (thArgs t)) (prHeap pr)
  _ -> Atom ":sorry"
  where names = fst <$> thHyps t

getDecl :: Env -> Atom -> LispVal
getDecl env x = case H.lookup x (eDecls env) of
  Nothing -> Undef
  Just (TermD t) -> List $
    [Atom (case tKind t of TermDecl -> "term"; _ -> "def"), Atom x, bindersToLisp (tArgs t),
     List [Atom s, List (Atom <$> selectDeps ds (boundVars (tArgs t)))]] ++
    case tKind t of
      DefDecl (Just v) -> [vis (tVis t), dummiesToLisp (exprDummies v), defToLisp (tArgs t) v]
      _ -> []
    where (s, ds) = tRet t
  Just (ThmD t) -> List $
    [Atom (case thKind t of Axiom -> "axiom"; _ -> "theorem"), Atom x, bindersToLisp (thArgs t),
     List [List [Atom (fromMaybe "_" h), e] | ((h, _), e) <- zip (thHyps t) hyps], ret] ++
    case thKind t of
      Theorem _ -> [vis (thVis t), Proc (ProofThunk x)]
      Axiom -> []
    where (hyps, ret) = instantiate t (argNames (thArgs t))
  where
  vis :: Modifiers -> LispVal
  vis m | S.member Pub m = Atom "pub"
        | S.member Abstract m = Atom "abstract"
        | S.member Local m = Atom "local"
        | otherwise = List []

-- * Builtin functions

callBuiltin :: Cxt -> Bool -> (Span, Span) -> Builtin -> [LispVal] -> Elab LispVal
callBuiltin cx isTail sps@(sp1, _) b args = case (b, args) of
  (Display, [s]) -> string s >>= info . decode
  (Error, [s]) -> string s >>= throw . decode
  (Print, [v]) -> display v >>= info
  (ReportAt, [l, pos, s]) -> do
    level <- atomOf l >>= \case
      Just "error" -> return ELError
      Just "warn" -> return ELWarning
      Just "info" -> return ELInfo
      _ -> throw "expected 'error, 'warn, or 'info"
    FileSpan file sp <- liftIO (fspanOf pos) >>= maybe (throw "expected a span") return
    when (file == xFile cx) $ do
      msg <- decode <$> string s
      backtrace <- liftIO $ asBool pos
      if backtrace == Just True then message cx (Just (here cx sp, True, "(report-at)")) level msg >>= report
        else report $ Diagnostic level sp msg []
    undef
  (BeginFn, _) -> return $ if null args then Undef else last args
  (Apply, f : es) -> do
    (es', r) <- liftIO $ elements (last es)
    nil <- liftIO $ isNil r
    unless nil $ display (last es) >>= \s -> throw ("apply: last argument is not a list: " <> s)
    applyArg cx isTail sps f (init es ++ es')

  (Add, _) -> number . sum =<< mapM int args
  (Mul, _) -> number . product =<< mapM int args
  (Pow, []) -> number 1
  (Pow, _) -> do
    let power n e = do
          when (n < 0 || n >= 2 ^ (32 :: Int)) $ throw "exponent out of range"
          (^ n) <$> int e
    (n, es) <- maybe undefinedList return (unsnocList args)
    int n >>= \n' -> foldM power n' (reverse es) >>= number
  (Max, _) -> number . maximum =<< mapM int args
  (Min, _) -> number . minimum =<< mapM int args
  (Sub, [e]) -> number . negate =<< int e
  (Sub, _) -> arith (-)
  (Div, _) -> arith $ \n a -> if a == 0 then 0 else quot n a
  (Mod, _) -> arith $ \n a -> if a == 0 then n else rem n a
  (Lt, _) -> compareInts (<)
  (Le, _) -> compareInts (<=)
  (Gt, _) -> compareInts (>)
  (Ge, _) -> compareInts (>=)
  (NumEq, _) -> compareInts (==)
  (Shl, _) -> shiftInts id
  (Shr, _) -> shiftInts negate
  (BAnd, _) -> number . foldl (.&.) (-1) =<< mapM int args
  (BOr, _) -> number . foldl (.|.) 0 =<< mapM int args
  (BXor, _) -> number . foldl xor 0 =<< mapM int args
  (BNot, _) -> number . complement . foldl (.&.) (-1) =<< mapM int args

  (Equal, e : es) -> liftIO $ Bool <$> allM (eqLisp e) es
  (ToString, [e]) -> String <$> toBytes e
  (StringToAtom, [e]) -> Atom . decode <$> string e
  (StringAppend, _) -> String . B.concat <$> mapM toBytes args
  (StringLen, [e]) -> number . toInteger . B.length =<< string e
  (StringNth, [i, e]) -> do
    n <- index "" i
    s <- string e
    when (n >= B.length s) $
      throw ("index out of range: index " <> showT n <> ", length " <> showT (B.length s))
    number (toInteger (B.index s n))
  (Substr, [i, j, e]) -> do
    m <- index "start " i
    n <- index "end " j
    when (m > n) $ throw ("start " <> showT m <> " > end " <> showT n)
    s <- string e
    when (n > B.length s) $
      throw ("index out of range: end " <> showT n <> ", length " <> showT (B.length s))
    return $ String $ B.take (n - m) (B.drop m s)
  (StringToList, [e]) -> List . map (Number . toInteger) . B.unpack <$> string e
  (ListToString, [e]) -> do
    (es, r) <- liftIO $ elements e
    cs <- forM es $ \c -> int c >>= \n ->
      if n < 0 || n > 255 then throw ("character out of range: " <> showT n) else return (fromInteger n)
    nil <- liftIO $ isNil r
    unless nil $ display e >>= \s -> throw ("list->string: not a list: " <> s)
    return $ String $ B.pack cs

  (Not, _) -> liftIO $ Bool . not <$> anyM truthy args
  (And, _) -> liftIO $ Bool <$> allM truthy args
  (Or, _) -> liftIO $ Bool <$> anyM truthy args
  (ListFn, _) -> return $ List args
  (Cons, []) -> return $ List []
  (Cons, _) -> do
    (r, es) <- maybe undefinedList return (unsnocList args)
    nil <- liftIO $ isNil r
    return $ if | null es -> r
                | nil -> List es
                | otherwise -> dottedList es r
  (Head, [e]) -> fst <$> split "evaluating 'hd ()'" e
  (Tail, [e]) -> snd <$> split "evaluating 'tl ()'" e
  (Nth, [i, e]) -> do
    n <- maybe (throw "expected a number") return =<< integer i
    (es, r) <- liftIO $ elements e
    nil <- liftIO $ isNil r
    case if n < 0 then [] else drop (fromInteger (min n (toInteger (maxBound :: Int)))) es of
      e' : _ -> return e'
      [] | nil -> undef
         | otherwise -> display r >>= \s -> throw ("expected a list, got " <> s)
  (Map, [f]) -> applyArg cx isTail sps f []
  (Map, f : ls) -> mapLists (enterBuiltin isTail sp1 Map cx) f ls

  (IsBool, [e]) -> test e $ \case Bool _ -> True; _ -> False
  (IsAtom, [e]) -> test e $ \case Atom _ -> True; _ -> False
  (IsPair, [e]) -> liftIO $ Bool <$> atLeast 1 e
  (IsNull, [e]) -> liftIO $ Bool <$> isNil e
  (IsNumber, [e]) -> test e $ \case Number _ -> True; _ -> False
  (IsString, [e]) -> test e $ \case String _ -> True; _ -> False
  (IsProc, [e]) -> liftIO $ Bool <$> isProc e
  (IsDef, [e]) -> liftIO $ Bool <$> isDef e
  (IsRef, [e]) -> return $ Bool $ isJust $ asRef e
  (IsAtomMap, [e]) -> test e $ \case AtomMap _ -> True; _ -> False
  (IsMVar, [e]) -> liftIO $ Bool <$> isMVar e
  (IsGoal, [e]) -> liftIO $ Bool <$> isGoal e

  (NewRef, _) -> Ref <$> newRef (fromMaybe Undef (listToMaybe args))
  (GetRef, [r]) -> ref r >>= liftIO . readIORef . refCell
  (SetRef, [r, v]) -> ref r >>= (`setLispRef` v) >> undef
  (SetWeak, [r, v]) -> ref r >>= (`setLispRef` v) >> return v
  (CopySpan, [from, e]) -> maybe e (`respan` e) <$> liftIO (fspanOf from)
  (StackSpan, [i]) -> do
    n <- maybe (throw "expected a number") return =<< integer i
    let frames = if n < 0 then [] else drop (fromInteger (min n 1000000)) (xFrames cx)
    return $ maybe Undef ((`Annot` Undef) . frSpan) (listToMaybe frames)
  (Async, f : es) -> applyArg cx isTail sps f es

  (NewAtomMap, _) -> do
    m <- foldM mapEntry H.empty args
    Ref <$> newRef (AtomMap m)
  (Lookup, m : k : rest) -> key k >>= \case
    Nothing -> undef
    Just a -> liftIO (unwrap m) >>= \case
      AtomMap m' | Just v <- H.lookup a m' -> return v
                 | otherwise -> do
        let v = fromMaybe Undef (listToMaybe rest)
        fn <- liftIO $ isProc v
        if fn then applyArg cx isTail sps v [] else return v
      _ -> display m >>= \s -> throw ("not an atom map: " <> s)
  (Insert, m : k : rest) -> insert "expected a mutable map" m k rest
  (InsertNew, m : k : rest) -> liftIO (unwrap m) >>= \case
    AtomMap _ | isNothing (asRef m) -> expectKey k >> undef
    _ -> insert "expected a map" m k rest
  (MergeMap, []) -> return $ Proc $ MergeMapProc Nothing
  (MergeMap, [s]) -> Proc . MergeMapProc <$> liftIO (mergeStrategy s)
  (MergeMap, [old, new]) -> mergeMap cx sp1 Nothing old new
  (MergeMap, [s, old, new]) -> liftIO (mergeStrategy s) >>= \s' -> mergeMap cx sp1 s' old new
  (MergeMap, _) -> throw "merge-map: expected 0 to 3 arguments"

  (SetTimeout, [e]) -> do
    n <- maybe (throw "expected a number") return =<< integer e
    modifyOptions $ \o -> o {oTimeout = n * 1000000 <$ guard (n > 0 && n < 2 ^ (64 :: Int))}
    resetTimeout
    undef
  (SetStackLimit, [e]) -> do
    n <- maybe (throw "expected a number") return =<< integer e
    let limit = if n < 0 || n > toInteger (maxBound :: Int) then maxBound else fromInteger n
    modifyOptions $ \o -> o {oStackLimit = limit}
    undef

  (NewMVar, _) -> do
    tgt <- case args of
      [] -> return Unknown
      [s, bd] -> do
        s' <- atom s
        liftIO (asBool bd) >>= \case
          Just True -> return $ BoundVar s'
          Just False -> return $ RegVar s'
          Nothing -> throw "expected a bool"
      _ -> invalid
    Ref <$> newMVar tgt (Just (here cx sp1))
  (PrettyPrint, [e]) -> String . encode <$> pretty e
  (NewGoal, [e]) -> return $ Annot (here cx sp1) (Goal e)
  (GoalType, [e]) -> liftIO (goalType e) >>= maybe (throw "expected a goal") return
  (InferType, [e]) -> tryE (inferType sp1 e) >>= either (throw . dMessage) return
  (InferSort, [e]) -> tryE (inferTarget sp1 e) >>=
    either (throw . dMessage) (return . maybe Undef Atom . targetSort)
  (GetMVars, _) -> List . map Ref . toList <$> getLocal lcMVars
  (GetGoals, _) -> List . toList <$> getLocal lcGoals
  (SetGoals, _) -> setGoals args >> undef
  (SetCloseFn, _) -> do
    let e = fromMaybe Undef (listToMaybe args)
    ok <- liftIO $ (||) <$> isProc e <*> (not <$> isDef e)
    unless ok $ throw "expected a procedure"
    modifyLocal $ \lc -> lc {lcCloser = e}
    undef
  (LocalCtx, _) -> List . map (\(a, _, _) -> Atom a) . toList <$> getLocal lcProofOrder
  (ToExpr, [e]) -> do
    gs <- toList <$> takeGoals
    refine cx isTail sp1 [DeferGoals gs] (RefineExpr Unknown e)
  (Refine, _) -> do
    gs <- toList <$> takeGoals
    refine cx isTail sp1 [] (Goals gs args)
  (Have, x : es) -> have x es
  (Stat, _) -> showState >>= info

  (GetDecl, [x]) -> getDecl <$> getEnv <*> atom x
  (OnDecls, [f]) -> do
    sp <- maybe (snd sps) fsSpan <$> liftIO (fspanOf f)
    let cx' = enterBuiltin isTail sp1 OnDecls cx
        go i = Q.lookup i . eStmts <$> getEnv >>= \case
          Nothing -> undef
          Just s -> do
            forM_ (declValue s) $ \v -> apply cx' False (sp1, sp) f [v]
            go (i + 1)
    go 0
  (AddDecl, k : es) -> atom k >>= \case
    a | a `elem` ["term", "def"] -> addTerm (baseSpan cx sp1) es >> undef
      | a `elem` ["axiom", "theorem"] -> theorem es
      | otherwise -> throw ("invalid declaration type '" <> a <> "'")
  (AddTerm, _) -> addTerm (baseSpan cx sp1) args >> undef
  (AddThm, _) -> theorem args
  (GetDoc, _) -> do
    (kind, a) <- case args of
      [a] -> ("_", ) <$> atom a
      [k, a] -> (,) <$> atom k <*> atom a
      _ -> invalid
    env <- getEnv
    let docs = [doc | (kinds, _, doc) <- docLocations a env, kind `elem` kinds, Just _ <- [doc]]
    unless (kind `elem` docKinds) invalid
    return $ maybe Undef (String . encode) $ join $ listToMaybe docs
  (SetDoc, _) -> do
    (kind, a', v) <- case args of
      [a, v] -> return ("_", a, v)
      [k, a, v] -> (, a, v) <$> atom k
      _ -> invalid
    a <- atom a'
    def <- liftIO $ isDef v
    doc <- if def then Just . decode <$> string v else return Nothing
    unless (kind `elem` docKinds) invalid
    env <- getEnv
    case [set | (kinds, set, _) <- docLocations a env, kind `elem` kinds] of
      set : _ -> modifyEnv (const (set doc)) >> undef
      [] -> throw ("could not find declaration named " <> a <> " in namespace " <> kind)
  (NewDummy, _) -> do
    when (length args > 2) $ throw "expected 1 or 2 arguments"
    vars <- getLocal lcVars
    (x, s) <- case args of
      [x, s] -> (, s) <$> atom x
      _ -> return (freshVar vars, fromMaybe Undef (listToMaybe args))
    sorts <- eSorts <$> getEnv
    s' <- atomOf s >>= maybe (throw "expected a sort") return . (>>= \a -> a <$ guard (H.member a sorts))
    modifyLocal $ \lc -> lc {lcVars = H.insert x (LocalVar True (InferBound s' False)) (lcVars lc)}
    return $ Atom x

  (SetReporting, _) -> do
    f <- reportMode
    modifyOptions (\o -> o {oReporting = f (oReporting o)}) >> undef
  (SetBacktrace, _) -> do
    f <- reportMode
    modifyOptions (\o -> o {oBacktrace = f (oBacktrace o)}) >> undef
  (CheckProofs, [e]) -> bool e >>= \x -> modifyOptions (\o -> o {oCheckProofs = x}) >> undef
  (WarnUnnecessaryParens, [e]) -> bool e >>= \x -> modifyOptions (\o -> o {oCheckParens = x}) >> undef
  (WarnUnusedVars, [e]) -> bool e >>= \x -> modifyOptions (\o -> o {oUnusedVars = x}) >> undef
  (RefineExtraArgs, _ : e : es) -> if null es then return e else throw "too many arguments"
  (EvalString, _) -> String <$> evalString (here cx sp1) args
  (MmcInit, _ : _ : _) -> throw "too many arguments"
  (MmcInit, args') -> do
    env <- getEnv
    mapM_ throw (missingPredef env)
    forM_ args' $ \m -> do
      undeclared <- liftIO (unwrap m) >>= \case
        AtomMap m' -> return (undeclaredPredefs m')
        _ -> display m >>= \s -> throw ("not an atom map: " <> s)
      unless (null undeclared) $ throw ("undeclared predefs: " <> T.intercalate ", " undeclared)
    return (Proc MmcCompiler)
  _ -> throw (arityError (builtinSpec b))
  where
  undef = return Undef
  name = "(" <> builtinName b <> ")"
  throw :: T.Text -> Elab a
  throw msg = message cx (Just (here cx sp1, False, name)) ELError msg >>= throwE
  invalid :: Elab a
  invalid = throw "invalid arguments"
  undefinedList :: Elab a
  undefinedList = throw (arityError (AtLeast 1))
  info msg = do
    message cx (Just (here cx sp1, False, builtinName b)) ELInfo msg >>= report
    undef
  number = return . Number
  test e f = Bool . f <$> liftIO (unwrap e)
  bool e = liftIO (asBool e) >>= maybe invalid return
  atomOf = liftIO . asAtom
  atom e = atomOf e >>= maybe (throw "expected an atom") return
  ref r = maybe (display r >>= \s -> throw ("not a ref-cell: " <> s)) return (asRef r)

  integer e = (\case Number n -> Just n; _ -> Nothing) <$> liftIO (unwrap e)
  int e = integer e >>= maybe (display e >>= \s -> throw ("expected a integer, got " <> s)) return
  string e = liftIO (unwrap e) >>= \case
    String s -> return s
    _ -> display e >>= \s -> throw ("expected a string, got " <> s)
  toBytes e = liftIO (unwrap e) >>= \case
    String s -> return s
    Atom a -> return (encode a)
    e' -> encode <$> display e'
  index what e = int e >>= \n ->
    if n < 0 || n > toInteger (maxBound :: Int) then throw ("index out of range: " <> what <> showT n)
      else return (fromInteger n)
  arith f = mapM int args >>= number . foldl1 f
  -- Arguments are only evaluated as numbers until a comparison is false
  compareInts f = case args of
    [] -> return (Bool True)
    e : es -> int e >>= \n -> go n es
    where
    go _ [] = return (Bool True)
    go n (e : es) = int e >>= \m -> if f n m then go m es else return (Bool False)
  shiftInts f = case args of
    [] -> undefinedList
    e : es -> int e >>= \n -> foldM shift1 n es >>= number
    where
    shift1 n e = int e >>= \i ->
      if abs i > toInteger (maxBound :: Int) then throw "shift out of range"
        else return (shift n (fromInteger (f i)))

  split empty e = liftIO (uncons e) >>= \case
    Just r -> return r
    Nothing -> liftIO (isNil e) >>= \nil -> if nil then throw empty
      else display e >>= \s -> throw ("expected a list, got " <> s)

  key e = liftIO (unwrap e) >>= \case
    Atom a -> return $ Just a
    String s -> return $ Just $ decode s
    _ -> return Nothing
  expectKey k = key k >>= maybe (display k >>= \s -> throw ("expected an atom, got " <> s)) return
  mapEntry m e = do
    es <- liftIO (asList e) >>= maybe invalid return
    case es of
      [k] -> (`H.delete` m) <$> expectKey k
      [k, v] -> (\a -> H.insert a v m) <$> expectKey k
      _ -> invalid
  insert err m k rest = do
    a <- expectKey k
    ok <- liftIO $ modifyMap (maybe (H.delete a) (H.insert a) (listToMaybe rest)) m
    unless ok $ throw err
    undef

  have x es = do
    when (length es > 2) invalid
    a <- atom x
    gs <- toList <$> takeGoals
    let cx' = enterBuiltin isTail sp1 Have cx
        frame = maybe (here cx sp1) frSpan (listToMaybe (xFrames cx'))
    pf <- case es of
      [ty, pf] -> refine cx' False sp1 [ProofOf pf, DeferGoals gs] (RefineExpr Unknown ty)
      _ -> do
        sp <- spanOf (here cx sp1) x
        tgt <- newMVar Unknown (Just (here cx sp))
        refine cx' False sp1 [DeferGoals gs] (RefineProof (Ref tgt) (fromMaybe Undef (listToMaybe es)))
    ty <- inferType (fsSpan frame) pf
    modifyLocal $ addProof a ty pf
    undef

  theorem es = do
    let fsp = baseSpan cx sp1
        cx' = enterBuiltin isTail sp1 AddThm cx
    addThm fsp es >>= mapM_ (\(awaiting, f) -> do
      sp <- spanOf fsp f
      pf <- apply cx' False (sp, sp) f []
      finishThm awaiting (maybe fsp frSpan (listToMaybe (xFrames cx'))) pf)
    undef

  mapLists cx' f ls = do
    ls' <- liftIO $ mapM elements ls
    nils <- liftIO $ mapM (isNil . snd) ls'
    let n = length (fst (headOr ([], Undef) ls'))
        rows es | any null es = []
                | otherwise = map (take 1) es : rows (map (drop 1) es)
        args' = map concat (rows (map fst ls'))
    vs <- mapM (apply (deeper 3 cx') False (sp1, sp1) f) args'
    unless (and nils && all ((== n) . length . fst) ls') $ throwCx cx' sp1 "mismatched input length"
    return $ List vs

  reportMode = case args of
    [e] -> bool e >>= \x -> return $ const $ ReportMode x x x
    level : e : _ -> do
      x <- bool e
      atom level >>= \case
        "error" -> return $ \m -> m {rmError = x}
        "warn" -> return $ \m -> m {rmWarn = x}
        "info" -> return $ \m -> m {rmInfo = x}
        s -> throw ("unknown error level '" <> s <> "'")
    _ -> invalid

  declValue = \case
    SortS a -> Just $ List [Atom "sort", Atom a]
    DeclS a -> Just $ Atom a
    _ -> Nothing

headOr :: a -> [a] -> a
headOr a = fromMaybe a . listToMaybe

unsnocList :: [a] -> Maybe (a, [a])
unsnocList [] = Nothing
unsnocList es = Just (last es, init es)

allM, anyM :: Monad m => (a -> m Bool) -> [a] -> m Bool
allM f = foldr (\a b -> f a &&& b) (return True)
anyM f = foldr (\a b -> f a >>= \r -> if r then return True else b) (return False)

-- | The kinds of things that can have documentation, where @_@ is anything.
docKinds :: [Atom]
docKinds = ["_", "lisp", "term", "def", "axiom", "theorem", "sort"]

-- | The things with a given name, with functions to set their documentation, and the current one.
docLocations :: Atom -> Env -> [([Atom], Maybe T.Text -> Env, Maybe T.Text)]
docLocations a env = catMaybes [
  (\d -> (["_", "lisp"], \doc -> env {eLisp = H.insert a d {ldDoc = doc} (eLisp env)}, ldDoc d)) <$>
    H.lookup a (eLisp env),
  (\d -> (["_", "term", "def", "axiom", "theorem"],
    \doc -> env {eDecls = H.insert a (setDoc doc d) (eDecls env)}, declDoc d)) <$> H.lookup a (eDecls env),
  (\s -> (["_", "sort"], \doc -> env {eSorts = H.insert a s {sDoc = doc} (eSorts env)}, sDoc s)) <$>
    H.lookup a (eSorts env)]
  where
  setDoc doc = \case
    TermD t -> TermD t {tDoc = doc}
    ThmD t -> ThmD t {thDoc = doc}
