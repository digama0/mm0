-- | The state of the elaborator, and the monad that it runs in.
module MM0.Compiler.Monad where

import Control.Exception (throwIO, try)
import Control.Monad
import Control.Monad.Reader
import qualified Data.HashMap.Strict as H
import Data.IORef
import qualified Data.Map.Strict as M
import qualified Data.Sequence as Q
import Data.Sequence (Seq, (|>))
import qualified Data.Text as T
import Data.Time.Clock.System
import Data.Word
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Pretty
import MM0.Compiler.Print
import MM0.Compiler.Source

-- * Local context

-- | A constraint on the sort of a variable whose sort is being inferred.
data VarContext = UnknownCtx | ProvableCtx | SortCtx !Atom deriving (Eq, Ord)

-- | What is known about the type of a variable.
data InferSort =
    InferBound { isSort :: !Atom, isUsed :: !Bool }
  | InferReg { isSort :: !Atom, isDeps :: [Atom], isUsed :: !Bool }
  | InferUnknown {
      isSource :: !Span,
      isMustBound :: !Bool,
      isDummy :: !Bool,
      -- | The metavariables to assign when the sort is known, one for each constraint.
      isSorts :: M.Map VarContext LispRef }

-- | A local variable, and whether it is a dummy variable.
data LocalVar = LocalVar { lvDummy :: !Bool, lvType :: !InferSort }

data LocalContext = LocalContext {
  lcVars :: H.HashMap Atom LocalVar,
  -- | The arguments of the declaration in order. Variables with no name also have a type.
  lcVarOrder :: Seq (Span, Maybe Atom, Maybe InferSort),
  lcMVars :: Seq LispRef,
  lcGoals :: Seq LispVal,
  -- | The type and proof of each hypothesis or subproof.
  lcProofs :: H.HashMap Atom (LispVal, LispVal),
  lcProofOrder :: Seq (Atom, LispVal, LispVal),
  lcCloser :: LispVal }

emptyContext :: LocalContext
emptyContext = LocalContext H.empty Q.empty Q.empty Q.empty H.empty Q.empty Undef

-- * Options

-- | Which kinds of messages are enabled.
data ReportMode = ReportMode { rmError, rmWarn, rmInfo :: !Bool }

reportActive :: ReportMode -> ErrorLevel -> Bool
reportActive m = \case
  ELError -> rmError m
  ELWarning -> rmWarn m
  ELInfo -> rmInfo m

data ElabOptions = ElabOptions {
  oCheckProofs :: !Bool,
  oCheckParens :: !Bool,
  oUnusedVars :: !Bool,
  oReporting :: !ReportMode,
  oBacktrace :: !ReportMode,
  -- | The time limit for each statement in nanoseconds.
  oTimeout :: Maybe Integer,
  oStackLimit :: !Int }

defaultOptions :: ElabOptions
defaultOptions = ElabOptions True False True
  (ReportMode True True True) (ReportMode True False False) (Just 5000000000) 1024

-- | The role of the terms that make up strings, for @output string@ commands.
type StringTerms = H.HashMap Atom StringTerm

data StringTerm = EmptyString | OneChar | Concat | HexDigit !Word8

-- * The monad

data Context = Context {
  cFile :: !FileRef,
  cSource :: !Source,
  cMM0Mode :: !Bool,
  cEnv :: !(IORef Env),
  cLocal :: !(IORef LocalContext),
  cErrors :: !(IORef (Seq Diagnostic)),
  cOptions :: !(IORef ElabOptions),
  cDeadline :: !(IORef (Maybe Integer)),
  cUnique :: !(IORef Int),
  -- | The terms used by output commands, once they have been checked.
  cStrings :: !(IORef (Maybe StringTerms)),
  -- | Call a lisp function. This is here because the evaluator depends on everything else.
  cCall :: Span -> LispVal -> [LispVal] -> Elab LispVal }

type Elab = ReaderT Context IO

newContext :: FileRef -> Source -> Bool -> ElabOptions -> IORef Int ->
  (Span -> LispVal -> [LispVal] -> Elab LispVal) -> IO Context
newContext file src mm0 opts unique call =
  Context file src mm0 <$> newIORef emptyEnv <*> newIORef emptyContext <*> newIORef mempty <*>
    newIORef opts <*> newIORef Nothing <*> pure unique <*> newIORef Nothing <*> pure call

throwE :: MonadIO m => Diagnostic -> m a
throwE = liftIO . throwIO

throwAt :: MonadIO m => Span -> T.Text -> m a
throwAt sp = throwE . errorAt sp

tryE :: Elab a -> Elab (Either Diagnostic a)
tryE m = ReaderT $ try . runReaderT m

-- | Report errors instead of throwing them.
reporting :: a -> Elab a -> Elab a
reporting a m = tryE m >>= either (\e -> a <$ report e) return

liftEither :: Either Diagnostic a -> Elab a
liftEither = either throwE return

report :: Diagnostic -> Elab ()
report e = do
  active <- (`reportActive` dLevel e) <$> getOption oReporting
  when active $ modifyRef cErrors (|> e)

-- | In MM0 files, warn about the use of MM1 features.
warnMM0 :: Span -> T.Text -> Elab ()
warnMM0 sp msg = do
  mm0 <- asks cMM0Mode
  when mm0 $ report $ warnAt sp ("(MM0 mode) " <> msg)

fileSpan :: Span -> Elab FileSpan
fileSpan sp = (`FileSpan` sp) <$> asks cFile

getRef :: (Context -> IORef a) -> Elab a
getRef f = asks f >>= liftIO . readIORef

setRef :: (Context -> IORef a) -> a -> Elab ()
setRef f a = asks f >>= \r -> liftIO $ writeIORef r $! a

modifyRef :: (Context -> IORef a) -> (a -> a) -> Elab ()
modifyRef f g = asks f >>= \r -> liftIO $ modifyIORef' r g

getEnv :: Elab Env
getEnv = getRef cEnv

modifyEnv :: (Env -> Env) -> Elab ()
modifyEnv = modifyRef cEnv

getOption :: (ElabOptions -> a) -> Elab a
getOption f = f <$> getRef cOptions

modifyOptions :: (ElabOptions -> ElabOptions) -> Elab ()
modifyOptions = modifyRef cOptions

getLocal :: (LocalContext -> a) -> Elab a
getLocal f = f <$> getRef cLocal

modifyLocal :: (LocalContext -> LocalContext) -> Elab ()
modifyLocal = modifyRef cLocal

-- | Run an action in a different local context, returning the final context.
withLocal :: LocalContext -> Elab a -> Elab (a, LocalContext)
withLocal lc m = do
  old <- getRef cLocal
  setRef cLocal lc
  r <- tryE m
  lc' <- getRef cLocal
  setRef cLocal old
  (, lc') <$> liftEither r

newId :: Elab Int
newId = asks cUnique >>= liftIO . nextId

-- | The counter is shared between all of the files that are being elaborated.
nextId :: IORef Int -> IO Int
nextId r = atomicModifyIORef' r (\n -> (n + 1, n))

currentTime :: MonadIO m => m Integer
currentTime = do
  MkSystemTime s ns <- liftIO getSystemTime
  return $ toInteger s * 1000000000 + toInteger ns

-- | Restart the time limit.
resetTimeout :: Elab ()
resetTimeout = getOption oTimeout >>= \case
  Nothing -> setRef cDeadline Nothing
  Just d -> currentTime >>= \t -> setRef cDeadline (Just $! t + d)

-- * Lisp values

getGlobal :: Atom -> Elab (Maybe LispVal)
getGlobal a = fmap ldValue . H.lookup a . eLisp <$> getEnv

newRef :: LispVal -> Elab LispRef
newRef v = LispRef <$> newId <*> liftIO (newIORef v)

setLispRef :: MonadIO m => LispRef -> LispVal -> m ()
setLispRef r v = liftIO $ writeIORef (refCell r) v

newMVar :: InferTarget -> Maybe FileSpan -> Elab LispRef
newMVar tgt fsp = do
  n <- Q.length <$> getLocal lcMVars
  r <- newRef (maybe id Annot fsp (MVar n tgt))
  modifyLocal $ \lc -> lc {lcMVars = lcMVars lc |> r}
  return r

-- | Forget metavariables that have been assigned, and renumber the others.
cleanMVars :: Elab ()
cleanMVars = do
  mvars <- getLocal lcMVars
  let go acc r = liftIO (readIORef (refCell r)) >>= \v -> case unannot v of
        MVar n tgt -> do
          let i = Q.length acc
          fsp <- liftIO $ fspanOf v
          when (n /= i) $ setLispRef r (maybe id Annot fsp (MVar i tgt))
          return (acc |> r)
        -- This includes metavariables that are assigned to other metavariables
        _ -> return acc
  mvars' <- foldM go Q.empty mvars
  modifyLocal $ \lc -> lc {lcMVars = mvars'}

setGoals :: [LispVal] -> Elab ()
setGoals gs = do
  gs' <- filterM (liftIO . isGoal) gs >>= mapM (\g ->
    maybe (Ref <$> newRef g) (const (return g)) (asRef g))
  modifyLocal $ \lc -> lc {lcGoals = Q.fromList gs'}

-- | Remove all goals from the context and return them.
takeGoals :: Elab (Seq LispVal)
takeGoals = getLocal lcGoals <* modifyLocal (\lc -> lc {lcGoals = Q.empty})

addProof :: Atom -> LispVal -> LispVal -> LocalContext -> LocalContext
addProof a ty p lc = lc {
  lcProofs = H.insert a (ty, p) (lcProofs lc),
  lcProofOrder = lcProofOrder lc |> (a, ty, p) }

-- * Displaying values

display :: LispVal -> Elab T.Text
display v = do
  src <- asks cSource
  liftIO $ printLisp src v

getPretty :: Elab Pretty
getPretty = newPretty <$> getEnv <*> asks cSource

pretty :: LispVal -> Elab T.Text
pretty v = getPretty >>= \p -> liftIO (ppText p v)

displayTarget :: InferTarget -> T.Text
displayTarget = \case
  Unknown -> "?"
  AnyProvable -> "provable"
  BoundVar s -> "{" <> s <> "}"
  RegVar s -> s

-- * Positions

-- | The position of the second argument, if it is inside of the first argument.
spanWithin :: FileSpan -> Maybe FileSpan -> Maybe Span
spanWithin (FileSpan f sp) = \case
  Just (FileSpan f' sp') | f == f' && spStart sp' >= spStart sp -> Just sp'
  _ -> Nothing

spanFrom :: FileSpan -> Maybe FileSpan -> Span
spanFrom fsp = maybe (fsSpan fsp) id . spanWithin fsp

-- | The position of a value, if it was written in the current declaration.
spanOf :: MonadIO m => FileSpan -> LispVal -> m Span
spanOf fsp v = spanFrom fsp <$> liftIO (fspanOf v)

throwOn :: FileSpan -> LispVal -> T.Text -> Elab a
throwOn fsp v msg = spanOf fsp v >>= (`throwAt` msg)

expectAtom :: FileSpan -> LispVal -> Elab Atom
expectAtom fsp v = liftIO (asAtom v) >>= maybe (throwOn fsp v "expected an atom") return
