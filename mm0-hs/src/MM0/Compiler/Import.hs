-- | Importing the definitions of other files.
module MM0.Compiler.Import (importEnv) where

import Control.Monad
import Control.Monad.IO.Class
import Control.Monad.Reader (asks)
import Data.Foldable (toList)
import qualified Data.HashMap.Lazy as H
import Data.IORef
import qualified Data.Sequence as Q
import System.IO.Unsafe (unsafeInterleaveIO)
import MM0.Compiler.Env
import MM0.Compiler.Eval
import MM0.Compiler.Lisp
import MM0.Compiler.Monad
import MM0.Compiler.Source

-- | Add everything in another environment to the current one.
importEnv :: Span -> Env -> Elab ()
importEnv sp other = do
  copy <- asks cUnique >>= liftIO . newCopier
  reporting () $ do
    forM_ (toList (eStmts other)) $ \case
      GlobalS a -> forM_ (H.lookup a (eLisp other)) $ importGlobal sp copy a
      s -> getEnv >>= liftEither . mergeStmt sp other s >>= setEnv
    getEnv >>= setEnv . mergeParser sp (eParser other)
  where
  setEnv (env, errs) = modifyEnv (const env) >> mapM_ report errs

importGlobal :: Span -> Copier -> Atom -> LispData -> Elab ()
importGlobal sp copy a d = do
  val <- liftIO $ copyVal copy (ldValue d)
  strategy <- liftIO $ traverse (copyStrategy copy) (ldMerge d)
  let new = d {ldValue = val, ldMerge = strategy}
      set d' env = env {eLisp = H.insert a d' (eLisp env)}
  modifyEnv $ \env -> env {eStmts = eStmts env Q.|> GlobalS a}
  H.lookup a . eLisp <$> getEnv >>= \case
    Just old | Just s <- ldMerge old -> do
      val' <- reporting val $ applyMerge sp (Just s) (ldValue old) val
      modifyEnv $ if isDefStrict val' then set old {ldValue = val'}
        else \env -> env {eLisp = H.delete a (eLisp env)}
    _ -> modifyEnv (set new)

-- * Copying values

-- | Files do not share mutable references with the files that import them, so all references have
-- to be copied. This is done lazily, which works because a file does not change after it is finished.
data Copier = Copier {
  coUnique :: IORef Int,
  coRefs :: IORef (H.HashMap Int LispRef),
  coClosures :: IORef (H.HashMap Int Closure),
  coCode :: IORef (H.HashMap Int Code) }

newCopier :: IORef Int -> IO Copier
newCopier unique = Copier unique <$> newIORef H.empty <*> newIORef H.empty <*> newIORef H.empty

-- | Copy something once. The copy must not be evaluated while it is being made.
memo :: IORef (H.HashMap Int a) -> Int -> IO a -> IO a
memo table i make = H.lookup i <$> readIORef table >>= \case
  Just a -> return a
  Nothing -> do
    a <- make
    atomicModifyIORef' table $ \m -> case H.lookup i m of
      Just a' -> (m, a')
      Nothing -> (H.insert i a m, a)

copyVal :: Copier -> LispVal -> IO LispVal
copyVal c v0 = unsafeInterleaveIO (go v0) where
  go v = case v of
    List es -> List <$> mapM (copyVal c) es
    DottedList es r -> DottedList <$> mapM (copyVal c) es <*> copyVal c r
    Annot fsp e -> Annot fsp <$> copyVal c e
    Proc p -> Proc <$> copyProc c p
    AtomMap m -> AtomMap <$> traverse (copyVal c) m
    Ref r -> Ref <$> copyRef c r
    Goal e -> Goal <$> copyVal c e
    _ -> return v

copyRef :: Copier -> LispRef -> IO LispRef
copyRef c r = memo (coRefs c) (refId r) $
  LispRef <$> nextId (coUnique c) <*> (unsafeInterleaveIO (readIORef (refCell r) >>= copyVal c) >>= newIORef)

copyProc :: Copier -> Proc -> IO Proc
copyProc c = \case
  Closure f -> fmap Closure $ memo (coClosures c) (clId f) $
    MkClosure <$> nextId (coUnique c) <*> copyCode c (clCode f) <*>
      unsafeInterleaveIO (mapM (copyVal c) (clEnv f))
  MatchCont k -> MatchCont . Continuation (contId k) <$> newIORef False
  MergeMapProc s -> MergeMapProc <$> traverse (copyStrategy c) s
  p -> return p

copyStrategy :: Copier -> MergeStrategy -> IO MergeStrategy
copyStrategy c = \case
  MergeAtomMap s -> MergeAtomMap <$> traverse (copyStrategy c) s
  MergeCustom f -> MergeCustom <$> copyVal c f

copyCode :: Copier -> Code -> IO Code
copyCode c f = memo (coCode c) (codeId f) $
  (\i b -> f {codeId = i, codeBody = b}) <$> nextId (coUnique c) <*> copyIr c (codeBody f)

copyIr :: Copier -> Ir -> IO Ir
copyIr c e0 = unsafeInterleaveIO (go e0) where
  ir = copyIr c
  item = \case
    Eval e -> Eval <$> ir e
    Do e -> Do <$> ir e
    Def e -> Def <$> ir e
    DefRef -> return DefRef
    DefRec n e -> DefRec n <$> ir e
  branch b = (\p e -> b {brPattern = p, brBody = e}) <$> pat (brPattern b) <*> ir (brBody b)
  pat = \case
    PMVar p q -> PMVar <$> pat p <*> pat q
    PGoal p -> PGoal <$> pat p
    PDottedList ps p -> PDottedList <$> mapM pat ps <*> pat p
    PList ps n -> (`PList` n) <$> mapM pat ps
    PAnd ps -> PAnd <$> mapM pat ps
    POr ps -> POr <$> mapM pat ps
    PNot p -> PNot <$> pat p
    PTest sp e -> PTest sp <$> ir e
    p -> return p
  go e = case e of
    IConst v -> IConst <$> copyVal c v
    ILocal _ -> return e
    IGlobal _ _ -> return e
    IList sp is -> IList sp <$> mapM item is
    IDottedList is r -> IDottedList <$> mapM item is <*> ir r
    IApp t sp1 sp2 f is -> IApp t sp1 sp2 <$> ir f <*> mapM item is
    IIf b t f -> IIf <$> ir b <*> ir t <*> ir f
    ILambda f -> ILambda <$> copyCode c f
    IMatch t sp x bs -> IMatch t sp <$> ir x <*> mapM branch bs
    ISeq is x -> ISeq <$> mapM item is <*> ir x
    IFocus sp is -> IFocus sp <$> mapM item is
    ISetMergeStrategy sp a x -> ISetMergeStrategy sp a <$> ir x
    IGlobalDef {} -> (\x -> e {gdValue = x}) <$> ir (gdValue e)
    IRefine x -> IRefine <$> ir x
