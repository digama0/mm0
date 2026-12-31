-- | Elaborating files, one statement at a time.
module MM0.Compiler.Elaborator (Config(..), ImportResult(..), elaborate) where

import Control.Exception (try)
import Control.Monad
import Control.Monad.IO.Class
import Control.Monad.Reader (asks, runReaderT)
import qualified Data.ByteString as B
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import Data.IORef
import Data.Maybe
import qualified Data.Map.Strict as M
import qualified Data.Text as T
import GHC.IO.Exception (IOException(..))
import MM0.Compiler.AST
import MM0.Compiler.ElabDecl
import MM0.Compiler.Env hiding (Decl, Sort, Literal)
import qualified MM0.Compiler.Env as E
import MM0.Compiler.Eval
import MM0.Compiler.Import
import MM0.Compiler.InOut
import MM0.Compiler.Lisp (LispVal, isDef)
import qualified MM0.Compiler.Lisp as L
import MM0.Compiler.Monad
import MM0.Compiler.Source

-- | The result of elaborating an imported file. A cycle has the files with the last one first.
data ImportResult = Imported Env | ImportCycle [FileRef]

data Config = Config {
  cfgFile :: FileRef,
  cfgMM0Mode :: Bool,
  cfgOptions :: ElabOptions,
  -- | A counter that is shared by all files.
  cfgUnique :: IORef Int,
  -- | Start to elaborate a file, given its path. The result is the file and an action that waits
  -- until it is finished. This throws an 'IOException' if the file cannot be read.
  cfgImport :: B.ByteString -> IO (FileRef, IO (Maybe ImportResult)) }

type Imports = M.Map Span (FileRef, IO (Maybe ImportResult))

-- | Elaborate a file. The result has the errors in the order that they were found, the
-- environment, and the first import cycle.
elaborate :: Config -> AST -> IO ([Diagnostic], Env, Maybe [FileRef])
elaborate cfg ast = do
  ctx <- newContext (cfgFile cfg) (astSource ast) (cfgMM0Mode cfg) (cfgOptions cfg) (cfgUnique cfg) callFunction
  cycles <- flip runReaderT ctx $ do
    imports <- fmap (M.fromList . catMaybes) $ forM (concatMap nested (astStmts ast)) $ \s ->
      case stKind s of
        Import sp path -> liftIO (try (cfgImport cfg path)) >>= \case
          Right r -> return $ Just (sp, r)
          Left e -> Nothing <$ report (errorAt sp (ioMessage e))
        _ -> return Nothing
    forM (astStmts ast) $ \s -> case stKind s of
      Import sp _ -> elabImport imports sp
      _ -> Nothing <$ reporting () (elabStmt "" (stSpan s) s)
  errs <- readIORef (cErrors ctx)
  env <- readIORef (cEnv ctx)
  return (toList errs, env, listToMaybe (catMaybes cycles))

elabImport :: Imports -> Span -> Elab (Maybe [FileRef])
elabImport imports sp = case M.lookup sp imports of
  Nothing -> return Nothing
  Just (file, wait) -> do
    resetTimeout
    liftIO wait >>= \case
      Nothing -> return Nothing
      Just (Imported env) -> Nothing <$ importEnv sp env
      Just (ImportCycle files) -> Just files <$
        report (errorAt sp ("import cycle: " <> T.intercalate " -> " (fileName <$> file : files)))

-- | Elaborate a statement, with the documentation that was before it.
elabStmt :: T.Text -> Span -> Stmt -> Elab ()
elabStmt doc sp s = resetTimeout >> case stKind s of
  Sort (Name nsp a) mods -> do
    fsp <- fileSpan nsp
    env <- getEnv
    either (throwE . redeclarationError nsp) (modifyEnv . const) $
      addSort (E.Sort a fsp sp doc' mods) env
  Decl d -> elabDecl sp d doc'
  Delimiter ls rs -> modifyEnv $ modifyParser $ addDelimiters ls rs
  SimpleNota n -> elabSimpleNota n
  Coercion t from to -> elabCoercion t from to
  Notation n -> elabGenNota n
  Output k es -> elabOutput (evalLisp False) sp k es
  Input k _ -> elabInput k
  Import _ _ -> return ()
  Do es -> do
    warnMM0 sp "do blocks not allowed"
    zipWithM_ evalAndPrint (doc : repeat "") es
  Annot e s' -> do
    warnMM0 (seSpan e) "annotations not allowed"
    v <- evalLisp False e
    elabStmt doc sp s'
    f <- getGlobal "annotate" >>=
      maybe (throwAt (seSpan e) "define 'annotate' before using annotations") return
    void $ callFunction (seSpan e) f [v, stmtName s']
  DocComment doc2 s' -> elabStmt (if T.null doc then doc2 else doc <> "\n" <> doc2) (stSpan s') s'
  where doc' = doc <$ guard (not (T.null doc))

evalAndPrint :: T.Text -> SExpr -> Elab ()
evalAndPrint doc e = do
  v <- evalDoc True doc e
  def <- liftIO $ isDef v
  when def $ display v >>= report . infoAt (seSpan e)

-- | The name of a declaration, which is given to @annotate@.
stmtName :: Stmt -> LispVal
stmtName s = case stKind s of
  Annot _ s' -> stmtName s'
  Decl d -> L.Atom (nText (dName d))
  Sort x _ -> L.Atom (nText x)
  _ -> L.Bool False

-- * Notations

getTermE :: Name -> Elab Term
getTermE (Name sp a) = (`getTerm` a) <$> getEnv >>= maybe (throwAt sp "term not declared") return

checkArity :: Name -> Int -> Elab ()
checkArity (Name sp a) n = getEnv >>= \env -> liftEither $ checkTermArgs env sp a n

elabConst :: Name -> Prec -> Elab ()
elabConst (Name sp tk) p = do
  when (tk `elem` ["(", ")"]) $ throwAt sp "parentheses are not allowed in notations"
  fsp <- fileSpan sp
  addNotation sp "constant already declared with a different precedence" (addConst tk fsp p)

addNotation :: Span -> T.Text -> AddNota -> Elab ()
addNotation sp msg f = f . eParser <$> getEnv >>= \case
  Right pe -> modifyEnv $ \env -> env {eParser = pe}
  Left (old, _) -> throwE $ errorWith sp msg [(old, "declared here")]

-- | Add a notation for a term, which starts with a constant or has it as its first infix constant.
addNota :: Name -> T.Text -> Bool -> Maybe Bool -> Int -> [E.Literal] -> Elab ()
addNota (Name sp t) tk infx rassoc nargs lits = do
  fsp <- fileSpan sp
  addNotation sp ("constant '" <> tk <> "' already declared") $
    (if infx then addInfix else addPrefix) tk (NotaInfo fsp t nargs rassoc lits)

elabSimpleNota :: SimpleNota -> Elab ()
elabSimpleNota (MkSimpleNota kind x c p) = do
  nargs <- length . tArgs <$> getTermE x
  let tk = nText (cToken c)
  (rassoc, n, lits) <- case (kind, p) of
    (NKPrefix, _) -> return (True, nargs,
      [VarLit i (if i == nargs - 1 then p else PrecMax) | i <- [0 .. nargs - 1]])
    (NKInfix _, PrecMax) -> throwAt (nSpan x) "max prec not allowed for infix"
    (NKInfix right, Prec i) -> do
      q <- bump True (nSpan x) p
      checkArity x 2
      let (l, r) = if right then (q, Prec i) else (Prec i, q)
      return (right, 2, [VarLit 0 l, ConstLit tk, VarLit 1 r])
  elabConst (cToken c) p
  addNota x tk (kind /= NKPrefix) (Just rassoc) n lits

elabCoercion :: Name -> Name -> Name -> Elab ()
elabCoercion t from to = do
  _ <- getTermE t
  sorts <- eSorts <$> getEnv
  forM_ [from, to] $ \(Name sp s) -> unless (H.member s sorts) $ throwAt sp "sort not declared"
  checkArity t 1
  fsp <- fileSpan (nSpan t)
  env <- getEnv
  liftEither (addCoe (nSpan t) (nText from) (nText to) fsp (nText t) env) >>= modifyEnv . const

-- | Increase a precedence if the condition is true.
bump :: Bool -> Span -> Prec -> Elab Prec
bump False _ p = return p
bump True sp p = case p of
  PrecMax -> throwAt sp "infix constants cannot have prec max"
  Prec n | n >= 0xffffffff -> throwAt sp "precedence out of range"
         | otherwise -> return $ Prec (n + 1)

elabGenNota :: GenNota -> Elab ()
elabGenNota n = do
  let x@(Name sp _) = gnName n
      nargs = length (filter ((/= LDummy) . bKind) (gnBinders n))
  _ <- getTermE x
  checkArity x nargs
  vars <- fmap H.fromList $ forM (zip [0 ..] (gnBinders n)) $ \(i, bi) -> case bKind bi of
    LDummy -> throwAt (binderSpan bi) "dummies not permitted in notation declarations"
    LAnon -> throwAt (binderSpan bi) "all variables must be used in notation declaration"
    _ -> return (maybe "" nText (bLocal bi), i)
  mm0 <- asks cMM0Mode
  when (mm0 && isJust (gnPrec n)) $
    throwAt sp "(MM0 mode) generalized infix precedence specifier not allowed"
  used <- liftIO $ newIORef []
  let
    getVar (Name vsp v) = do
      i <- maybe (throwAt vsp "variable not found") return (H.lookup v vars)
      twice <- elem i <$> liftIO (readIORef used)
      when twice $ throwAt vsp "variable used twice in notation"
      i <$ liftIO (modifyIORef' used (i :))
    constant c = ConstLit (nText (cToken c))
    literals (tk, prec) = go where
      go rassoc [] = return (rassoc, [])
      go rassoc (LConst c p : lits) = do
        elabConst (cToken c) p
        fmap (constant c :) <$> go rassoc lits
      go rassoc (LVar v : lits) = do
        (rassoc', p) <- case lits of
          [] -> case rassoc of
            Just r -> (rassoc, ) <$> bump (not r) (cFormula tk) prec
            Nothing | Just (_, r) <- gnPrec n -> (Just r, ) <$> bump (not r) (cFormula tk) prec
                    | otherwise -> throwAt sp "general infix notation requires explicit associativity"
          LConst c p : _ -> (rassoc, ) <$> bump True (cFormula c) p
          LVar _ : _ -> return (rassoc, PrecMax)
        i <- getVar v
        fmap (VarLit i p :) <$> go rassoc' lits
  (infx, tk, rassoc, lits) <- case gnLits n of
    [] -> throwAt sp "notation requires at least one literal"
    LConst c p : lits -> do
      elabConst (cToken c) p
      (r, lits') <- literals (c, p) (Just True) lits
      return (False, c, r, lits')
    LVar v : _ | mm0 -> throwAt (nSpan v) "(MM0 mode) generalized infix notations not allowed"
    [LVar v] -> throwAt (nSpan v) "notation requires at least one constant"
    LVar _ : LVar v : _ -> throwAt (nSpan v) "notation cannot start with two variables"
    LVar v : LConst c p : lits -> do
      rassoc <- forM (gnPrec n) $ \(q, r) -> do
        when (p /= q) $ throwAt (cFormula c) "notation precedence must match first constant"
        return r
      i <- getVar v
      q <- bump (fromMaybe False rassoc) (cFormula c) p
      elabConst (cToken c) p
      (r, lits') <- literals (c, p) rassoc lits
      return (True, c, Just (fromMaybe False r), VarLit i q : constant c : lits')
  done <- liftIO $ readIORef used
  forM_ (zip [0 ..] (gnBinders n)) $ \(i, bi) ->
    unless (i `elem` done) $ throwAt (binderSpan bi) "variable not used in notation"
  addNota x (nText (cToken tk)) infx rassoc nargs lits

-- | The message for an exception, like the one in Rust.
ioMessage :: IOException -> T.Text
ioMessage e = T.pack (ioe_description e) <> maybe "" (\n -> " (os error " <> L.showT n <> ")") (ioe_errno e)
