-- | The @output string@ command, which evaluates a term to a string.
module MM0.Compiler.InOut (elabOutput, elabInput, evalString, runOutput) where

import Control.Monad
import Control.Monad.Except
import Control.Monad.State.Strict
import Control.Monad.Writer.Strict
import Data.Bits
import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Lazy as BL
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import qualified Data.Sequence as Q
import qualified Data.Text as T
import qualified Data.Vector as V
import Data.Word
import Numeric (showHex)
import MM0.Compiler.AST (Name(..), SExpr(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.LocalContext
import MM0.Compiler.Monad
import MM0.Compiler.Proof
import MM0.Compiler.Source

-- | Check that the terms that make up strings have the right types.
stringTerms :: Env -> Either T.Text StringTerms
stringTerms env = do
  forM_ ["string", "hex", "char"] $ \s ->
    unless (H.member s (eSorts env)) $ Left ("sort '" <> s <> "' not found")
  term "s0" [] "string"
  term "s1" ["char"] "string"
  term "sadd" ["string", "string"] "string"
  term "ch" ["hex", "hex"] "char"
  let digits = [("x" <> T.pack (showHex i ""), i) | i <- [0 .. 15]]
  forM_ digits $ \(x, _) -> term x [] "hex"
  let terms = H.fromList $ [("s0", EmptyString), ("s1", OneChar), ("sadd", Concat), ("ch", Concat)] ++
        [(x, HexDigit i) | (x, i) <- digits]
  return $ if isCons then H.insert "scons" Concat terms else terms
  where
  hasType t args ret = tRet t == (ret, 0) && map snd (tArgs t) == [RegType s 0 | s <- args]
  term x args ret = case getTerm env x of
    Nothing -> Left ("term '" <> x <> "' not found")
    Just t | DefDecl _ <- tKind t -> Left ("def '" <> x <> "' should be a term")
           | hasType t args ret -> Right ()
           | otherwise -> Left ("term '" <> x <> "' has incorrect type, expected: " <>
               T.concat (map (<> " > ") args) <> ret)
  -- scons is optional, and has to be defined as the concatenation of its arguments
  isCons = case getTerm env "scons" of
    Just t | hasType t ["char", "string"] "string", DefDecl (Just (Expr heap e)) <- tKind t ->
      flatten heap e == Just [0, 1 :: Int]
    _ -> False
  flatten heap = go where
    go = \case
      ERef i | i < 2 -> Just [i]
             | otherwise -> go (heap V.! i)
      EApp "s0" [] -> Just []
      EApp "s1" [e] -> go e
      EApp "sadd" [a, b] -> (++) <$> go a <*> go b
      _ -> Nothing

-- | A part of a string, which can be half of a character.
data Part = Hex !Word8 | Str BB.Builder

-- | The output, and the first half of a character that has not been finished.
type Output = StateT (Maybe Word8) (WriterT BB.Builder (Either T.Text))

runParts :: Maybe Word8 -> Output () -> Either T.Text (Maybe Word8, BB.Builder)
runParts h m = (\(((), h'), s) -> (h', s)) <$> runWriterT (runStateT m h)

part :: Output () -> Output Part
part m = lift $ lift $ (\(h, s) -> maybe (Str s) Hex h) <$> runParts Nothing m

writePart :: Part -> Output ()
writePart (Str s) = tell s
writePart (Hex h) = get >>= \case
  Nothing -> put (Just h)
  Just hi -> put Nothing >> tell (BB.word8 (shiftL hi 4 .|. h))

writeNode :: Env -> StringTerms -> V.Vector Part -> ExprNode -> Output ()
writeNode env terms heap = \case
  EDummy _ _ -> throwError "Found dummy variable in string definition"
  ERef i -> writePart (heap V.! i)
  EApp t es -> case H.lookup t terms of
    Just (HexDigit h) -> writePart (Hex h)
    Just _ -> mapM_ (writeNode env terms heap) es
    Nothing | Just (Term {tKind = DefDecl (Just (Expr heap' e))}) <- getTerm env t -> do
                args <- mapM (part . writeNode env terms heap) es
                parts <- writeHeap env terms args heap'
                writeNode env terms parts e
            | otherwise -> throwError "Unknown definition"

writeHeap :: Env -> StringTerms -> [Part] -> Heap ExprNode -> Output (V.Vector Part)
writeHeap env terms args heap = foldM
  (\ps e -> V.snoc ps <$> part (writeNode env terms ps e))
  (V.fromList args) (V.drop (length args) heap)

writeOutput :: Env -> StringTerms -> Heap ExprNode -> [ExprNode] -> Output ()
writeOutput env terms heap es = do
  parts <- writeHeap env terms [] heap
  mapM_ (writeNode env terms parts) es

-- | Get the string terms, which are only checked once.
getStringTerms :: Span -> Elab StringTerms
getStringTerms sp = getRef cStrings >>= \case
  Just ts -> return ts
  Nothing -> do
    ts <- getEnv >>= either (throwAt sp) return . stringTerms
    ts <$ setRef cStrings (Just ts)

-- | Elaborate expressions of type @string@.
elabStrings :: FileSpan -> [Elab (Span, LispVal)] -> Elab (Heap ExprNode, [ExprNode])
elabStrings fsp es = do
  vals <- forM es $ \m -> do
    (sp, val) <- m
    s <- inferSort sp val
    when (s /= "string") $ throwAt sp ("type error: expected string, got " <> s)
    return val
  lc <- getRef cLocal
  b <- newBuilder fsp lc []
  is <- mapM (addExpr b) vals
  (heap, node) <- buildExprs b
  return (heap, node <$> is)

-- | Elaborate an output command, given a function to evaluate the arguments.
elabOutput :: (SExpr -> Elab LispVal) -> Span -> Name -> [SExpr] -> Elab ()
elabOutput eval sp (Name ksp kind) es
  | kind == "string" = do
    _ <- getStringTerms sp
    fsp <- fileSpan sp
    (heap, es') <- elabStrings fsp
      [eval e >>= \v -> (sp, ) <$> elaborateTerm (seSpan e) True v (RegVar "string") | e <- es]
    modifyEnv $ \env -> env {eStmts = eStmts env Q.|> OutputS (OutputString fsp heap es')}
  | otherwise = throwAt ksp "unsupported output kind"

elabInput :: Name -> Elab ()
elabInput (Name ksp _) = throwAt ksp "unsupported input kind"

-- | Evaluate strings at compile time.
evalString :: FileSpan -> [LispVal] -> Elab B.ByteString
evalString fsp es = do
  terms <- getStringTerms (fsSpan fsp)
  (heap, es') <- elabStrings fsp
    [spanOf fsp e >>= \sp -> (sp, ) <$> elaborateTerm sp False e (RegVar "string") | e <- es]
  env <- getEnv
  either (throwAt (fsSpan fsp)) (return . toBytes . snd) $ runParts Nothing (writeOutput env terms heap es')

toBytes :: BB.Builder -> B.ByteString
toBytes = BL.toStrict . BB.toLazyByteString

-- | Get the result of all of the output commands, or an error and what was written before it.
runOutput :: Env -> (B.ByteString, Maybe (FileSpan, T.Text))
runOutput env = go Nothing mempty [os | OutputS os <- toList (eStmts env)] where
  go _ out [] = (toBytes out, Nothing)
  go h out (OutputString fsp heap es : rest) =
    case stringTerms env >>= \terms -> runParts h (writeOutput env terms heap es) of
      Left e -> (toBytes out, Just (fsp, e))
      Right (h', s) -> go h' (out <> s) rest
