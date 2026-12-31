-- | Reading proof files in the MMU format.
module MM0.Compiler.ImportMMU (importMMU) where

import Control.Monad
import Control.Monad.Reader (runReaderT)
import Control.Monad.State.Strict
import Data.Bits
import qualified Data.ByteString.Char8 as B
import qualified Data.HashMap.Strict as H
import Data.IORef
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.AddDecl
import MM0.Compiler.AST (Modifier(..), Name(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Monad
import MM0.Compiler.Parser (identRest, isSpace)
import MM0.Compiler.Proof
import MM0.Compiler.Source

-- | The state is the current position.
type Import = StateT Offset Elab

data Var = Arg !Int | DummyVar !Atom
type Vars = H.HashMap Atom Var

data ProofKind = ExprK | ProofK | ConvK deriving (Eq)

-- | Read a file. The result is the environment, and the error if it is incorrect.
importMMU :: FileRef -> Source -> ElabOptions -> IORef Int -> IO (Env, Maybe Diagnostic)
importMMU file src opts unique = do
  ctx <- newContext file src False opts unique $ \_ _ _ -> return Undef
  r <- runReaderT (tryE (evalStateT commands 0)) ctx
  (, either Just (const Nothing) r) <$> readIORef (cEnv ctx) where
  text = srcText src

  -- * Tokens

  whitespace = modify $ \i -> let go s = case B.uncons s of
                                    Just (c, s') | isSpace c -> go s'
                                    _ | "--" `B.isPrefixOf` s -> go (B.drop 1 (B.dropWhile (/= '\n') s))
                                    _ -> s
                              in B.length text - B.length (go (B.drop i text))

  failHere :: T.Text -> Import a
  failHere msg = get >>= \i -> throwAt (Span i i) msg

  isIdent c = identRest c || c `B.elem` "!%&*/:<=>?^~+-.@"

  ident' :: Import (Maybe Name)
  ident' = do
    i <- get
    let s = B.takeWhile isIdent (B.drop i text)
    if B.null s then return Nothing else do
      put (i + B.length s)
      Just (Name (Span i (i + B.length s)) (decode s)) <$ whitespace

  name = ident' >>= maybe (failHere "expecting identifier") return
  ident = nText <$> name

  chr' c = do
    i <- get
    let ok = B.take 1 (B.drop i text) == B.singleton c
    when ok $ put (i + 1) >> whitespace
    return ok

  chr c = do
    i <- get
    ok <- chr' c
    unless ok $ do
      let size = maybe 0 (utf8Size . fst) (B.uncons (B.drop i text))
      throwAt (Span i (i + size)) ("expecting '" <> T.singleton c <> "'")

  utf8Size c | c < '\xC0' || c >= '\xF8' = 1
             | c < '\xE0' = 2
             | c < '\xF0' = 3
             | otherwise = 4

  open = chr '('
  close = chr ')'

  -- | Repeat until a closing parenthesis.
  untilClose :: Import a -> Import [a]
  untilClose m = chr' ')' >>= \case
    True -> return []
    False -> (:) <$> m <*> untilClose m

  -- * Commands

  commands = whitespace >> loop where
    loop = do
      start <- get
      chr' '(' >>= \case
        True -> command start >> loop
        False -> when (start /= B.length text) $ failHere "expected '(' or EOF"

  command start = fmap nText <$> ident' >>= \case
    Just "sort" -> sort start
    Just "term" -> term start False S.empty
    Just "def" -> term start True S.empty
    Just "axiom" -> theorem start False S.empty
    Just "theorem" -> theorem start True (S.singleton Pub)
    Just "local" -> fmap nText <$> ident' >>= \case
      Just "def" -> term start True (S.singleton Local)
      Just "theorem" -> theorem start True S.empty
      _ -> failHere "expecting 'def' or 'theorem'"
    _ -> failHere "expecting command keyword"

  sort start = do
    Name sp x <- name
    mods <- fmap nText <$> ident' >>= modifiers
      [("pure", Pure), ("strict", Strict), ("provable", Provable), ("free", Free)]
    close
    end <- get
    env <- lift getEnv
    either (throwE . redeclarationError sp) (lift . modifyEnv . const) $
      addSort (Sort x (FileSpan file sp) (Span start end) Nothing (S.fromList mods)) env

  -- The modifiers must be in order. An unknown identifier after them is skipped.
  modifiers [] _ = return []
  modifiers ((s, m) : ms) next
    | next /= Just s = modifiers ms next
    | null ms = return [m]
    | otherwise = (m :) <$> (fmap nText <$> ident' >>= modifiers ms)

  sortName msg = ident >>= \s -> do
    env <- lift getEnv
    if H.member s (eSorts env) then return s else failHere msg

  binders :: Import ([VarDecl], Vars, H.HashMap Atom Deps)
  binders = open >> go [] H.empty H.empty 0 where
    go args vars bvs n = chr' ')' >>= \case
      True -> return (reverse args, vars, bvs)
      False -> do
        open
        Name sp x <- name
        s <- sortOr "expecting sort"
        let x' = x <$ guard (x /= "_")
            vars' = maybe id (`H.insert` Arg (length args)) x' vars
        chr' ')' >>= \case
          True -> do
            when (n >= maxBoundVars) $ throwAt sp tooManyBoundVars
            go ((x', BoundType s) : args) vars' (maybe id (`H.insert` bit n) x' bvs) (n + 1)
          False -> do
            ds <- deps bvs
            close
            go ((x', RegType s ds) : args) vars' bvs n

  -- | Like 'sortName', when a missing identifier is also not a sort.
  sortOr msg = ident' >>= \s -> do
    env <- lift getEnv
    maybe (failHere msg) (return . nText) (mfilter ((`H.member` eSorts env) . nText) s)

  deps bvs = open >> foldl (.|.) 0 <$> untilClose (do
    x <- ident
    maybe (failHere "expecting bound variable") return (H.lookup x bvs))

  dummies vars = open >> untilClose (open *> ((,) <$> name <*> sortName "expecting sort") <* close) >>= foldM add vars where
    add m (Name sp x, s)
      | H.member x m = throwAt sp "duplicate variable"
      | otherwise = return (H.insert x (DummyVar s) m)

  term start hasValue vis = do
    Name sp x <- name
    (args, vars, bvs) <- binders
    open
    ret <- (,) <$> sortName "expecting sort" <*> deps bvs
    close
    kind <- if not hasValue then return TermDecl else do
      vars' <- dummies vars
      b <- lift $ newNodeBuilder (FileSpan file sp) args
      i <- expr b vars'
      (heap, node) <- lift $ buildExprs b
      return $ DefDecl (Just (Expr heap (node i)))
    close
    end <- get
    lift $ addPlainDecl sp $ TermD $ Term x 0 (FileSpan file sp) (Span start end) vis Nothing args ret kind

  theorem start isThm vis = do
    Name sp x <- name
    (args, vars, _) <- binders
    b <- lift $ newNodeBuilder (FileSpan file sp) args
    open
    hyps <- untilClose $ if not isThm then (Nothing,) <$> expr b vars else do
      open
      h <- ident
      (h <$ guard (h /= "_"), ) <$> expr b vars <* close
    ret <- expr b vars
    (heap, node) <- lift $ buildExprs b
    kind <- if not isThm then return Axiom else do
      vars' <- dummies vars
      hs <- lift $ forM [(h, i, e) | (i, (Just h, e)) <- zip [0 ..] hyps] $ \(h, i, e) ->
        (h,) <$> addNode b (Hyp i e)
      p <- proof b vars' (H.fromList hs) ProofK
      (pheap, pnode) <- lift $ buildProofs b
      return $ Theorem (Just (MkProof pheap (map (pnode . snd) hs) (pnode p)))
    close
    end <- get
    lift $ addPlainDecl sp $ ThmD $ Thm x (FileSpan file sp) (Span start end) vis Nothing args heap
      (fmap node <$> hyps) (node ret) kind

  -- * Expressions and proofs

  getDecl get' msg x = lift getEnv >>= \env -> maybe (failHere msg) return (get' env x)

  variable b vars = do
    x <- ident
    lift . addNode b =<< case H.lookup x vars of
      Nothing -> failHere "unknown variable"
      Just (Arg i) -> return (Var i)
      Just (DummyVar s) -> return (Dummy x s)

  expr b vars = chr' '(' >>= \case
    False -> variable b vars
    True -> do
      t <- ident >>= getDecl getTerm "expecting term"
      es <- untilClose (expr b vars)
      lift $ addNode b (Term' (tName t) es)

  proof :: Builder -> Vars -> H.HashMap Atom Int -> ProofKind -> Import Int
  proof b vars = go where
    conv ps = go ps ConvK >>= lift . asConv b
    expect kind kind' cmd = when (kind /= kind') $ failHere (cmd <> " in invalid position")

    go ps kind = chr' '(' >>= \case
      False | kind == ProofK -> do
                x <- ident
                maybe (failHere "unknown subproof") (lift . reuse b) (H.lookup x ps)
            | otherwise -> variable b vars
      True -> ident >>= \case
        ":conv" -> do
          expect kind ProofK ":conv"
          node <- Conv <$> go ps ExprK <*> conv ps <*> go ps ProofK
          close
          lift $ addNode b node
        ":sym" -> do
          expect kind ConvK ":sym"
          node <- Sym <$> conv ps
          close
          lift $ addNode b node
        ":unfold" -> do
          expect kind ConvK ":unfold"
          t <- ident >>= getDecl getTerm "expecting term"
          open
          es <- untilClose (go ps ExprK)
          open
          _ <- untilClose ident -- the dummy variables are not needed
          c <- conv ps
          close
          lift $ addUnfold b (tName t) es c
        ":let" -> do
          expect kind ProofK ":let"
          h <- ident
          p <- go ps ProofK
          go (H.insert h p ps) ProofK <* close
        x | kind == ProofK -> do
              t <- getDecl getThm "expecting theorem" x
              open
              es <- untilClose (go ps ExprK)
              when (length es /= length (thArgs t)) $ failHere "incorrect number of term arguments"
              subproofs <- untilClose (go ps ProofK)
              lift $ addTheorem b t (es ++ subproofs)
          | otherwise -> do
              t <- getDecl getTerm "expecting term" x
              es <- untilClose (go ps kind)
              convs <- lift $ mapM (isConv b) es
              lift $ if or convs then mapM (asConv b) es >>= addNode b . Cong (tName t)
                else addNode b (Term' (tName t) es)
