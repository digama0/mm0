-- | The parser for formulas, which depends on the notations in the environment.
module MM0.Compiler.MathParser (parseFormula, appPrec) where

import Control.Monad
import Data.Function (fix)
import qualified Data.HashMap.Strict as H
import qualified Data.IntMap as I
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.AST
import MM0.Compiler.Env hiding (Decl, Sort)
import MM0.Compiler.Parser
import MM0.Compiler.Source

-- | The precedence of function application.
appPrec :: Prec
appPrec = Prec 1024

-- | A parsed expression, its precedence, and if it was in parentheses, the precedence inside.
data Parsed = Parsed { pExpr :: QExpr, pPrec :: Prec, _pInner :: Maybe Prec }

-- | Parse a formula, and also return warnings.
parseFormula :: Bool -> Bool -> ParserEnv -> Source -> Formula -> (Either Diagnostic QExpr, [Diagnostic])
parseFormula mm0Mode checkParens pe src f = runParserAt src (spStart f + 1) $ do
  ws
  e <- pExpr <$> expr (Prec 0)
  token >>= mapM_ (`failAt` "expected '$'")
  return e
  where
  ws = peek >>= \case
    Just c | isSpace c -> advance 1 >> ws
    Just '-' | not mm0Mode -> peekAt 1 >>= \c -> when (c == Just '-') $ do
      advance 2
      fix $ \loop -> peek >>= \c' -> when (c' `notElem` [Nothing, Just '\n', Just '$']) $ advance 1 >> loop
      ws
    _ -> return ()

  -- Parse a token, or return Nothing at the end of the formula.
  token = do
    start <- position
    let done skip = do
          end <- position
          Just (Span start end) <$ when skip ws
        go = peek >>= \mc -> position >>= \i -> case mc of
          Nothing -> return Nothing
          Just c
            | S.member c (peDelimsR pe) && i /= start -> done True
            | S.member c (peDelimsL pe) -> advance 1 >> done True
            | c == '$' -> if i == start then return Nothing else done False
            | isSpace c -> done True
            | otherwise -> advance 1 >> go
    go

  peekToken = lookahead $ (,) <$> token <*> position

  literals end args [] = return (end, args)
  literals _ args (lit : lits) = case lit of
    VarLit i q -> do
      e <- pExpr <$> expr q
      literals (spEnd (qSpan e)) (I.insert i e args) lits
    ConstLit c -> do
      let msg = "expecting '" <> c <> "'"
      tk <- token >>= maybe (failHere msg) return
      s <- spanText tk
      when (s /= c) $ failAt tk msg
      literals (spEnd tk) args lits

  prefix p = do
    start <- position
    c <- peek
    c' <- peekAt 1
    case c of
      Just ',' | maybe True (\x -> not (isSpace x || x == '$')) c' -> do
        advance 1
        e <- sexpr
        return $ Parsed (QExpr (Span start (spEnd (seSpan e))) (QUnquote e)) PrecMax Nothing
      Just '(' -> do
        advance 1 >> ws
        Parsed e actual _ <- expr (Prec 0)
        c2 <- peek
        when (c2 /= Just ')') $ failHere "expecting ')'"
        advance 1
        end <- position
        ws
        return $ Parsed e {qSpan = Span start end} PrecMax (Just actual)
      _ -> do
        sp <- token >>= maybe (failHere "expecting expression") return
        v <- spanText sp
        let failed = failAt sp ("expecting prefix expression >= " <> T.pack (show p))
        case H.lookup v (peConsts pe) of
          Just (_, q)
            | q >= p, Just info <- H.lookup v (pePrefixes pe) -> do
              (end, args) <- literals (spEnd sp) I.empty (niLits info)
              return $ Parsed (QExpr (Span start end) (QApp sp (niTerm info) (I.elems args))) q Nothing
            | otherwise -> failed
          Nothing
            | maybe False identStart c && T.all identRest v -> do
              args <- if p <= appPrec then arguments else return []
              let end = if null args then spEnd sp else spEnd (qSpan (last args))
              return $ Parsed (QExpr (Span start end) (QIdent (Name sp v) args))
                (if null args then PrecMax else appPrec) Nothing
            | otherwise -> failed

  arguments = do
    i <- position
    optional' (pExpr <$> expr PrecMax) >>= \case
      Just e -> (e :) <$> arguments
      Nothing -> [] <$ setPosition i

  checkParen p (Parsed e _ (Just actual)) | checkParens && p <= actual =
    warning (qSpan e) "unnecessary parentheses"
  checkParen _ _ = return ()

  infixToken tk = do
    s <- spanText tk
    return $ (,) <$> (snd <$> H.lookup s (peConsts pe)) <*> H.lookup s (peInfixes pe)

  -- Parse the rest of an expression, given its left hand side.
  lhs p l = peekToken >>= lhs' p l
  lhs' p l (mtk, next) = maybe (return Nothing) infixToken mtk >>= \case
    Just (p1, info) | p1 >= p, Just tk <- mtk, VarLit i q : _ : lits <- niLits info -> do
      setPosition next
      checkParen q l
      let start = spStart (qSpan (pExpr l))
          args = I.singleton i (pExpr l)
          finish end args' tok = lhs' p
            (Parsed (QExpr (Span start end) (QApp tk (niTerm info) (I.elems args'))) (min (pPrec l) p1) Nothing) tok
      case lits of
        [] -> peekToken >>= finish (spEnd tk) args
        _ | VarLit j q' <- last lits -> do
          (_, args') <- literals 0 args (init lits)
          (r, tok) <- prefix q' >>= rhs p1
          checkParen q' r
          finish (spEnd (qSpan (pExpr r))) (I.insert j (pExpr r) args') tok
        _ -> do
          (end, args') <- literals (spEnd tk) args lits
          peekToken >>= finish end args'
    _ -> return l

  -- Extend the last argument of an infix operator with operators that bind more tightly.
  rhs p1 r = peekToken >>= \tok@(mtk, _) -> maybe (return Nothing) infixToken mtk >>= \case
    Just (q, info) | if niRassoc info == Just True then q >= p1 else q > p1 -> lhs q r >>= rhs p1
    _ -> return (r, tok)

  expr p = do
    e <- prefix p >>= lhs p
    e <$ checkParen p e
