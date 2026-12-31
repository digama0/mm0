{-# LANGUAGE MultiWayIf #-}
-- | The parser for the command language of MM0 and MM1, with error recovery.
module MM0.Compiler.Parser (
  parseAST,
  -- * Parsing pieces of a file
  P, runParserAt, failAt, failHere, warning, peek, peekAt, advance, position, setPosition,
  lookahead, optional', spanText, sexpr, identStart, identRest, isSpace) where

import Control.Monad
import Data.Char (isAlpha, isAscii, isDigit, isHexDigit, digitToInt)
import Data.Maybe
import qualified Data.ByteString.Char8 as B
import qualified Data.ByteString.Unsafe as B (unsafeIndex)
import qualified Data.ByteString.Internal as B (w2c)
import qualified Data.Set as S
import qualified Data.Text as T
import MM0.Compiler.AST
import MM0.Compiler.Source

data PState = PState {
  psIndex :: !Offset,
  -- | Where the last command keyword was seen inside of an unfinished statement.
  psRestart :: !(Maybe Offset),
  -- | Errors that did not stop parsing, in reverse order.
  psErrors :: [Diagnostic] }

data Result a = Ok a !PState | Failed Diagnostic !PState

-- | A parser that keeps its state when it fails, so that it is possible to recover.
newtype P a = P { runP :: B.ByteString -> PState -> Result a }

instance Functor P where fmap = liftM
instance Applicative P where
  pure a = P $ \_ s -> Ok a s
  (<*>) = ap
instance Monad P where
  P m >>= f = P $ \src s -> case m src s of
    Ok a s' -> runP (f a) src s'
    Failed e s' -> Failed e s'

-- | Run a parser in the middle of a file, returning its result and the errors it recovered from.
runParserAt :: Source -> Offset -> P a -> (Either Diagnostic a, [Diagnostic])
runParserAt (Source src _) o p = case runP p src (PState o (Just 0) []) of
  Ok a s -> (Right a, reverse (psErrors s))
  Failed e s -> (Left e, reverse (psErrors s))

failAt :: Span -> T.Text -> P a
failAt sp msg = P $ \_ s -> Failed (errorAt sp msg) s

failHere :: T.Text -> P a
failHere msg = position >>= \i -> failAt (Span i i) msg

report :: Diagnostic -> P ()
report e = P $ \_ s -> Ok () s {psErrors = e : psErrors s}

warning :: Span -> T.Text -> P ()
warning sp = report . warnAt sp

reportHere :: T.Text -> P ()
reportHere msg = position >>= \i -> report (errorAt (Span i i) msg)

position :: P Offset
position = P $ \_ s -> Ok (psIndex s) s

setPosition :: Offset -> P ()
setPosition i = P $ \_ s -> Ok () s {psIndex = i}

advance :: Int -> P ()
advance n = P $ \_ s -> Ok () s {psIndex = psIndex s + n}

getRestart :: P (Maybe Offset)
getRestart = P $ \_ s -> Ok (psRestart s) s

setRestart :: Maybe Offset -> P ()
setRestart r = P $ \_ s -> Ok () s {psRestart = r}

peekAt :: Int -> P (Maybe Char)
peekAt k = P $ \src s -> let i = psIndex s + k in
  Ok (if i < B.length src then Just (B.w2c (B.unsafeIndex src i)) else Nothing) s

peek :: P (Maybe Char)
peek = peekAt 0

-- | The rest of the input.
remaining :: P B.ByteString
remaining = P $ \src s -> Ok (B.drop (psIndex s) src) s

spanBytes :: Span -> P B.ByteString
spanBytes (Span a b) = P $ \src s -> Ok (B.take (b - a) (B.drop a src)) s

spanText :: Span -> P T.Text
spanText = fmap decode . spanBytes

-- | Run a parser without consuming input.
lookahead :: P a -> P a
lookahead p = do i <- position; p <* setPosition i

-- | Turn failure into 'Nothing'. The failed parser may have consumed input.
optional' :: P a -> P (Maybe a)
optional' (P m) = P $ \src s -> case m src s of
  Ok a s' -> Ok (Just a) s'
  Failed _ s' -> Ok Nothing s'

attempt :: P a -> P (Either Diagnostic a)
attempt (P m) = P $ \src s -> case m src s of
  Ok a s' -> Ok (Right a) s'
  Failed e s' -> Ok (Left e) s'

-- | Parse as if the file ended at the given position.
truncatedAt :: Offset -> P a -> P a
truncatedAt end (P m) = P $ \src s -> m (B.take end src) s

takeWhileP :: (Char -> Bool) -> P Span
takeWhileP f = do
  i <- position
  n <- B.length . B.takeWhile f <$> remaining
  Span i (i + n) <$ advance n

-- Lexical structure

identStart, identRest, lispIdent, isSpace :: Char -> Bool
identStart c = isAscii c && isAlpha c || c == '_'
identRest c = identStart c || isDigit c
lispIdent c = identRest c || c `B.elem` "!%&*/:<=>?^~+-.@"
isSpace c = c == ' ' || c == '\n'

ws :: P ()
ws = peek >>= \case
  Just c | isSpace c -> advance 1 >> ws
  Just '\t' -> do
    sp <- takeWhileP (== '\t')
    report (errorAt sp "tabs are not permitted in MM0 files") >> ws
  Just '\r' -> do
    i <- position
    advance 1
    report (errorAt (Span i (i + 1))
      "carriage return (windows style newlines) are not permitted in MM0 files")
    ws
  Just '-' -> do
    rest <- remaining
    when ("--" `B.isPrefixOf` rest && not ("--|" `B.isPrefixOf` rest)) $ do
      _ <- takeWhileP (/= '\n')
      advance 1
      clampPosition >> ws
  _ -> return ()

clampPosition :: P ()
clampPosition = P $ \src s -> Ok () s {psIndex = min (B.length src) (psIndex s)}

-- | Parse a character, returning the position after it.
char :: Char -> P (Maybe Offset)
char c = peek >>= \case
  Just c' | c == c' -> do advance 1; i <- position; Just i <$ ws
  _ -> return Nothing

has :: Char -> P Bool
has = fmap isJust . char

expect :: Char -> P Offset
expect c = char c >>= maybe (failHere ("expecting '" <> T.singleton c <> "'")) return

isKeyword :: T.Text -> Bool
isKeyword = (`S.member` S.fromList [
  "sort", "delimiter", "term", "axiom", "theorem", "def", "input", "output", "prefix",
  "infixl", "infixr", "coercion", "notation", "do", "import", "exit"])

ident_ :: P (Maybe Name)
ident_ = peek >>= \case
  Just c | identStart c -> do
    sp <- takeWhileP identRest
    x <- spanText sp
    r <- getRestart
    when (isNothing r && isKeyword x) $ setRestart (Just (spStart sp))
    Just (Name sp x) <$ ws
  _ -> return Nothing

ident :: P (Maybe Name)
ident = mfilter ((/= "_") . nText) <$> ident_

required :: T.Text -> P (Maybe a) -> P a
required msg p = p >>= maybe (failHere msg) return

name, name_ :: P Name
name = required "expecting identifier" ident
name_ = required "expecting identifier" ident_

keyword :: T.Text -> (T.Text -> Maybe a) -> P a
keyword msg f = required msg ((>>= f . nText) <$> ident_)

-- | Parse consecutive lines of the form @--| text@.
docComment :: P (Maybe (T.Text, Offset))
docComment = go [] 0 where
  go ls end = remaining >>= \rest ->
    if "--|" `B.isPrefixOf` rest then do
      advance 3
      sp <- takeWhileP (/= '\n')
      advance 1 >> clampPosition
      end' <- position
      l <- spanText sp {spEnd = end'}
      _ <- takeWhileP (== ' ')
      go (l : ls) end'
    else if null ls then return Nothing
    else Just (T.concat (reverse ls), end) <$ ws

formula :: P (Maybe Formula)
formula = peek >>= \case
  Just '$' -> do
    i <- position
    n <- B.elemIndex '$' . B.drop 1 <$> remaining
    case n of
      Just n' -> do
        advance (n' + 2)
        Just (Span i (i + n' + 2)) <$ ws
      Nothing -> do
        end <- (i +) . B.length <$> remaining
        failAt (Span i end) "unclosed formula literal"
  _ -> return Nothing

string :: P (Span, B.ByteString)
string = do
  start <- position
  c <- peek
  when (c /= Just '"') $ failHere "expected an string literal"
  advance 1
  let
    next = do c' <- peek; c' <$ advance 1
    unclosed = do
      setPosition start
      end <- (start +) . B.length <$> remaining
      failAt (Span start end) "unclosed string literal"
    go acc = next >>= \case
      Nothing -> unclosed
      Just '"' -> do
        end <- position
        (Span start end, B.pack (reverse acc)) <$ ws
      Just '\\' -> next >>= \case
        Nothing -> unclosed
        Just '\\' -> go ('\\' : acc)
        Just 'n' -> go ('\n' : acc)
        Just 'r' -> go ('\r' : acc)
        Just '"' -> go ('"' : acc)
        Just x | x `elem` ['x', 'X'] -> do
          digits <- B.take 2 <$> remaining
          i <- position
          case B.unpack digits of
            [a, b] | isHexDigit a && isHexDigit b -> do
              advance 2
              go (toEnum (16 * digitToInt a + digitToInt b) : acc)
            [_, _] -> do
              warning (Span (i - 2) (i + 2)) "invalid hex escape"
              setPosition (i - 1)
              go ('\\' : acc)
            _ -> unknown acc
        _ -> unknown acc
      Just c' -> go (c' : acc)
    unknown acc = do
      i <- position
      warning (Span (i - 2) i) "unknown escape sequence"
      setPosition (i - 1)
      go ('\\' : acc)
  go []

number :: P (Span, Integer)
number = do
  start <- position
  c <- peek
  x <- peekAt 1
  n <- if c == Just '0' && x `elem` [Just 'x', Just 'X'] then do
      advance 2
      sp <- takeWhileP isHexDigit
      when (spanLen sp == 0) $ failHere "expected a number"
      digits 16 <$> spanBytes sp
    else do
      sp <- takeWhileP isDigit
      when (spanLen sp == 0) $ failHere "expected a number"
      digits 10 <$> spanBytes sp
  end <- position
  (Span start end, n) <$ ws
  where digits b = B.foldl' (\n d -> b * n + toInteger (digitToInt d)) 0

-- S-expressions

sexpr :: P SExpr
sexpr = do
  start <- position
  docComment >>= \case
    Just (doc, _) -> do
      e <- sexpr
      return $ SExpr (Span start (spEnd (seSpan e))) (SDoc doc e)
    Nothing -> do
      e <- sexprDot
      when (isAtom "." e) $ failAt (seSpan e) "'.' is not a valid s-expression"
      return e

isAtom :: T.Text -> SExpr -> Bool
isAtom x e = case seKind e of
  SAtom y -> x == y
  _ -> False

-- | Parse an s-expression, or the dot in a dotted list.
sexprDot :: P SExpr
sexprDot = do
  start <- position
  let
    quoted q = do
      advance 1
      e <- sexpr
      return $ SExpr (Span start (spEnd (seSpan e)))
        (SList [SExpr (Span start (start + 1)) (SAtom q), e])
    list curly c = advance 1 >> ws >> sexprList start curly c
  peek >>= \case
    Just '\'' -> quoted "quote"
    Just ',' -> quoted "unquote"
    Just '(' -> list False ')'
    Just '[' -> list False ']'
    Just '{' -> list True '}'
    Just '"' -> (\(sp, s) -> SExpr sp (SString s)) <$> string
    Just '#' -> do
      advance 1
      Name (Span a b) k <- name
      let ret = return . SExpr (Span (a - 1) b)
      case k of
        "t" -> ret (SBool True)
        "f" -> ret (SBool False)
        "undef" -> ret SUndef
        _ -> failAt (Span (a - 1) b) ("unknown keyword '" <> k <> "'")
    Just '$' -> formula >>= \case
      Just f -> return $ SExpr f (SFormula f)
      Nothing -> failHere "expected an s-expression"
    Just c | isDigit c -> (\(sp, n) -> SExpr sp (SNumber n)) <$> number
    _ -> do
      sp <- takeWhileP lispIdent
      when (spanLen sp == 0) $ failHere "expected an s-expression"
      SExpr sp . SAtom <$> spanText sp <* ws

sexprList :: Offset -> Bool -> Char -> P SExpr
sexprList start curly c = go [] where
  finish end es dot = SExpr (Span start end) $
    dottedList (if curly then curlyTransform start (isNothing dot) es else es) dot
  go acc = char c >>= \case
    Just end -> return $ finish end (reverse acc) Nothing
    Nothing -> do
      e <- sexprDot
      if isAtom "." e then do
        when (null acc) $ failAt (seSpan e) "(. x) partial dotted list is invalid"
        e' <- sexpr
        end <- expect c
        return $ finish end (reverse acc) (Just e')
      else if not curly && isAtom "@" e then do
        e' <- sexprList (spStart (seSpan e)) False c
        return $ SExpr (Span start (spEnd (seSpan e'))) (SList (reverse (e' : acc)))
      else go (e : acc)

dottedList :: [SExpr] -> Maybe SExpr -> SExprKind
dottedList es Nothing = SList es
dottedList es (Just e) = case seKind e of
  SDottedList es' e' -> SDottedList (es ++ es') e'
  SList es' -> SList (es ++ es')
  _ -> SDottedList es e

-- | Interpret @{a op b op c}@ as @(op a b c)@, and other long lists as @(:nfx ...)@.
curlyTransform :: Offset -> Bool -> [SExpr] -> [SExpr]
curlyTransform start noDot es@(a : op : rest@(_ : _))
  | noDot, Just args <- operands rest = op : a : args
  | otherwise = SExpr (Span start (start + 1)) (SAtom ":nfx") : es
  where
  operands [b] = Just [b]
  operands (b : op' : bs) | sameAtom op op' = (b :) <$> operands bs
  operands _ = Nothing
  sameAtom x y = case (seKind x, seKind y) of
    (SAtom s, SAtom t) -> s == t
    _ -> False
curlyTransform _ _ es = es

-- Declarations

modifiers :: P (Modifiers, Maybe Name)
modifiers = go S.empty where
  go ms = ident_ >>= \case
    Just x | Just m <- lookup (nText x) keywords -> do
      when (m `S.member` ms) $ reportHere "double modifier"
      go (S.insert m ms)
    x -> return (ms, x)
  keywords = [(T.pack (show m), m) | m <- [minBound .. maxBound]]

many' :: P (Maybe a) -> P [a]
many' p = p >>= maybe (return []) (\a -> (a :) <$> many' p)

type_ :: P Type
type_ = formula >>= \case
  Just f -> return (TFormula f)
  Nothing -> TDep <$> (AtDepType <$> name <*> many' ident)

binderGroup :: P (Maybe [Binder])
binderGroup = do
  start <- position
  curly <- has '{'
  open <- if curly then return True else has '('
  if not open then return Nothing else Just <$> do
    locals <- many' $ has '.' >>= \case
      True -> Just . (, True) <$> name_
      False -> fmap (, False) <$> ident_
    ty <- has ':' >>= \b -> if b then Just <$> type_ else return Nothing
    sp <- Span start <$> expect (if curly then '}' else ')')
    case ty of
      Just (TFormula _) | curly -> failAt sp "formulas must be in regular binders"
      _ -> return ()
    let kind (x, dummy)
          | nText x == "_" = LAnon
          | dummy = LDummy
          | curly = LBound
          | otherwise = LReg
    return [Binder sp (Just (fst l)) (kind l) ty | l <- locals]

binders :: P [Binder]
binders = concat <$> many' binderGroup

arrows :: P ([Type], Type)
arrows = type_ >>= go [] where
  go acc t = has '>' >>= \case
    True -> type_ >>= go (t : acc)
    False -> return (reverse acc, t)

decl :: Modifiers -> Span -> DeclKind -> P Decl
decl mods sp k = do
  unless (allowedVisibility k mods) $ failAt sp "invalid modifiers for this keyword"
  x <- name_
  bis <- binders
  (bis2, ty) <- has ':' >>= \case
    True -> do
      (tys, t) <- arrows
      return ([Binder (typeSpan ty) Nothing LAnon (Just ty) | ty <- tys], Just t)
    False -> return ([], Nothing)
  val <- has '=' >>= \b -> if b then Just <$> sexpr else return Nothing
  when (isNothing ty && isNothing val) $ failHere "type or value expected"
  return $ MkDecl mods k x (bis ++ bis2) ty val

constant :: P Const
constant = do
  f <- required "expected a constant" formula
  let inner = Span (spStart f + 1) (spEnd f - 1)
  s <- spanBytes inner
  let (sp, _) = B.span isSpace s
      s' = B.dropWhileEnd isSpace (B.drop (B.length sp) s)
      a = spStart inner + B.length sp
      trim = Span a (a + B.length s')
  when (B.any isSpace s') $ failAt trim "constant contains embedded whitespace"
  when (B.null s') $ failAt f "constant is empty"
  return $ Const f (Name trim (decode s'))

prec :: P Prec
prec = peek >>= \case
  Just c | isDigit c -> do
    (sp, n) <- number
    when (n >= 2 ^ (32 :: Int)) $ failAt sp "precedence out of range"
    return $ Prec (fromInteger n)
  _ -> keyword "expected number or 'max'" $ \x -> PrecMax <$ guard (x == "max")

simpleNota :: NotaKind -> P SimpleNota
simpleNota k = do
  x <- name
  _ <- expect ':'
  c <- constant
  keyword "expected 'prec'" $ \w -> guard (w == "prec")
  MkSimpleNota k x c <$> prec

literals :: P [Literal]
literals = many' $ has '(' >>= \case
  True -> do
    c <- constant
    _ <- expect ':'
    p <- prec
    Just (LConst c p) <$ expect ')'
  False -> fmap LVar <$> ident

-- | The characters in a delimiter command.
delimChars :: Formula -> P B.ByteString
delimChars (Span a b) = do
  s <- spanBytes (Span (a + 1) (b - 1))
  go (a + 1) s
  where
  go _ "" = return B.empty
  go o s = do
    let (sp, s') = B.span isSpace s
        (tk, rest) = B.break isSpace s'
        o' = o + B.length sp
        end = o' + B.length tk
    when (B.length tk > 1) $
      report (errorAt (Span o' end) "delimiter must have one character")
    (tk <>) <$> go end rest

-- Statements

stmt :: P (Maybe Stmt)
stmt = do
  start <- position
  let nestedStmt f end msg = stmt >>= \case
        Nothing -> failAt (Span start end) msg
        Just s -> return $ Just $ Stmt (Span start (spEnd (stSpan s))) (f s)
  docComment >>= \case
    Just (doc, end) -> nestedStmt (DocComment doc) end "statement expected after doc comment"
    Nothing -> has '@' >>= \case
      True -> do
        e <- sexpr
        nestedStmt (Annot e) (spEnd (seSpan e)) "statement expected after annotation"
      False -> do
        (mods, kw) <- modifiers
        setRestart Nothing
        eof <- isNothing <$> peek
        case kw of
          Nothing | S.null mods && eof -> return Nothing
                  | otherwise -> failHere "expected command keyword"
          Just k -> command start mods k

command :: Offset -> Modifiers -> Name -> P (Maybe Stmt)
command start mods (Name sp k) = case k of
  "sort" -> do
    unless (mods `S.isSubsetOf` sortModifiers) $
      reportHere "sorts do not take visibility modifiers"
    x <- name
    finish $ Sort x (mods `S.intersection` sortModifiers)
  "delimiter" -> do
    unless (S.null mods) $ reportHere "'delimiter' does not take modifiers"
    ls <- required "expected formula" formula >>= delimChars
    rs <- formula >>= maybe (return ls) delimChars
    finish $ Delimiter ls rs
  "term" -> decl mods sp DKTerm >>= finish . Decl
  "axiom" -> decl mods sp DKAxiom >>= finish . Decl
  "theorem" -> decl mods sp DKTheorem >>= finish . Decl
  "def" -> decl mods sp DKDef >>= finish . Decl
  "input" -> inout Input
  "output" -> inout Output
  "prefix" -> nota >> simpleNota NKPrefix >>= finish . SimpleNota
  "infixl" -> nota >> simpleNota (NKInfix False) >>= finish . SimpleNota
  "infixr" -> nota >> simpleNota (NKInfix True) >>= finish . SimpleNota
  "coercion" -> do
    nota
    x <- name <* expect ':'
    from <- name <* expect '>'
    name >>= finish . Coercion x from
  "notation" -> do
    nota
    x <- name
    bis <- binders
    ty <- has ':' >>= \b -> if b then Just <$> type_ else return Nothing
    _ <- expect '='
    lits <- literals
    p <- has ':' >>= \case
      False -> return Nothing
      True -> do
        p <- prec
        fmap (Just . (p, )) $ keyword "expected 'lassoc' or 'rassoc'" $ \case
          "lassoc" -> Just False
          "rassoc" -> Just True
          _ -> Nothing
    finish $ Notation (GenNota x bis ty lits p)
  "do" -> do
    noModifiers "do blocks do not take modifiers"
    es <- has '{' >>= \case
      True -> many' $ has '}' >>= \b -> if b then return Nothing else Just <$> sexpr
      False -> pure <$> sexpr
    finish $ Do es
  "import" -> do
    noModifiers "import statements do not take modifiers"
    string >>= finish . uncurry Import
  "exit" -> do
    noModifiers "exit does not take modifiers"
    _ <- expect ';'
    Nothing <$ report (errorAt sp "early exit on 'exit' command")
  _ -> do
    setPosition start
    failAt sp ("unknown command '" <> k <> "'")
  where
  finish s = Just . (`Stmt` s) . Span start <$> expect ';'
  noModifiers msg = unless (S.null mods) $ report (errorAt sp msg)
  nota = noModifiers "notation commands do not take modifiers"
  inout f = do
    noModifiers "input/output commands do not take modifiers"
    x <- name <* expect ':'
    let go acc = char ';' >>= \case
          Just end -> return $ Just $ Stmt (Span start end) (f x (reverse acc))
          Nothing -> sexpr >>= go . (: acc)
    go []

-- | Parse a statement, skipping over text that does not parse.
stmtRecover :: P (Maybe Stmt)
stmtRecover = do
  start <- position
  setRestart Nothing
  attempt stmt >>= \case
    Right s -> return s
    Left e -> restart start >>= \case
      Just s -> return s
      Nothing -> report e >> skip False >> stmtRecover
  where
  -- A keyword in the middle of a statement probably means that the statement was not finished.
  restart start = getRestart >>= \case
    Nothing -> return Nothing
    Just i -> do
      setPosition i
      setRestart Nothing
      attempt stmt >>= \case
        Left _ -> restart start
        Right s -> do
          end <- position
          setPosition start
          truncatedAt i (attempt stmt) >>= either report (const (return ()))
          setPosition end
          return (Just s)

  -- Skip to the end of the statement, or the next keyword. Like in mm0-rs, the character after a
  -- space is not checked, so a keyword is only found directly after another word.
  skip lastSpace = peek >>= mapM_ (\c ->
    let next = advance 1 >> skip (isSpace c) in
    if | lastSpace -> next
       | c == ';' -> advance 1 >> ws
       | otherwise -> ident_ >>= \case
           Nothing -> next
           Just _ -> ws >> getRestart >>= maybe (skip False) (const (return ())))

parseAST :: Source -> AST
parseAST src@(Source text _) =
  case runP (ws >> many' stmtRecover) text (PState 0 Nothing []) of
    Ok ss s -> AST src ss (reverse (psErrors s))
    Failed e _ -> AST src [] [e]
