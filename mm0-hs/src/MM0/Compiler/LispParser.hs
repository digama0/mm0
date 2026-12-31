-- | Compiling s-expressions to code.
module MM0.Compiler.LispParser (parseFormulaE, parseLisp, parseRefine, parseQExpr) where

import Control.Monad
import Control.Monad.State.Strict
import Control.Monad.Reader
import qualified Data.HashMap.Strict as H
import qualified Data.Text as T
import MM0.Compiler.AST hiding (Annot, Do)
import MM0.Compiler.Env (Env(..))
import MM0.Compiler.Lisp
import MM0.Compiler.MathParser
import MM0.Compiler.Monad
import MM0.Compiler.Source (FileSpan, Span)

-- | The names of the local variables in scope, with the most recent one first.
type Scope = [Atom]

-- | How an expression is used.
data Use = Use {
  -- | Is the value of the expression used? If not then parts of it are not compiled.
  uKeep :: !Bool,
  -- | Is this the last thing evaluated in a function?
  uTail :: !Bool }

nonTail :: Use -> Use
nonTail u = u {uTail = False}

value, effect, tailValue :: Use
value = Use True False
effect = Use False False
tailValue = Use True True

-- | Compile a top level expression, with the doc comment for the definition it may contain.
parseLisp :: Bool -> T.Text -> SExpr -> Elab Ir
parseLisp global doc e = case seKind e of
  SDoc doc' e' -> parseLisp global (if T.null doc then doc' else doc <> "\n" <> doc') e'
  SList (SExpr _ (SAtom "def") : hd : es) | global -> do
    (sp, x, v) <- define [] hd es
    fsp <- fileSpan sp
    return $ if x == "_" then ISeq [Do v] (IConst Undef)
      else IGlobalDef (seSpan e) sp x (doc <$ guard (not (T.null doc))) (setName x fsp v)
  _ -> expr [] value e

-- | A function that is the value of a global definition is displayed with its name.
setName :: Atom -> FileSpan -> Ir -> Ir
setName x fsp (ILambda c) = ILambda c {codeName = Just x, codePos = fsp}
setName _ _ v = v

parseRefine :: SExpr -> Elab Ir
parseRefine e = IRefine <$> expr [] value e

parseQExpr :: QExpr -> Elab Ir
parseQExpr = qexpr [] value

constant :: Span -> LispVal -> Elab Ir
constant sp v = (\fsp -> IConst (Annot fsp v)) <$> fileSpan sp

-- | An atom that is not a keyword.
atom :: Span -> T.Text -> Elab Atom
atom sp x | H.member x syntaxes = throwAt sp "keyword in invalid position"
          | otherwise = return x

ident :: SExpr -> Elab Atom
ident e = case seKind e of
  SAtom x -> atom (seSpan e) x
  _ -> throwAt (seSpan e) "expected an identifier"

parseFormulaE :: Formula -> Elab QExpr
parseFormulaE f = do
  mm0 <- asks cMM0Mode
  parens <- getOption oCheckParens
  pe <- eParser <$> getEnv
  src <- asks cSource
  let (r, warnings) = parseFormula mm0 parens pe src f
  e <- liftEither r
  e <$ mapM_ report warnings

-- | Make a list. Lists of constants are evaluated at compile time.
list :: Span -> [Ir] -> Elab Ir
list sp es = case traverse (\case IConst v -> Just v; _ -> Nothing) es of
  Just vs -> constant sp (List vs)
  Nothing -> return $ IList sp (Eval <$> es)

-- | Make a list with a given tail.
dotted :: Span -> [Ir] -> Ir -> Ir
dotted _ [] r = r
dotted sp es (IConst (List vs)) = IList sp (Eval <$> es ++ map IConst vs)
dotted _ es r = case (traverse (\case IConst v -> Just v; _ -> Nothing) es, r) of
  (Just vs, IConst v) -> IConst (dottedList vs v)
  _ -> IDottedList (Eval <$> es) r

qexpr :: Scope -> Use -> QExpr -> Elab Ir
qexpr sc u (QExpr sp k) = case k of
  QIdent (Name sp' x) [] -> constant sp' (Atom x)
  QIdent (Name sp' x) es -> app' sp' x es
  QApp sp' x es -> app' sp' x es
  QUnquote e -> do
    warnMM0 (seSpan e) "unquotation not allowed"
    expr sc (nonTail u) e
  where
  app' sp' x es = (:) <$> constant sp' (Atom x) <*> mapM (qexpr sc u) es >>= list sp

-- | A sequence of expressions. Definitions are in scope for the following expressions.
items :: Scope -> (SExpr -> Use) -> [SExpr] -> Elab (Scope, [Item])
items sc _ [] = return (sc, [])
items sc use (e : es) = do
  (sc', is) <- item sc (use e) e
  (sc'', is') <- items sc' use es
  return (sc'', is ++ is')

item :: Scope -> Use -> SExpr -> Elab (Scope, [Item])
item sc u e = case seKind e of
  SDoc _ e' -> item sc u e'
  SList (SExpr _ (SAtom "def") : hd : es) -> do
    (_, x, v) <- define sc hd es
    return $ if x == "_" then (sc, [Do v]) else (x : sc, [Def v])
  _ -> (\v -> (sc, [Eval v])) <$> expr sc u e

-- | Evaluate some expressions, and return the last one.
body :: Scope -> Use -> [SExpr] -> Elab Ir
body sc u es = fst <$> bodyIn sc u es

bodyIn :: Scope -> Use -> [SExpr] -> Elab (Ir, Scope)
bodyIn sc _ [] = return (IConst Undef, sc)
bodyIn sc u [e] | isDefine e = (\(sc', is) -> (sequenceIr is (IConst Undef), sc')) <$> item sc u e
                | otherwise = (, sc) <$> expr sc u e
bodyIn sc u (e : es) = do
  (sc', is) <- fmap (map discard) <$> item sc effect e
  (v, sc'') <- bodyIn sc' u es
  return (sequenceIr is v, sc'')

discard :: Item -> Item
discard (Eval v) = Do v
discard i = i

sequenceIr :: [Item] -> Ir -> Ir
sequenceIr is (ISeq is' v) = ISeq (is ++ is') v
sequenceIr [] v = v
sequenceIr is v = ISeq is v

isDefine :: SExpr -> Bool
isDefine e = case seKind e of
  SDoc _ e' -> isDefine e'
  SList (SExpr _ (SAtom "def") : _ : _) -> True
  _ -> False

-- | The parameters of a function.
data Params = Params [Atom] (Maybe Atom)

type RawParams = ([SExpr], Maybe SExpr)

-- | The name in the head of a definition such as @(def ((f x) y) ...)@, and the parameters.
defHead :: SExpr -> Elab (Span, Atom, [RawParams])
defHead = go [] where
  go stack e = case seKind e of
    SAtom x -> (seSpan e, , stack) <$> atom (seSpan e) x
    SList (hd : xs) -> go ((xs, Nothing) : stack) hd
    SDottedList (hd : xs) y -> go ((xs, Just y) : stack) hd
    _ -> throwAt (seSpan e) "def: invalid spec"

parameters :: RawParams -> Elab Params
parameters (xs, y) = Params <$> mapM ident xs <*> traverse ident y

define :: Scope -> SExpr -> [SExpr] -> Elab (Span, Atom, Ir)
define sc hd es = do
  (sp, x, stack) <- defHead hd
  (sp, x, ) <$> definition sc sp x stack es

-- | The value of a definition. Definitions of @_@ are only evaluated for their effects.
definition :: Scope -> Span -> Atom -> [RawParams] -> [SExpr] -> Elab Ir
definition sc _ x [] es = body sc (Use (x /= "_") False) es
definition _ _ "_" _ _ = return (IConst Undef)
definition sc0 sp _ stack es = mapM parameters stack >>= go sc0 where
  go sc [] = body sc tailValue es
  go sc (ps : rest) = lambda sc sp ps (`go` rest)

lambda :: Scope -> Span -> Params -> (Scope -> Elab Ir) -> Elab Ir
lambda sc sp (Params xs y) f = do
  b <- f (foldl (flip (:)) sc (xs ++ maybe [] pure y))
  i <- newId
  fsp <- fileSpan sp
  let spec = maybe Exact (const AtLeast) y (length xs)
  return $ ILambda $ Code i Nothing fsp spec b

-- | Find a variable. If it is a global that is already defined, then its value is used directly.
variable :: Scope -> Span -> Atom -> Elab Ir
variable sc sp x = case lookup x (zip sc [0 ..]) of
  Just i -> return (ILocal i)
  Nothing -> getGlobal x >>= \case
    Just v -> return (IConst v)
    Nothing | Just b <- H.lookup x builtins -> return (IConst (Proc (Builtin b)))
            | otherwise -> return (IGlobal sp x)

expr :: Scope -> Use -> SExpr -> Elab Ir
expr sc u (SExpr sp k) = case k of
  SAtom "_" -> constant sp (Atom "_")
  SAtom x -> do
    _ <- atom sp x
    if uKeep u then variable sc sp x else return (IConst Undef)
  SDottedList _ e -> throwAt (seSpan e) "cannot evaluate an improper list"
  SNumber n -> constant sp (Number n)
  SString s -> constant sp (String s)
  SBool b -> constant sp (Bool b)
  SUndef -> constant sp Undef
  SDoc _ e -> expr sc u e
  SFormula f -> parseFormulaE f >>= qexpr sc u
  SList [] -> constant sp (List [])
  SList (hd@(SExpr sp' (SAtom x)) : es)
    | Just s <- H.lookup x syntaxes -> syntax sc u s sp' es
    | x == "_" -> throwAt sp' "'_' is not a function"
    | otherwise -> do
      f <- variable sc sp' x
      apply hd f es
  SList (hd : es) -> do
    f <- expr sc value hd
    apply hd f es
  where
  apply hd f es = IApp (uTail u) sp (seSpan hd) f . snd <$> items sc (const value) es

syntax :: Scope -> Use -> Syntax -> Span -> [SExpr] -> Elab Ir
syntax sc u s sp es = case s of
  Begin -> body sc u es
  Define -> atLeast1 $ \hd es' -> do
    (_, _, v) <- define sc hd es'
    return $ ISeq [Do v] (IConst Undef)
  Lambda -> atLeast1 $ \xs es' ->
    if uKeep u then do
      ps <- params xs
      lambda sc sp ps $ \sc' -> body sc' tailValue es'
    else return (IConst Undef)
  Quote -> atLeast1 $ \e _ -> quote sc u e
  Unquote -> atLeast1 $ \e _ -> expr sc u e
  If -> case es of
    [c, t] -> branches c t (return (IConst Undef))
    [c, t, f] -> branches c t (expr sc (nonTail u) f)
    _ -> throwAt sp "expected two or three arguments"
  Focus -> IFocus sp . snd <$> items sc (const value) es
  Let -> let_ sc u es
  Letrec -> letrec sc u es
  SetMergeStrategy -> case es of
    [e] -> do
      a <- ident e
      return $ ISetMergeStrategy sp a (IConst Undef)
    [e, f] -> do
      a <- ident e
      ISetMergeStrategy sp a <$> expr sc value f
    _ -> throwAt sp "expected one or two arguments"
  Match -> atLeast1 $ \e brs -> do
    v <- expr sc value e
    IMatch (uTail u) sp v <$> mapM (branch sc u) brs
  MatchFn -> lambda sc sp (Params ["_"] Nothing) matchArg
  MatchFns -> lambda sc sp (Params [] (Just "_")) matchArg
  where
  atLeast1 f = case es of
    e : es' -> f e es'
    [] -> throwAt sp "expected at least one argument"
  branches c t f = IIf <$> expr sc value c <*> expr sc (nonTail u) t <*> f
  matchArg sc' = IMatch True sp (ILocal 0) <$> mapM (branch sc' tailValue) es
  params e = case seKind e of
    SList xs -> parameters (xs, Nothing)
    SDottedList xs y -> parameters (xs, Just y)
    _ -> Params [] . Just <$> ident e

-- | The bindings in a let expression.
bindings :: [SExpr] -> Elab ([(Span, Atom, [RawParams], [SExpr])], [SExpr])
bindings [] = return ([], [])
bindings (SExpr sp k : es) = case k of
  SList ls -> (, es) <$> mapM binding ls
  _ -> throwAt sp "let: invalid spec"
  where
  binding e = case seKind e of
    SList (hd : vs) -> (\(sp', x, stack) -> (sp', x, stack, vs)) <$> defHead hd
    _ -> throwAt (seSpan e) "let: invalid spec"

let_ :: Scope -> Use -> [SExpr] -> Elab Ir
let_ sc0 u es0 = bindings es0 >>= \(ls, es) -> go sc0 es ls where
  go sc es [] = body sc u es
  go sc es ((sp, x, stack, vs) : ls) = do
    v <- definition sc sp x stack vs
    if x == "_" then sequenceIr [Do v] <$> go sc es ls
      else sequenceIr [Def v] <$> go (x : sc) es ls

letrec :: Scope -> Use -> [SExpr] -> Elab Ir
letrec sc0 u es0 = bindings es0 >>= \case
  ([], es) -> body sc0 u es
  (ls, es) -> do
    let n = length ls
        sc = foldl (\s (_, x, _, _) -> x : s) sc0 ls
        -- Each reference is this far down in the list of locals when it is defined
        go sc' [] = body sc' (nonTail u) es
        go sc' ((sp, x, stack, vs) : rest) = do
          v <- definition sc' sp "" stack vs
          sequenceIr [DefRec (n - 1) v] <$> go (x : sc') rest
    sequenceIr (DefRef <$ ls) <$> go sc ls

quote :: Scope -> Use -> SExpr -> Elab Ir
quote sc u (SExpr sp k) = case k of
  SAtom x -> constant sp (maybe (Atom x) Syntax (H.lookup x syntaxes))
  SDottedList es r -> do
    case es of
      SExpr _ (SAtom "unquote") : _ -> throwAt sp "cannot evaluate an improper list"
      _ -> return ()
    dotted sp <$> mapM (quote sc value) es <*> quote sc value r
  SDoc _ e -> quote sc u e
  SList [] -> constant sp (List [])
  SList es -> go [] es
  _ -> expr sc u (SExpr sp k)
  where
  go acc [] = list sp (reverse acc)
  go acc (SExpr sp' (SAtom "unquote") : es) = case es of
    [] -> throwAt sp' "expected at least one argument"
    e : _ -> dotted sp (reverse acc) <$> expr sc (nonTail u) e
  go acc (e : es) = quote sc u e >>= \v -> go (v : acc) es

-- Patterns

-- | Pattern variables are numbered in the order that they appear.
type PatternM = StateT (H.HashMap Atom Int, [Atom]) Elab

branch :: Scope -> Use -> SExpr -> Elab Branch
branch sc u (SExpr sp k) = case k of
  SList (p : es) -> do
    (cont, es') <- case es of
      SExpr _ (SList [SExpr _ (SAtom "=>"), x]) : es' -> (, es') <$> ident x
      _ -> return ("_", es)
    (p', (_, vars)) <- runStateT (pattern sc p) (H.empty, [])
    let hasCont = cont /= "_"
        sc' = [cont | hasCont] ++ vars ++ sc
    Branch (length vars) p' hasCont <$> body sc' (u {uTail = uTail u && not hasCont}) es'
  _ -> throwAt sp "match: improper syntax"

pattern :: Scope -> SExpr -> PatternM Pattern
pattern sc (SExpr sp k) = case k of
  SAtom "_" -> return PSkip
  SAtom x -> do
    _ <- lift (atom sp x)
    (m, vars) <- get
    case H.lookup x m of
      Just i -> return (PEqVar i)
      Nothing -> do
        let i = length vars
        put (H.insert x i m, x : vars)
        return (PVar i)
  SFormula f -> lift (parseFormulaE f) >>= qexprPattern sc
  SList es -> listPattern sc [] es
  SDottedList es r -> PDottedList <$> mapM (pattern sc) es <*> pattern sc r
  _ -> literalPattern sc pattern k

literalPattern :: Scope -> (Scope -> SExpr -> PatternM Pattern) -> SExprKind -> PatternM Pattern
literalPattern sc f = \case
  SNumber n -> return (PNumber n)
  SString s -> return (PString s)
  SBool b -> return (PBool b)
  SUndef -> return PUndef
  SDoc _ e -> f sc e
  SFormula fm -> lift (parseFormulaE fm) >>= qexprPattern sc
  _ -> return PFail

quotePattern :: Scope -> SExpr -> PatternM Pattern
quotePattern sc e = case seKind e of
  SAtom x -> return (PAtom x)
  SDottedList es r -> PDottedList <$> mapM (quotePattern sc) es <*> quotePattern sc r
  SList es -> go [] es
  k -> literalPattern sc quotePattern k
  where
  go acc = \case
    [] -> return (PList (reverse acc) Nothing)
    [SExpr _ (SAtom "unquote"), e'] -> prefixed (reverse acc) <$> pattern sc e'
    e' : es -> quotePattern sc e' >>= \p -> go (p : acc) es

prefixed :: [Pattern] -> Pattern -> Pattern
prefixed [] p = p
prefixed ps p = PDottedList ps p

-- | A list pattern. Pattern keywords can appear anywhere in the list, where they match the tail.
listPattern :: Scope -> [SExpr] -> [SExpr] -> PatternM Pattern
listPattern sc pfx = \case
  [] -> (`PList` Nothing) <$> prefix
  SExpr sp (SAtom x) : args -> case (x, args) of
    ("quote", [e]) -> prefixed <$> prefix <*> quotePattern sc e
    ("quote", _) -> bad sp "expected one argument"
    ("mvar", []) -> (`prefixed` PMVarUnknown) <$> prefix
    ("mvar", [SExpr _ (SAtom y)]) | y `elem` ["___", "..."] -> (`prefixed` PMVarAny) <$> prefix
    ("mvar", [b, s]) -> prefixed <$> prefix <*> (PMVar <$> pattern sc b <*> pattern sc s)
    ("mvar", _) -> bad sp "expected zero or two arguments"
    ("goal", [e]) -> prefixed <$> prefix <*> (PGoal <$> pattern sc e)
    ("goal", _) -> bad sp "expected one argument"
    ("and", _) -> prefixed <$> prefix <*> (PAnd <$> mapM (pattern sc) args)
    ("or", _) -> prefixed <$> prefix <*> (POr <$> mapM (pattern sc) args)
    ("not", _) -> prefixed <$> prefix <*> (PNot . PAnd <$> mapM (pattern sc) args)
    ("?", f : ps) -> do
      ps' <- prefix
      f' <- lift (expr sc value f)
      prefixed ps' . PAnd . (PTest (seSpan f) f' :) <$> mapM (pattern sc) ps
    ("?", []) -> bad sp "expected at least one argument"
    ("cons", _ : _) -> do
      ps <- prefix
      ps' <- mapM (pattern sc) (init args)
      prefixed (ps ++ ps') <$> pattern sc (last args)
    ("cons", []) -> bad sp "expected at least one argument"
    _ | x `elem` ["___", "..."] -> if null args then (`PList` Just 0) <$> prefix
          else bad sp "expected nothing after '...'"
      | x == "__" -> case args of
          [SExpr _ (SNumber n)] -> (`PList` Just (fromInteger n)) <$> prefix
          _ -> bad sp "expected number after '__'"
    _ -> next (SExpr sp (SAtom x)) args
  e : es -> next e es
  where
  prefix = mapM (pattern sc) (reverse pfx)
  next e = listPattern sc (e : pfx)
  bad sp = lift . throwAt sp

qexprPattern :: Scope -> QExpr -> PatternM Pattern
qexprPattern sc (QExpr _ k) = case k of
  QIdent (Name _ "_") [] -> return PSkip
  QIdent (Name _ x) [] -> return (PQExprAtom x)
  QIdent (Name _ x) es -> list' (if x == "_" then PSkip else PAtom x) es
  QApp _ x [] -> return (PQExprAtom x)
  QApp _ x es -> list' (PQExprAtom x) es
  QUnquote e -> pattern sc e
  where list' hd es = (`PList` Nothing) . (hd :) <$> mapM (qexprPattern sc) es
