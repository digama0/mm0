-- | The values of the MM1 metaprogramming language, and the code of its procedures.
module MM0.Compiler.Lisp where

import Control.Monad
import qualified Data.ByteString as B
import qualified Data.HashMap.Strict as H
import Data.IORef
import qualified Data.Text as T
import MM0.Compiler.Source

type Atom = T.Text

data Syntax =
    Define | Lambda | Quote | Unquote | If | Begin | Focus | Let | Letrec
  | Match | MatchFn | MatchFns | SetMergeStrategy
  deriving (Eq, Enum, Bounded)

syntaxName :: Syntax -> T.Text
syntaxName = \case
  Define -> "def"
  Lambda -> "fn"
  Quote -> "quote"
  Unquote -> "unquote"
  If -> "if"
  Begin -> "begin"
  Focus -> "focus"
  Let -> "let"
  Letrec -> "letrec"
  Match -> "match"
  MatchFn -> "match-fn"
  MatchFns -> "match-fn*"
  SetMergeStrategy -> "set-merge-strategy"

syntaxes :: H.HashMap T.Text Syntax
syntaxes = H.fromList [(syntaxName s, s) | s <- [minBound ..]]

-- | The expected type of a metavariable, or of an expression that is being elaborated.
data InferTarget = Unknown | AnyProvable | BoundVar !Atom | RegVar !Atom deriving (Eq)

targetSort :: InferTarget -> Maybe Atom
targetSort = \case
  BoundVar s -> Just s
  RegVar s -> Just s
  _ -> Nothing

data LispVal =
    Atom !Atom
  | List [LispVal]
  | DottedList [LispVal] LispVal
  | Annot !FileSpan LispVal
  | Number !Integer
  | String !B.ByteString
  | Bool !Bool
  | Syntax !Syntax
  | Undef
  | Proc !Proc
  | AtomMap !AtomMap
  | Ref !LispRef
  | MVar !Int !InferTarget
  | Goal LispVal

type AtomMap = H.HashMap Atom LispVal

-- | A mutable reference. The number identifies the reference in memo tables.
data LispRef = LispRef { refId :: !Int, refCell :: !(IORef LispVal) }

instance Eq LispRef where a == b = refCell a == refCell b

data Proc =
    Builtin !Builtin
  | Closure Closure
  -- | An escape continuation of a @match@ branch.
  | MatchCont !Continuation
  | RefineCallback
  | MmcCompiler
  | MergeMapProc (Maybe MergeStrategy)
  -- | The proof of a theorem, which is only converted to lisp when it is needed.
  | ProofThunk !Atom

data Closure = MkClosure { clId :: !Int, clCode :: !Code, clEnv :: Locals }

-- | A continuation is valid until it is called.
data Continuation = Continuation { contId :: !Int, contValid :: !(IORef Bool) }

data ProcSpec = Exact !Int | AtLeast !Int

validArity :: ProcSpec -> Int -> Bool
validArity (Exact n) i = i == n
validArity (AtLeast n) i = i >= n

arityError :: ProcSpec -> T.Text
arityError = \case
  Exact n -> "expected " <> showT n <> " argument(s)"
  AtLeast n -> "expected at least " <> showT n <> " argument(s)"

-- | Interpret a value as a merge strategy.
mergeStrategy :: LispVal -> IO (Maybe MergeStrategy)
mergeStrategy v = unwrap v >>= \case
  Undef -> return Nothing
  Proc (Builtin MergeMap) -> return $ Just $ MergeAtomMap Nothing
  Proc (MergeMapProc s) -> return $ Just $ MergeAtomMap s
  _ -> return $ Just $ MergeCustom v

showT :: Show a => a -> T.Text
showT = T.pack . show

-- | How to combine the values of a global that is defined in several imported files.
-- Without a strategy the old value is replaced.
data MergeStrategy = MergeAtomMap (Maybe MergeStrategy) | MergeCustom LispVal

procSpec :: Proc -> ProcSpec
procSpec = \case
  Builtin b -> builtinSpec b
  Closure c -> codeSpec (clCode c)
  MatchCont _ -> AtLeast 0
  ProofThunk _ -> AtLeast 0
  MergeMapProc _ -> Exact 2
  RefineCallback -> AtLeast 1
  MmcCompiler -> AtLeast 1

-- * Code

-- | The local variables that are in scope, with the most recent one first.
type Locals = [LispVal]

-- | The code of a lambda expression.
data Code = Code {
  codeId :: !Int,
  -- | The name, if the lambda is the value of a global definition.
  codeName :: Maybe Atom,
  codePos :: !FileSpan,
  codeSpec :: !ProcSpec,
  codeBody :: Ir }

-- | Expressions, where names have been resolved to positions in the list of locals.
data Ir =
    IConst LispVal
  | ILocal !Int
  | IGlobal !Span !Atom
  | IList !Span [Item]
  | IDottedList [Item] Ir
  -- | An application, with the position of the whole expression and of the function.
  | IApp !Bool !Span !Span Ir [Item]
  | IIf Ir Ir Ir
  | ILambda Code
  | IMatch !Bool !Span Ir [Branch]
  -- | Evaluate some expressions in sequence, and return the last one.
  | ISeq [Item] Ir
  | IFocus !Span [Item]
  | ISetMergeStrategy !Span !Atom Ir
  | IGlobalDef { gdFull :: !Span, gdSpan :: !Span, gdName :: !Atom, gdDoc :: Maybe T.Text, gdValue :: Ir }
  -- | Use the result of an expression to close the current goals.
  | IRefine Ir

-- | An expression in a sequence. Definitions are visible in the rest of the sequence.
data Item =
    Eval Ir
  -- | Evaluate an expression only for its effects.
  | Do Ir
  | Def Ir
  -- | Define a new reference, to be the target of recursive calls.
  | DefRef
  -- | Define a value, and also store it in the given reference.
  | DefRec !Int Ir

data Branch = Branch {
  brVars :: !Int,
  brPattern :: Pattern,
  -- | Does the branch bind a continuation that jumps to the next branch?
  brCont :: !Bool,
  brBody :: Ir }

data Pattern =
    PSkip
  | PFail
  | PVar !Int
  | PEqVar !Int
  | PAtom !Atom
  | PString !B.ByteString
  | PBool !Bool
  | PUndef
  | PNumber !Integer
  | PMVarUnknown
  | PMVarAny
  | PMVar Pattern Pattern
  | PGoal Pattern
  | PDottedList [Pattern] Pattern
  -- | A list, or if a number is given, the start of a list with at least that many more elements.
  | PList [Pattern] (Maybe Int)
  | PAnd [Pattern]
  | POr [Pattern]
  | PNot Pattern
  | PTest !Span Ir
  -- | An atom, or a list containing only that atom.
  | PQExprAtom !Atom

-- * Builtins

data Builtin =
    Display | Error | Print | ReportAt | BeginFn | Apply
  | Add | Mul | Pow | Max | Min | Sub | Div | Mod
  | Lt | Le | Gt | Ge | NumEq | Shl | Shr | BAnd | BOr | BXor | BNot
  | Equal | ToString | StringToAtom | StringAppend | StringLen | StringNth | Substr
  | StringToList | ListToString | Not | And | Or | ListFn | Cons | Head | Tail | Nth | Map
  | IsBool | IsAtom | IsPair | IsNull | IsNumber | IsString | IsProc | IsDef | IsRef
  | NewRef | GetRef | SetRef | SetWeak | CopySpan | StackSpan | Async
  | IsAtomMap | NewAtomMap | Lookup | Insert | InsertNew | MergeMap
  | SetTimeout | SetStackLimit | IsMVar | IsGoal | NewMVar | PrettyPrint | NewGoal | GoalType
  | InferType | InferSort | GetMVars | GetGoals | SetGoals | SetCloseFn | LocalCtx
  | ToExpr | Refine | Have | Stat | GetDecl | OnDecls | AddDecl | AddTerm | AddThm
  | GetDoc | SetDoc | NewDummy | CheckProofs | WarnUnnecessaryParens | WarnUnusedVars
  | SetReporting | SetBacktrace | RefineExtraArgs | EvalString | MmcInit
  deriving (Eq, Enum, Bounded)

builtinName :: Builtin -> T.Text
builtinName = fst . builtinInfo

builtinSpec :: Builtin -> ProcSpec
builtinSpec = snd . builtinInfo

builtins :: H.HashMap T.Text Builtin
builtins = H.fromList [(builtinName b, b) | b <- [minBound ..]]

builtinInfo :: Builtin -> (T.Text, ProcSpec)
builtinInfo = \case
  Display -> ("display", Exact 1)
  Error -> ("error", Exact 1)
  Print -> ("print", Exact 1)
  ReportAt -> ("report-at", Exact 3)
  BeginFn -> ("begin", AtLeast 0)
  Apply -> ("apply", AtLeast 2)
  Add -> ("+", AtLeast 0)
  Mul -> ("*", AtLeast 0)
  Pow -> ("^", AtLeast 0)
  Max -> ("max", AtLeast 1)
  Min -> ("min", AtLeast 1)
  Sub -> ("-", AtLeast 1)
  Div -> ("//", AtLeast 1)
  Mod -> ("%", AtLeast 1)
  Lt -> ("<", AtLeast 1)
  Le -> ("<=", AtLeast 1)
  Gt -> (">", AtLeast 1)
  Ge -> (">=", AtLeast 1)
  NumEq -> ("=", AtLeast 1)
  Shl -> ("shl", AtLeast 1)
  Shr -> ("shr", AtLeast 1)
  BAnd -> ("band", AtLeast 0)
  BOr -> ("bor", AtLeast 0)
  BXor -> ("bxor", AtLeast 0)
  BNot -> ("bnot", AtLeast 0)
  Equal -> ("==", AtLeast 1)
  ToString -> ("->string", Exact 1)
  StringToAtom -> ("string->atom", Exact 1)
  StringAppend -> ("string-append", AtLeast 0)
  StringLen -> ("string-len", Exact 1)
  StringNth -> ("string-nth", Exact 2)
  Substr -> ("substr", Exact 3)
  StringToList -> ("string->list", Exact 1)
  ListToString -> ("list->string", Exact 1)
  Not -> ("not", AtLeast 0)
  And -> ("and", AtLeast 0)
  Or -> ("or", AtLeast 0)
  ListFn -> ("list", AtLeast 0)
  Cons -> ("cons", AtLeast 0)
  Head -> ("hd", Exact 1)
  Tail -> ("tl", Exact 1)
  Nth -> ("nth", Exact 2)
  Map -> ("map", AtLeast 1)
  IsBool -> ("bool?", Exact 1)
  IsAtom -> ("atom?", Exact 1)
  IsPair -> ("pair?", Exact 1)
  IsNull -> ("null?", Exact 1)
  IsNumber -> ("number?", Exact 1)
  IsString -> ("string?", Exact 1)
  IsProc -> ("fn?", Exact 1)
  IsDef -> ("def?", Exact 1)
  IsRef -> ("ref?", Exact 1)
  NewRef -> ("ref!", AtLeast 0)
  GetRef -> ("get!", Exact 1)
  SetRef -> ("set!", Exact 2)
  SetWeak -> ("set-weak!", Exact 2)
  CopySpan -> ("copy-span", Exact 2)
  StackSpan -> ("stack-span", Exact 1)
  Async -> ("async", AtLeast 1)
  IsAtomMap -> ("atom-map?", Exact 1)
  NewAtomMap -> ("atom-map!", AtLeast 0)
  Lookup -> ("lookup", AtLeast 2)
  Insert -> ("insert!", AtLeast 2)
  InsertNew -> ("insert", AtLeast 2)
  MergeMap -> ("merge-map", AtLeast 0)
  SetTimeout -> ("set-timeout", Exact 1)
  SetStackLimit -> ("set-stack-limit", Exact 1)
  IsMVar -> ("mvar?", Exact 1)
  IsGoal -> ("goal?", Exact 1)
  NewMVar -> ("mvar!", AtLeast 0)
  PrettyPrint -> ("pp", Exact 1)
  NewGoal -> ("goal", Exact 1)
  GoalType -> ("goal-type", Exact 1)
  InferType -> ("infer-type", Exact 1)
  InferSort -> ("infer-sort", Exact 1)
  GetMVars -> ("get-mvars", AtLeast 0)
  GetGoals -> ("get-goals", AtLeast 0)
  SetGoals -> ("set-goals", AtLeast 0)
  SetCloseFn -> ("set-close-fn", AtLeast 0)
  LocalCtx -> ("local-ctx", Exact 0)
  ToExpr -> ("to-expr", Exact 1)
  Refine -> ("refine", AtLeast 0)
  Have -> ("have", AtLeast 2)
  Stat -> ("stat", Exact 0)
  GetDecl -> ("get-decl", Exact 1)
  OnDecls -> ("on-decls", Exact 1)
  AddDecl -> ("add-decl!", AtLeast 4)
  AddTerm -> ("add-term!", AtLeast 3)
  AddThm -> ("add-thm!", AtLeast 4)
  GetDoc -> ("get-doc", AtLeast 1)
  SetDoc -> ("set-doc!", AtLeast 2)
  NewDummy -> ("dummy!", AtLeast 1)
  CheckProofs -> ("check-proofs", Exact 1)
  WarnUnnecessaryParens -> ("warn-unnecessary-parens", Exact 1)
  WarnUnusedVars -> ("warn-unused-vars", Exact 1)
  SetReporting -> ("set-reporting", AtLeast 1)
  SetBacktrace -> ("set-backtrace", AtLeast 1)
  RefineExtraArgs -> ("refine-extra-args", AtLeast 2)
  EvalString -> ("eval-string", AtLeast 0)
  MmcInit -> ("mmc-init", AtLeast 0)

-- * Inspecting values

-- | Remove annotations and references from the outside of a value.
unwrap :: LispVal -> IO LispVal
unwrap = go (64 :: Int) where
  go n = \case
    Annot _ v -> go n v
    e@(Ref r) | n == 0 -> return e  -- probably a cycle
              | otherwise -> readIORef (refCell r) >>= go (n - 1)
    e -> return e

-- | Remove annotations but not references.
unannot :: LispVal -> LispVal
unannot (Annot _ v) = unannot v
unannot v = v

asRef :: LispVal -> Maybe LispRef
asRef v = case unannot v of
  Ref r -> Just r
  _ -> Nothing

fspanOf :: LispVal -> IO (Maybe FileSpan)
fspanOf = \case
  Ref r -> readIORef (refCell r) >>= fspanOf
  Annot fsp _ -> return (Just fsp)
  _ -> return Nothing

-- | Replace the outer annotations of a value.
respan :: FileSpan -> LispVal -> LispVal
respan fsp = Annot fsp . unannot

asAtom :: LispVal -> IO (Maybe Atom)
asAtom v = (\case Atom a -> Just a; _ -> Nothing) <$> unwrap v

asBool :: LispVal -> IO (Maybe Bool)
asBool v = (\case Bool b -> Just b; _ -> Nothing) <$> unwrap v

truthy :: LispVal -> IO Bool
truthy v = (\case Bool False -> False; _ -> True) <$> unwrap v

isDef :: LispVal -> IO Bool
isDef v = (\case Undef -> False; _ -> True) <$> unwrap v

-- | Is a value other than @#undef@, where a reference to @#undef@ also counts?
isDefStrict :: LispVal -> Bool
isDefStrict v = case unannot v of
  Undef -> False
  _ -> True

isProc, isMVar, isGoal :: LispVal -> IO Bool
isProc v = (\case Proc _ -> True; _ -> False) <$> unwrap v
isMVar v = (\case MVar _ _ -> True; _ -> False) <$> unwrap v
isGoal v = (\case Goal _ -> True; _ -> False) <$> unwrap v

goalType :: LispVal -> IO (Maybe LispVal)
goalType v = (\case Goal t -> Just t; _ -> Nothing) <$> unwrap v

-- | Get the first element of a nonempty list and the rest of it.
uncons :: LispVal -> IO (Maybe (LispVal, LispVal))
uncons v = unwrap v >>= \case
  List (e : es) -> return (Just (e, List es))
  DottedList [] r -> uncons r
  DottedList [e] r -> return (Just (e, r))
  DottedList (e : es) r -> return (Just (e, DottedList es r))
  _ -> return Nothing

-- | The elements of a possibly improper list, and what comes after them.
elements :: LispVal -> IO ([LispVal], LispVal)
elements v = unwrap v >>= \case
  List es -> return (es, List [])
  DottedList es r -> do
    (es', r') <- elements r
    return (es ++ es', r')
  _ -> return ([], v)

-- | The elements of a proper list.
asList :: LispVal -> IO (Maybe [LispVal])
asList v = do
  (es, r) <- elements v
  nil <- isNil r
  return (es <$ guard nil)

isNil :: LispVal -> IO Bool
isNil v = unwrap v >>= \case
  List [] -> return True
  DottedList [] r -> isNil r
  _ -> return False

-- | Is this a proper list with exactly, or at least, the given number of elements?
exactly, listAtLeast :: Int -> LispVal -> IO Bool
exactly n v = maybe False ((== n) . length) <$> asList v
listAtLeast n v = maybe False ((>= n) . length) <$> asList v

-- | Does a possibly improper list have at least the given number of elements?
atLeast :: Int -> LispVal -> IO Bool
atLeast n v = (>= n) . length . fst <$> elements v

dottedList :: [LispVal] -> LispVal -> LispVal
dottedList [] r = r
dottedList es (List es') = List (es ++ es')
dottedList es (DottedList es' r) = DottedList (es ++ es') r
dottedList es r = DottedList es r

-- | Structural equality, looking through annotations and references.
eqLisp :: LispVal -> LispVal -> IO Bool
eqLisp a b = case (unannot a, unannot b) of
  (Ref r, Ref s) | r == s -> return True
  (a', b') -> join (eq <$> unwrap a' <*> unwrap b')
  where
  eq (Atom x) (Atom y) = return (x == y)
  eq (Number x) (Number y) = return (x == y)
  eq (String x) (String y) = return (x == y)
  eq (Bool x) (Bool y) = return (x == y)
  eq (Syntax x) (Syntax y) = return (x == y)
  eq Undef Undef = return True
  eq (MVar x _) (MVar y _) = return (x == y)
  eq (Proc x) (Proc y) = return (eqProc x y)
  eq (List xs) (List ys) = eqAll xs ys
  eq x y | isListLike x && isListLike y = uncons x >>= \case
    Just (e, x') -> uncons y >>= \case
      Just (f, y') -> eqLisp e f &&& eqLisp x' y'
      Nothing -> return False
    Nothing -> uncons y >>= \case
      Just _ -> return False
      Nothing -> join (eqLisp <$> rest x <*> rest y)
  eq _ _ = return False
  eqAll (x : xs) (y : ys) = eqLisp x y &&& eqAll xs ys
  eqAll [] [] = return True
  eqAll _ _ = return False
  eqProc (Builtin x) (Builtin y) = x == y
  eqProc (Closure x) (Closure y) = clId x == clId y
  eqProc (MatchCont x) (MatchCont y) = contId x == contId y
  eqProc _ _ = False
  isListLike = \case List _ -> True; DottedList _ _ -> True; _ -> False
  rest = fmap snd . elements

infixr 3 &&&
-- | Short-circuiting conjunction.
(&&&) :: Monad m => m Bool -> m Bool -> m Bool
a &&& b = a >>= \r -> if r then b else return False
