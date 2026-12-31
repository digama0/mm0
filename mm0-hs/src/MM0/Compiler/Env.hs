-- | The environment: all the sorts, terms, theorems, notations and lisp globals of a file.
module MM0.Compiler.Env where

import Control.Monad
import Control.Monad.State.Strict
import Data.Bits
import qualified Data.ByteString.Char8 as B
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import qualified Data.IntMap.Strict as I
import Data.List (sortOn)
import Data.Maybe
import qualified Data.Sequence as Q
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Vector as V
import Data.Word
import MM0.Compiler.AST (Modifier(..), Modifiers, Prec(..))
import MM0.Compiler.Lisp
import MM0.Compiler.Source

-- * Declarations

data Sort = Sort {
  sName :: !Atom,
  sSpan :: !FileSpan,
  sFull :: !Span,
  sDoc :: Maybe T.Text,
  sMods :: !Modifiers }

-- | A set of bound variables, where bit @i@ is the @i@th bound variable in the context.
type Deps = Word64

data VarType = BoundType !Atom | RegType !Atom !Deps deriving (Eq)

varSort :: VarType -> Atom
varSort (BoundType s) = s
varSort (RegType s _) = s

varTarget :: VarType -> InferTarget
varTarget (BoundType s) = BoundVar s
varTarget (RegType s _) = RegVar s

type VarDecl = (Maybe Atom, VarType)

-- | The maximum number of bound variables in a declaration.
maxBoundVars :: Int
maxBoundVars = 55

tooManyBoundVars :: T.Text
tooManyBoundVars = "too many bound variables (max " <> showT maxBoundVars <> ")"

-- | An expression, where repeated subexpressions are references to a heap.
-- The first elements of the heap are the arguments of the declaration.
data ExprNode =
    ERef !Int
  | EDummy !Atom !Atom
  | EApp !Atom [ExprNode]

type Heap a = V.Vector a

data Expr = Expr { exHeap :: Heap ExprNode, exHead :: ExprNode }

data ProofNode =
    NRef !Int
  | NDummy !Atom !Atom
  | NTerm !Atom [ProofNode]
  -- | A hypothesis, and its statement.
  | NHyp !Int ProofNode
  -- | A theorem application, with its conclusion, and the arguments followed by the subproofs.
  | NThm !Atom ProofNode [ProofNode]
  -- | @NConv tgt conv p@ is a proof of @tgt@, if @conv: tgt = e@ and @p: e@.
  | NConv ProofNode ProofNode ProofNode
  | NRefl ProofNode
  | NSym ProofNode
  | NCong !Atom [ProofNode]
  -- | @NUnfold t es e conv@ is a proof of @t es = e'@ if @t es@ unfolds to @e@ and @conv: e = e'@.
  | NUnfold !Atom [ProofNode] ProofNode ProofNode

data Proof = MkProof {
  prHeap :: Heap ProofNode,
  prHyps :: [ProofNode],
  prHead :: ProofNode }

data TermKind = TermDecl | DefDecl (Maybe Expr)

data Term = Term {
  tName :: !Atom,
  -- | The number of terms that were declared before this one.
  tIndex :: !Int,
  tSpan :: !FileSpan,
  tFull :: !Span,
  tVis :: !Modifiers,
  tDoc :: Maybe T.Text,
  tArgs :: [VarDecl],
  tRet :: !(Atom, Deps),
  tKind :: TermKind }

data ThmKind = Axiom | Theorem (Maybe Proof)

data Thm = Thm {
  thName :: !Atom,
  thSpan :: !FileSpan,
  thFull :: !Span,
  thVis :: !Modifiers,
  thDoc :: Maybe T.Text,
  thArgs :: [VarDecl],
  thHeap :: Heap ExprNode,
  thHyps :: [(Maybe Atom, ExprNode)],
  thRet :: ExprNode,
  thKind :: ThmKind }

data Decl = TermD !Term | ThmD !Thm

declSpan :: Decl -> FileSpan
declSpan (TermD t) = tSpan t
declSpan (ThmD t) = thSpan t

declDoc :: Decl -> Maybe T.Text
declDoc (TermD t) = tDoc t
declDoc (ThmD t) = thDoc t

-- | A string in an output command.
data OutputString = OutputString {
  osSpan :: !FileSpan,
  osHeap :: Heap ExprNode,
  osExprs :: [ExprNode] }

-- | The things in a file, in the order that they appear.
data StmtTrace = SortS !Atom | DeclS !Atom | GlobalS !Atom | OutputS OutputString

-- * Notations

data Literal = VarLit !Int !Prec | ConstLit !T.Text

data NotaInfo = NotaInfo {
  niSpan :: !FileSpan,
  niTerm :: !Atom,
  niArgs :: !Int,
  niRassoc :: Maybe Bool,
  niLits :: [Literal] }

data Coe = Coe !FileSpan !Atom | CoeTrans Coe !Atom Coe

data ParserEnv = ParserEnv {
  peDelimsL, peDelimsR :: S.Set Char,
  peConsts :: H.HashMap T.Text (FileSpan, Prec),
  pePrefixes, peInfixes :: H.HashMap T.Text NotaInfo,
  peCoes :: H.HashMap Atom (H.HashMap Atom Coe),
  -- | The provable sort that each sort coerces to.
  peCoeProv :: H.HashMap Atom Atom,
  -- | The notations for a term: is it a coercion, and the tokens that are prefixes or infixes.
  peDeclNota :: H.HashMap Atom (Bool, [(T.Text, Bool)]) }

emptyParserEnv :: ParserEnv
emptyParserEnv = ParserEnv S.empty S.empty H.empty H.empty H.empty H.empty H.empty H.empty

-- * The environment

data LispData = LispData {
  ldSource :: Maybe (FileSpan, Span),
  ldDoc :: Maybe T.Text,
  ldValue :: LispVal,
  ldMerge :: Maybe MergeStrategy }

data Env = Env {
  eSorts :: H.HashMap Atom Sort,
  eDecls :: H.HashMap Atom Decl,
  eStmts :: Q.Seq StmtTrace,
  eLisp :: H.HashMap Atom LispData,
  eParser :: ParserEnv,
  eTerms :: !Int }

emptyEnv :: Env
emptyEnv = Env H.empty H.empty Q.empty H.empty emptyParserEnv 0

getTerm :: Env -> Atom -> Maybe Term
getTerm env a = H.lookup a (eDecls env) >>= \case
  TermD t -> Just t
  _ -> Nothing

getThm :: Env -> Atom -> Maybe Thm
getThm env a = H.lookup a (eDecls env) >>= \case
  ThmD t -> Just t
  _ -> Nothing

hasMod :: Env -> Atom -> Modifier -> Bool
hasMod env s m = maybe False (S.member m . sMods) (H.lookup s (eSorts env))

-- | The provable sorts, in order of declaration.
provableSorts :: Env -> [Atom]
provableSorts env = [s | SortS s <- toList (eStmts env), hasMod env s Provable]

-- | The provable sort that a sort coerces to, which may be the sort itself.
coeProvable :: Env -> Atom -> Maybe Atom
coeProvable env s
  | hasMod env s Provable = Just s
  | otherwise = H.lookup s (peCoeProv (eParser env))

getCoe :: Env -> Atom -> Atom -> Maybe Coe
getCoe env s1 s2 = H.lookup s1 (peCoes (eParser env)) >>= H.lookup s2

-- | Apply the terms of a coercion.
applyCoe :: Maybe FileSpan -> Coe -> LispVal -> LispVal
applyCoe fsp = go where
  go (Coe _ t) e = maybe id Annot fsp (List [Atom t, e])
  go (CoeTrans c1 _ c2) e = go c2 (go c1 e)

-- * Adding declarations

-- | A declaration conflicts with a previous one.
data Redeclaration = Redeclaration { rdMessage :: T.Text, rdOther :: !FileSpan }

redeclarationError :: Span -> Redeclaration -> Diagnostic
redeclarationError sp (Redeclaration msg other) =
  errorWith sp msg [(other, "previously declared here")]

addSort :: Sort -> Env -> Either Redeclaration Env
addSort s env = case H.lookup (sName s) (eSorts env) of
  Nothing -> Right env {
    eSorts = H.insert (sName s) s (eSorts env),
    eStmts = eStmts env Q.|> SortS (sName s) }
  Just old | sMods old == sMods s -> Right env
           | otherwise -> Left (Redeclaration ("sort '" <> sName s <> "' redeclared") (sSpan old))

-- | Add a term or theorem. It is not an error to add the same declaration again.
addDecl :: Decl -> Env -> Either Redeclaration Env
addDecl d env = case (d, H.lookup name (eDecls env)) of
  (_, Nothing) -> Right env {
    eDecls = H.insert name d' (eDecls env),
    eStmts = eStmts env Q.|> DeclS name,
    eTerms = case d of TermD _ -> eTerms env + 1; _ -> eTerms env }
  (TermD t, Just (TermD old)) | tSpan old == tSpan t -> Right env
  (ThmD t, Just (ThmD old)) | thSpan old == thSpan t -> Right env
  (_, Just old) -> Left (Redeclaration (kind <> " '" <> name <> "' redeclared") (declSpan old))
  where
  (kind, name, d') = case d of
    TermD t -> ("term", tName t, TermD t {tIndex = eTerms env})
    ThmD t -> ("theorem", thName t, d)

checkTermArgs :: Env -> Span -> Atom -> Int -> Either Diagnostic ()
checkTermArgs env sp t n = forM_ (getTerm env t) $ \td ->
  when (length (tArgs td) /= n) $
    Left (errorWith sp "incorrect number of arguments" [(tSpan td, "declared here")])

-- * Adding notations

modifyParser :: (ParserEnv -> ParserEnv) -> Env -> Env
modifyParser f env = env {eParser = f (eParser env)}

addDelimiters :: B.ByteString -> B.ByteString -> ParserEnv -> ParserEnv
addDelimiters ls rs pe = pe {
  peDelimsL = peDelimsL pe <> S.fromList (B.unpack ls),
  peDelimsR = peDelimsR pe <> S.fromList (B.unpack rs) }

-- | Adding notations fails with the positions of the old and new definition.
type AddNota = ParserEnv -> Either (FileSpan, FileSpan) ParserEnv

addConst :: T.Text -> FileSpan -> Prec -> AddNota
addConst tk fsp p pe = case H.lookup tk (peConsts pe) of
  Nothing -> Right pe {peConsts = H.insert tk (fsp, p) (peConsts pe)}
  Just (old, p') | p == p' -> Right pe
                 | otherwise -> Left (old, fsp)

addNotaInfo :: T.Text -> NotaInfo -> H.HashMap T.Text NotaInfo ->
  Either (FileSpan, FileSpan) (H.HashMap T.Text NotaInfo)
addNotaInfo tk n m = case H.lookup tk m of
  Nothing -> Right (H.insert tk n m)
  Just old | niSpan old == niSpan n -> Right m
           | otherwise -> Left (niSpan old, niSpan n)

addPrefix, addInfix :: T.Text -> NotaInfo -> AddNota
addPrefix tk n pe = do
  m <- addNotaInfo tk n (pePrefixes pe)
  return (addDeclNota tk n False pe) {pePrefixes = m}
addInfix tk n pe = do
  m <- addNotaInfo tk n (peInfixes pe)
  return (addDeclNota tk n True pe) {peInfixes = m}

addDeclNota :: T.Text -> NotaInfo -> Bool -> ParserEnv -> ParserEnv
addDeclNota tk n infx pe = pe {
  peDeclNota = H.insertWith (\_ (c, ns) -> (c, add ns)) (niTerm n) (False, [(tk, infx)]) (peDeclNota pe) }
  where add ns = if (tk, infx) `elem` ns then ns else ns ++ [(tk, infx)]

-- | Describe the path of a coercion.
showCoe :: Coe -> Atom -> Atom -> (T.Text, [(FileSpan, T.Text)])
showCoe c0 s1 s2 = (T.concat (s1 : arrows), related) where
  (arrows, related) = unzip (go c0 s1 s2)
  go (Coe fsp _) l r = [(" -> " <> r, (fsp, l <> " -> " <> r))]
  go (CoeTrans c m c') l r = go c l m ++ go c' m r

-- | Add a coercion and everything that follows from transitivity.
addCoe :: Span -> Atom -> Atom -> FileSpan -> Atom -> Env -> Either Diagnostic Env
addCoe sp s1 s2 fsp t env = case getCoe env s1 s2 of
  Just (Coe fsp' t') | fsp == fsp' && t == t' -> finish coes
  _ -> foldM insert coes todo >>= finish
  where
  coes = peCoes (eParser env)
  c1 = Coe fsp t
  todo = [(sl, s2, CoeTrans c s1 c1) | (sl, m) <- sortOn fst (H.toList coes), Just c <- [H.lookup s1 m]]
    ++ [(s1, s2, c1)]
    ++ [(s1, sr, CoeTrans c1 s2 c) | (sr, c) <- sortOn fst (maybe [] H.toList (H.lookup s2 coes))]
  insert m (sl, sr, c)
    | sl == sr = let (msg, related) = showCoe c sl sr in
      Left (errorWith sp ("coercion cycle detected: " <> msg) related)
    | Just c' <- H.lookup sl m >>= H.lookup sr =
      let (msg1, related1) = showCoe c' sl sr
          (msg2, related2) = showCoe c sl sr
      in Left (errorWith sp ("coercion diamond detected: " <> msg1 <> ";   " <> msg2) (related1 ++ related2))
    | otherwise = Right (H.insertWith H.union sl (H.singleton sr c) m)
  finish m = do
    env' <- updateProvs sp (modifyParser (\pe -> pe {peCoes = m}) env)
    return $ modifyParser (\pe -> pe {
      peDeclNota = H.insertWith (\_ (_, ns) -> (True, ns)) t (True, []) (peDeclNota pe)}) env'

-- | Recalculate which provable sort each sort coerces to.
updateProvs :: Span -> Env -> Either Diagnostic Env
updateProvs sp env = do
  provs <- foldM insert H.empty
    [(s1, s2, c) | (s1, m) <- H.toList (peCoes (eParser env)), (s2, c) <- H.toList m, hasMod env s2 Provable]
  return $ modifyParser (\pe -> pe {peCoeProv = fst <$> provs}) env
  where
  insert m (s1, s2, c) = case H.lookup s1 m of
    Nothing -> Right (H.insert s1 (s2, c) m)
    Just (s2', c') ->
      let (msg1, related1) = showCoe c s1 s2
          (msg2, related2) = showCoe c' s1 s2'
      in Left (errorWith sp ("coercion diamond to provable detected:\n" <> msg1 <> " provable\n" <>
        msg2 <> " provable") (related1 ++ related2))

-- * Merging environments

-- | Add a sort or declaration from another environment. The result is the new environment and
-- errors, or an error if the rest of the file cannot be used either.
mergeStmt :: Span -> Env -> StmtTrace -> Env -> Either Diagnostic (Env, [Diagnostic])
mergeStmt sp other s env = case s of
  SortS a | Just t <- H.lookup a (eSorts other) -> add (sSpan t) False (addSort t env)
  DeclS a | Just d <- H.lookup a (eDecls other) ->
    add (declSpan d) (not (sameKind d (H.lookup a (eDecls env)))) (addDecl d env)
  OutputS _ -> Right (env {eStmts = eStmts env Q.|> s}, [])
  _ -> Right (env, [])
  where
  sameKind (TermD _) (Just (ThmD _)) = False
  sameKind (ThmD _) (Just (TermD _)) = False
  sameKind _ _ = True
  add new fatal = \case
    Right env' -> Right (env', [])
    Left (Redeclaration msg old)
      | fatal -> Left e
      | otherwise -> Right (env, [e])
      where e = errorWith sp msg [(new, "previously declared here"), (old, "previously declared here")]

-- | Add the notations from another environment.
mergeParser :: Span -> ParserEnv -> Env -> (Env, [Diagnostic])
mergeParser sp other env0 = finish (foldl coe (foldl nota (env0, []) notas) coes) where
  delimiters = modifyParser $ \pe -> pe {
    peDelimsL = peDelimsL pe <> peDelimsL other,
    peDelimsR = peDelimsR pe <> peDelimsR other }
  sorted = sortOn fst . H.toList
  notas =
    [(addConst tk fsp p, "constant '" <> tk <> "' declared with two precedences")
      | (tk, (fsp, p)) <- sorted (peConsts other)] ++
    [(addPrefix tk n, "constant '" <> tk <> "' declared twice") | (tk, n) <- sorted (pePrefixes other)] ++
    [(addInfix tk n, "constant '" <> tk <> "' declared twice") | (tk, n) <- sorted (peInfixes other)]
  nota (env, errs) (f, msg) = case f (eParser env) of
    Right pe -> (env {eParser = pe}, errs)
    Left (d1, d2) -> (env, errs ++ [errorWith sp msg [(d1, "declared here"), (d2, "declared here")]])
  coes = [(s1, s2, fsp, t) | (s1, m) <- sorted (peCoes other), (s2, Coe fsp t) <- sorted m]
  coe (env, errs) (s1, s2, fsp, t) = attempt errs env (addCoe sp s1 s2 fsp t env)
  finish (env, errs) = let env' = delimiters env in attempt errs env' (updateProvs sp env')
  attempt errs env = either (\e -> (env, errs ++ [e])) (, errs)

-- * Converting declarations to lisp

-- | The elements of a list corresponding to the variables in a set.
selectDeps :: Deps -> [a] -> [a]
selectDeps ds xs = [x | (i, x) <- zip [0 ..] xs, testBit ds i]

-- | The names of the bound variables in a list of binders.
boundVars :: [VarDecl] -> [Atom]
boundVars args = [fromMaybe "_" a | (a, BoundType _) <- args]

bindersToLisp :: [VarDecl] -> LispVal
bindersToLisp args = List (go [] args) where
  go _ [] = []
  go bvs ((a, ty) : rest) = List (x : Atom (varSort ty) : deps) : go bvs' rest where
    x = Atom (fromMaybe "_" a)
    (deps, bvs') = case ty of
      BoundType _ -> ([], bvs ++ [x])
      RegType _ ds -> ([List (selectDeps ds bvs)], bvs)

argNames :: [VarDecl] -> [LispVal]
argNames args = [Atom (fromMaybe "_" a) | (a, _) <- args]

-- | Convert the heap to lisp values, starting with the given values for the arguments.
heapToLisp :: (V.Vector LispVal -> a -> LispVal) -> [LispVal] -> Heap a -> V.Vector LispVal
heapToLisp f args heap = res where
  res = V.imap (\i e -> if i < n then args' V.! i else f res e) heap
  args' = V.fromList args
  n = V.length args'

exprToLisp :: V.Vector LispVal -> ExprNode -> LispVal
exprToLisp heap = go where
  go (ERef i) = heap V.! i
  go (EDummy a _) = Atom a
  go (EApp t es) = List (Atom t : map go es)

-- | Convert the value of a definition to lisp.
defToLisp :: [VarDecl] -> Expr -> LispVal
defToLisp args (Expr heap e) = exprToLisp (heapToLisp exprToLisp (argNames args) heap) e

proofToLisp :: [Maybe Atom] -> V.Vector LispVal -> ProofNode -> LispVal
proofToLisp hyps heap = go where
  hyps' = V.fromList hyps
  go = \case
    NRef i -> heap V.! i
    NDummy a _ -> Atom a
    NTerm t es -> List (Atom t : map go es)
    NCong t es -> List (Atom t : map go es)
    NHyp i _ -> Atom (fromMaybe "_" (hyps' V.! i))
    NThm t _ es -> List (Atom t : map go es)
    NConv t c p -> List [Atom ":conv", go t, go c, go p]
    NRefl e -> go e
    NSym c -> List [Atom ":sym", go c]
    NUnfold t es _ c -> List [Atom ":unfold", Atom t, List (map go es), go c]

-- | The dummy variables of a definition or proof, as pairs of a variable and its sort.
dummiesToLisp :: [(Atom, Atom)] -> LispVal
dummiesToLisp ds = List [List [Atom a, Atom s] | (a, s) <- ds]

exprDummies :: Expr -> [(Atom, Atom)]
exprDummies (Expr heap e) = concatMap go (V.toList heap ++ [e]) where
  go = \case
    ERef _ -> []
    EDummy a s -> [(a, s)]
    EApp _ es -> concatMap go es

proofDummies :: Proof -> [(Atom, Atom)]
proofDummies (MkProof heap _ e) = concatMap go (V.toList heap ++ [e]) where
  go = \case
    NDummy a s -> [(a, s)]
    NTerm _ es -> concatMap go es
    NCong _ es -> concatMap go es
    NThm _ _ es -> concatMap go es
    NConv t c p -> concatMap go [t, c, p]
    NRefl e' -> go e'
    NSym c -> go c
    NUnfold _ es _ c -> concatMap go (es ++ [c])
    _ -> []

-- | The hypotheses and conclusion of a theorem, for the given arguments.
instantiate :: Thm -> [LispVal] -> ([LispVal], LispVal)
instantiate t args = (conv . snd <$> thHyps t, conv (thRet t))
  where conv = exprToLisp (heapToLisp exprToLisp args (thHeap t))

-- | The value of a definition for the given arguments, where the dummy variables with the
-- given sorts are replaced by the result of an action. Shared subterms are only visited once.
unfoldDef :: Monad m => (Atom -> m LispVal) -> [LispVal] -> Expr -> m LispVal
unfoldDef dummy args (Expr heap e0) = evalStateT (go e0) (I.fromList (zip [0 ..] args)) where
  go = \case
    ERef i -> gets (I.lookup i) >>= \case
      Just e -> return e
      Nothing -> go (heap V.! i) >>= \e -> e <$ modify (I.insert i e)
    EDummy _ s -> lift (dummy s)
    EApp t es -> List . (Atom t :) <$> mapM go es
