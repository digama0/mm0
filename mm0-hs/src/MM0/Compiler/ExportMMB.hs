-- | Writing an environment as a binary proof file.
module MM0.Compiler.ExportMMB (exportMMB) where

import Control.Monad
import Control.Monad.State.Strict
import Data.Bits
import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Char8 as BC
import qualified Data.ByteString.Lazy as BL
import Data.Foldable (toList)
import qualified Data.HashMap.Strict as H
import qualified Data.IntMap.Strict as I
import Data.List (mapAccumL)
import Data.Maybe
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Vector as V
import Data.Word
import MM0.Compiler.AST (Modifier(..), Prec(..))
import MM0.Compiler.Env
import MM0.Compiler.Lisp
import MM0.Compiler.Source

-- * Commands

-- | Write a command with a variable length argument.
command :: Word8 -> Int -> BB.Builder
command c n
  | n == 0 = BB.word8 c
  | n < 0x100 = BB.word8 (c .|. 0x40) <> BB.word8 (fromIntegral n)
  | n < 0x10000 = BB.word8 (c .|. 0x80) <> BB.word16LE (fromIntegral n)
  | otherwise = BB.word8 (c .|. 0xC0) <> BB.word32LE (fromIntegral n)

-- | Write a statement. The argument is the length of the whole statement.
statement :: Word8 -> B.ByteString -> BB.Builder
statement c body
  | len + 2 < 0x100 = BB.word8 (c .|. 0x40) <> BB.word8 (fromIntegral (len + 2)) <> BB.byteString body
  | len + 3 < 0x10000 = BB.word8 (c .|. 0x80) <> BB.word16LE (fromIntegral (len + 3)) <> BB.byteString body
  | otherwise = BB.word8 (c .|. 0xC0) <> BB.word32LE (fromIntegral (len + 5)) <> BB.byteString body
  where len = B.length body

-- | The commands in proofs.
cTerm, cTermSave, cRef, cDummy, cThm, cThmSave, cHyp, cConv, cRefl, cSym, cCong, cUnfold,
  cConvCut, cConvSave, cSave, cSorry :: Word8
cTerm = 0x10; cTermSave = 0x11; cRef = 0x12; cDummy = 0x13; cThm = 0x14; cThmSave = 0x15
cHyp = 0x16; cConv = 0x17; cRefl = 0x18; cSym = 0x19; cCong = 0x1A; cUnfold = 0x1B
cConvCut = 0x1C; cConvSave = 0x1E; cSave = 0x1F; cSorry = 0x20

-- | The commands for matching the statement of a definition or theorem.
uTerm, uTermSave, uRef, uDummy, uHyp :: Word8
uTerm = 0x30; uTermSave = 0x31; uRef = 0x32; uDummy = 0x33; uHyp = 0x36

-- * Writing expressions and proofs

-- | The numbers of the sorts, terms and theorems.
data Numbers = Numbers {
  nSort, nTerm, nThm :: Atom -> Int,
  -- | The number of arguments of each theorem.
  nThmArgs :: H.HashMap Atom Int }

data WState = WState {
  -- | The positions of the heap elements in the heap of the verifier.
  wsMap :: !(I.IntMap Int),
  wsNext :: !Int,
  wsOut :: !BB.Builder,
  -- | The dummy variables that were created, with the last one first.
  wsDummies :: [Atom] }

type Write = State WState

runWrite :: Int -> Write a -> (B.ByteString, [Atom])
runWrite nargs m = (BL.toStrict (BB.toLazyByteString (wsOut st <> BB.word8 0)), reverse (wsDummies st)) where
  st = execState m (WState (I.fromList [(i, i) | i <- [0 .. nargs - 1]]) nargs mempty [])

cmd :: Word8 -> Int -> Write ()
cmd c n = modify' $ \st -> st {wsOut = wsOut st <> command c n}

-- | The verifier adds an element to the heap.
push :: Write Int
push = state $ \st -> (wsNext st, st {wsNext = wsNext st + 1})

setIndex :: Int -> Int -> Write ()
setIndex i n = modify' $ \st -> st {wsMap = I.insert i n (wsMap st)}

getIndex :: Int -> Write (Maybe Int)
getIndex i = gets (I.lookup i . wsMap)

pushDummy :: Numbers -> Atom -> Atom -> Write Int
pushDummy ns a s = do
  cmd cDummy (nSort ns s)
  modify' $ \st -> st {wsDummies = a : wsDummies st}
  push

-- | Construct a heap element the first time that it is used, and refer to it after that.
heapRef :: (Bool -> a -> Write Int) -> Heap a -> Int -> Write Int
heapRef go heap i = getIndex i >>= \case
  Just n -> n <$ cmd cRef n
  Nothing -> do
    n <- go True (heap V.! i)
    n <$ setIndex i n

-- | Apply a command to elements of the stack, and save it if it is a heap element.
apply :: Word8 -> Word8 -> Int -> Bool -> Write Int
apply c cSaved n save = if save then cmd cSaved n >> push else 0 <$ cmd c n

writeExpr :: Numbers -> Heap ExprNode -> ExprNode -> Write ()
writeExpr ns heap = void . go False where
  go save = \case
    ERef i -> heapRef go heap i
    EDummy a s -> pushDummy ns a s
    EApp t es -> mapM_ (go False) es >> apply cTerm cTermSave (nTerm ns t) save

-- | Write a proof, given the positions of the hypotheses.
writeProof :: Numbers -> Heap ProofNode -> V.Vector Int -> ProofNode -> Write ()
writeProof ns heap hyps = void . go False where
  go save = \case
    NRef i -> heapRef go heap i
    NDummy a s -> pushDummy ns a s
    NTerm t es -> mapM_ (go False) es >> apply cTerm cTermSave (nTerm ns t) save
    NHyp i _ -> let n = hyps V.! i in n <$ cmd cRef n
    NThm t ret es -> do
      let (args, subproofs) = splitAt (nargs t) es
      mapM_ (go False) (subproofs ++ args ++ [ret])
      apply cThm cThmSave (nThm ns t) save
    NConv tgt c p -> do
      mapM_ (go False) [tgt, p]
      cmd cConv 0
      conv c
      if save then cmd cSave 0 >> push else return 0
    _ -> error "unexpected conversion"

  conv = \case
    NRef i -> getIndex i >>= \case
      Just n -> cmd cRef n
      Nothing -> case heap V.! i of
        c | isTrivial c -> conv c
          | otherwise -> cmd cConvCut 0 >> conv c >> cmd cConvSave 0 >> push >>= setIndex i
    NRefl _ -> cmd cRefl 0
    NSym c -> cmd cSym 0 >> conv c
    NCong _ cs -> cmd cCong 0 >> mapM_ conv cs
    NUnfold _ _ e c -> go False e >> cmd cUnfold 0 >> conv c
    _ -> error "expected a conversion"

  isTrivial = \case NRefl _ -> True; NRef _ -> True; _ -> False
  nargs t = fromMaybe 0 (H.lookup t (nThmArgs ns))

-- | Write the commands that match an expression. The first argument has the heap elements that
-- are equal to the expression.
writeUnify :: Numbers -> Heap ExprNode -> ExprNode -> Write ()
writeUnify ns heap = go [] where
  go saves = \case
    ERef i -> getIndex i >>= \case
      Just n -> cmd uRef n >> commit saves n
      Nothing -> go (i : saves) (heap V.! i)
    EDummy _ s -> push >>= commit saves >> cmd uDummy (nSort ns s)
    EApp t es -> do
      if null saves then cmd uTerm (nTerm ns t) else push >>= commit saves >> cmd uTermSave (nTerm ns t)
      mapM_ (go []) es
  commit saves n = forM_ saves (`setIndex` n)

-- * The file

-- | The number of bytes to add to align a position.
padding :: Int -> Int
padding pos = negate pos .&. 7

align :: Int -> BB.Builder
align pos = BB.byteString (B.replicate (padding pos) 0)

-- | Encode the environment. The debugging tables are left out if @strip@ is set. The result
-- includes some warnings.
exportMMB :: Bool -> Env -> (BL.ByteString, [T.Text])
exportMMB strip env = (BB.toLazyByteString file, proofWarnings ++ (if strip then [] else notaWarnings)) where
  stmts = toList (eStmts env)
  sorts = [eSorts env H.! s | SortS s <- stmts]
  decls = [eDecls env H.! s | DeclS s <- stmts]
  terms = [t | TermD t <- decls]
  thms = [t | ThmD t <- decls]
  ns = numbers sorts terms thms
  sortBits s = sum [bit i | (i, m) <- zip [0 ..] [Pure, Strict, Provable, Free], S.member m (sMods s)] :: Word8

  file = mconcat [
    "MM0B", BB.word8 1, BB.word8 (fromIntegral (length sorts)), BB.word16LE 0,
    word32 (length terms), word32 (length thms), word32 termPos, word32 thmPos, word32 proofPos,
    BB.word32LE 0, word64 (if strip then 0 else indexPos),
    foldMap (BB.word8 . sortBits) sorts, align (40 + length sorts),
    termTable, align termEnd, thmTable,
    proofs, BB.word8 0,
    if strip then BB.word32LE 0 else index]

  termPos = let n = 40 + length sorts in n + padding n
  (termEnd, termTable) = table termPos (map (termEntry ns) terms)
  thmPos = termEnd + padding termEnd
  (proofPos, thmTable) = table thmPos (map (thmEntry ns) thms)
  (proofEnd, (proofs, proofWarnings, names)) = writeStatements env ns proofPos stmts
  (indexPos, index, notaWarnings) = writeIndex env (proofEnd + 1) names

word32, word64 :: Int -> BB.Builder
word32 = BB.word32LE . fromIntegral
word64 = BB.word64LE . fromIntegral

numbers :: [Sort] -> [Term] -> [Thm] -> Numbers
numbers sorts terms thms = Numbers (number sName sorts) (number tName terms) (number thName thms)
  (H.fromList [(thName t, length (thArgs t)) | t <- thms])
  where number f xs = let m = H.fromList (zip (map f xs) [0 ..]) in (m H.!)

-- | A table with fixed size headers, which have the positions of the bodies that follow it.
table :: Int -> [(Int -> BB.Builder, B.ByteString)] -> (Int, BB.Builder)
table start entries = (end, mconcat headers <> mconcat bodies) where
  (end, results) = mapAccumL step (start + 8 * length entries) entries
  (headers, bodies) = unzip results
  step pos (header, body) = let pos' = pos + padding pos in
    (pos' + B.length body, (header pos', align pos <> BB.byteString body))

binderTypes :: Numbers -> [VarDecl] -> BB.Builder
binderTypes ns = mconcat . snd . mapAccumL binder 1 where
  binder bv (_, BoundType s) = (bv * 2, varType ns True s bv)
  binder bv (_, RegType s ds) = (bv, varType ns False s ds)

varType :: Numbers -> Bool -> Atom -> Deps -> BB.Builder
varType ns bound s ds =
  BB.word64LE ((if bound then bit 63 else 0) .|. (fromIntegral (nSort ns s) `shiftL` 56) .|. ds)

strict :: BB.Builder -> B.ByteString
strict = BL.toStrict . BB.toLazyByteString

termEntry :: Numbers -> Term -> (Int -> BB.Builder, B.ByteString)
termEntry ns t = (header, strict body) where
  nargs = length (tArgs t)
  header pos = BB.word16LE (fromIntegral nargs) <>
    BB.word8 (fromIntegral (nSort ns (fst (tRet t))) .|. (case tKind t of TermDecl -> 0; _ -> 0x80)) <>
    BB.word8 0 <> word32 pos
  body = binderTypes ns (tArgs t) <> uncurry (varType ns False) (tRet t) <> case tKind t of
    TermDecl -> mempty
    DefDecl e -> let Expr heap e' = definition t e in BB.byteString $ fst $ runWrite nargs $ writeUnify ns heap e'

definition :: Term -> Maybe Expr -> Expr
definition t = fromMaybe (error ("def " ++ T.unpack (tName t) ++ " missing value"))

thmEntry :: Numbers -> Thm -> (Int -> BB.Builder, B.ByteString)
thmEntry ns t = (header, strict body) where
  nargs = length (thArgs t)
  header pos = BB.word16LE (fromIntegral nargs) <> BB.word16LE 0 <> word32 pos
  body = binderTypes ns (thArgs t) <> BB.byteString (fst $ runWrite nargs $ do
    writeUnify ns (thHeap t) (thRet t)
    forM_ (reverse (thHyps t)) $ \(_, h) -> cmd uHyp 0 >> writeUnify ns (thHeap t) h)

-- * Statements

data NameKind = SortN | TermN | ThmN deriving (Eq)

-- | The names in a statement, and the position of the statement.
data NameData = NameData {
  ndKind :: NameKind,
  ndName :: Atom,
  ndPos :: !Int,
  ndVars, ndHyps :: [Atom] }

writeStatements :: Env -> Numbers -> Int -> [StmtTrace] -> (Int, (BB.Builder, [T.Text], [NameData]))
writeStatements env ns start stmts = (end, (mconcat outs, concat warnings, concat names)) where
  (end, (outs, warnings, names)) = unzip3 <$> mapAccumL step start (mapMaybe write stmts)
  step pos (out, warning, name) = (pos + B.length out, (BB.byteString out, warning, [name pos]))

  write = \case
    SortS s -> Just (strict (statement 0x04 ""), [], \pos -> NameData SortN s pos [] [])
    DeclS a -> Just $ case eDecls env H.! a of
      TermD t -> writeTerm t
      ThmD t -> writeThm t
    _ -> Nothing

  variableNames = map (fromMaybe "_" . fst)

  writeTerm t = (strict stmt, [], \pos -> NameData TermN (tName t) pos (variableNames (tArgs t) ++ ds) []) where
    (stmt, ds) = case tKind t of
      TermDecl -> (statement 0x05 "", [])
      DefDecl e ->
        let Expr heap e' = definition t e
            (body, ds') = runWrite (length (tArgs t)) (writeExpr ns heap e')
        in (statement (if tVis t == S.singleton Local then 0x0D else 0x05) body, ds')

  writeThm t = (strict (statement code body), warning, \pos ->
      NameData ThmN (thName t) pos (variableNames (thArgs t) ++ ds) (variableNames (thHyps t))) where
    (body, ds) = runWrite (length (thArgs t)) $ case thKind t of
      Theorem (Just (MkProof heap hyps p)) -> do
        hyps' <- foldM (\hs h -> do
          writeProof ns heap hs (hypothesis heap h)
          cmd cHyp 0
          V.snoc hs <$> push) V.empty hyps
        writeProof ns heap hyps' p
      kind -> do
        forM_ (thHyps t) $ \(_, h) -> writeExpr ns (thHeap t) h >> cmd cHyp 0 >> push
        writeExpr ns (thHeap t) (thRet t)
        case kind of
          Axiom -> return ()
          Theorem _ -> cmd cSorry 0
    warning = ["theorem " <> thName t <> " contains sorry" | Theorem Nothing <- [thKind t]]
    code = case thKind t of
      Axiom -> 0x02
      _ | thVis t == S.singleton Pub -> 0x06
        | otherwise -> 0x0E

  hypothesis heap = \case
    NRef i -> hypothesis heap (heap V.! i)
    NHyp _ e -> e
    _ -> error "expected a hypothesis"

-- * Debugging tables

-- | Write the names, notations and other information that is not needed to verify the file.
writeIndex :: Env -> Int -> [NameData] -> (Int, BB.Builder, [T.Text])
writeIndex env start names = (indexPos, body, warnings) where
  (sorts, decls) = (filter ((== SortN) . ndKind) names, [n | k <- [TermN, ThmN], n <- names, ndKind n == k])
  thms = filter ((== ThmN) . ndKind) decls

  -- Every name is stored once
  allNames = map ndName names ++ concatMap ndVars decls ++ concatMap ndHyps thms
  (stringEnd, positions, strings) = foldl' addString (start, H.empty, mempty) allNames
  addString st@(pos, m, out) a
    | H.member a m = st
    | otherwise = let s = encode a in
      (pos + B.length s + 1, H.insert a pos m, out <> BB.byteString s <> BB.word8 0)
  position a = word64 (positions H.! a)

  varLists = concat [ndVars n : [ndHyps n | ndKind n == ThmN] | n <- decls]
  listPos = stringEnd + padding stringEnd
  listPositions = scanl (\pos vs -> pos + 8 * (length vs + 1)) listPos varLists
  variables = foldMap (\vs -> word64 (length vs) <> foldMap position vs) varLists
  (varPositions, hypPositions) = splitLists (map ndKind decls) listPositions
  splitLists (ThmN : ks) (p : q : ps) = let (vs, hs) = splitLists ks ps in (p : vs, q : hs)
  splitLists (_ : ks) (p : ps) = let (vs, hs) = splitLists ks ps in (p : vs, hs)
  splitLists _ _ = ([], [])

  namePos = last listPositions
  nameTable = foldMap (\n -> word64 (ndPos n) <> position (ndName n)) (sorts ++ decls)
  varPos = namePos + 16 * length names
  hypPos = varPos + 8 * length decls
  delimPos = hypPos + 8 * length thms
  pe = eParser env
  delims = strict (foldMap (\s -> BB.byteString (BC.pack (S.toList s)) <> BB.word8 0) [peDelimsL pe, peDelimsR pe])
  delimEnd = delimPos + B.length delims
  notaPos = delimEnd + padding delimEnd
  (notations, warnings) = notationTable env notaPos [ndName n | n <- decls, ndKind n == TermN]
  notaEnd = notaPos + B.length notations
  indexPos = notaEnd + padding notaEnd

  body = mconcat [
    strings, align stringEnd, variables, nameTable, foldMap word64 varPositions, foldMap word64 hypPositions,
    BB.byteString delims, align delimEnd, BB.byteString notations, align notaEnd,
    word64 5, entry "Name" namePos, entry "VarN" varPos, entry "HypN" hypPos,
    entry "Delm" delimPos, entry "Nota" notaPos]
  entry name pos = name <> BB.word32LE 0 <> word64 pos

-- | The notations of each term. Tokens that are too long are at the end.
notationTable :: Env -> Int -> [Atom] -> (B.ByteString, [T.Text])
notationTable env pos terms = (strict (word64 (pos + 8 + B.length table') <> BB.byteString table' <>
    foldMap (\s -> BB.byteString s <> BB.word8 0) long <> BB.word8 0), concat warnings) where
  pe = eParser env
  table' = strict (mconcat entries)
  long = concat longs
  (entries, longs, warnings) = unzip3 $ concat
    [[(coercion n, [], []) | coe] ++ map (notation n) fixes |
      (n, t) <- zip [0 ..] terms, Just (coe, fixes) <- [H.lookup t (peDeclNota pe)]]
  coercion n = word32 n <> BB.word16LE maxBound <> BB.word16LE 0

  notation n (tk, infx) = maybe (mempty, [], [omitted]) (\(e, l) -> (e, l, [])) $ do
    prec <- H.lookup tk (peConsts pe) >>= precedence . snd
    info <- H.lookup tk ((if infx then peInfixes else pePrefixes) pe)
    lits <- mapM literal ([ConstLit tk | not infx] ++ niLits info)
    guard (length lits < 0x100)
    return (word32 n <> BB.word16LE prec <> BB.word8 (fromIntegral (length lits)) <> BB.word8 0 <>
      foldMap fst lits, concatMap snd lits)
    where omitted = "notation for '" <> tk <> "' does not fit the mmb index and was omitted"

  literal = \case
    VarLit i p | i < 0x100 -> (\p' -> (BB.word8 0 <> BB.word8 (fromIntegral i) <> BB.word16LE p', [])) <$> precedence p
               | otherwise -> Nothing
    ConstLit s
      | B.length s' <= 4 -> Just (BB.byteString (s' <> B.replicate (4 - B.length s') 0), [])
      | otherwise -> Just (BB.word32LE 0xFF, [s'])
      where s' = encode s

  precedence = \case
    PrecMax -> Just maxBound
    Prec p | p < 0xFFFF -> Just (fromIntegral p :: Word16)
           | otherwise -> Nothing
