-- | Rendering of diagnostics as annotated source snippets.
--
-- The output is the same as that of the @annotate-snippets@ library used by mm0-rs,
-- specialized to messages with exactly one unlabelled annotation:
--
-- > error: message
-- >   --> file.mm1:12:3
-- >    |
-- > 12 |   some code
-- >    |   ^^^^
-- >    |
-- >    = note: file.mm1:10:1: related message
module MM0.Compiler.Snippet (renderDiagnostic, renderTitle) where

import Data.Maybe (listToMaybe)
import qualified Data.ByteString.Char8 as B
import qualified Data.IntMap.Strict as I
import qualified Data.Text as T
import MM0.Compiler.Source

data Style = Plain | Emphasis | Red | Yellow | Blue | Green deriving (Eq)

ansi :: Style -> T.Text
ansi = \case
  Plain -> ""
  Emphasis -> "\ESC[1m"
  Red -> "\ESC[1m\ESC[91m"
  Yellow -> "\ESC[1m\ESC[33m"
  Blue -> "\ESC[1m\ESC[94m"
  Green -> "\ESC[1m\ESC[92m"

-- | A line of the output, as a sparse map from columns to styled characters.
type Row = I.IntMap (Char, Style)

puts :: Int -> Style -> T.Text -> Row -> Row
puts col st s row = foldl' (\r (i, c) -> I.insert i (c, st) r) row (zip [col ..] (T.unpack s))

fill :: Int -> Int -> Style -> Char -> Row -> Row
fill from to st c = puts from st (T.replicate (to - from) (T.singleton c))

-- | Build a row from left to right.
segments :: [(Style, T.Text)] -> Row
segments = snd . foldl' (\(n, r) (st, s) -> (n + T.length s, puts n st s r)) (0, I.empty)

renderRow :: Row -> T.Text
renderRow row = T.concat (go Plain cells) where
  cells = [I.findWithDefault (' ', Plain) i row | i <- [0 .. maybe (-1) fst (I.lookupMax row)]]
  go st [] = [reset st]
  go st cs@((_, st') : _)
    | st /= st' = reset st : ansi st' : go st' cs
    | (same, rest) <- span ((== st) . snd) cs = T.pack (map fst same) : go st rest
  reset st = if st == Plain then "" else "\ESC[0m"

-- | How much of each line should be displayed.
data Margin = Margin { mLeft :: Int, mRight :: Int, mSpanRight :: Int, mWidth :: Int }

mkMargin :: Int -> Int -> Int -> Int -> Int -> Margin
mkMargin whitespace spanLeft spanRight width maxLen = Margin l r right width where
  passing = 6
  ws = max 0 (whitespace - passing)
  left = max 0 (spanLeft - passing)
  right = spanRight + passing
  l0 = if ws > 20 then ws - 16 else 0
  r0 = max maxLen l0
  (l, r)
    | r0 - l0 <= width = (l0, r0)
    | right - ws <= width = (ws, ws + width)
    | right - left <= width =
      let l' = max 0 (left - (width - (right - left)) `div` 2) in (l', l' + width)
    | otherwise = (left, right)

marginRight :: Margin -> Int -> Int
marginRight m len
  | max 0 (len - mLeft m) <= mWidth m = len
  | otherwise = min len (mRight m)

cutRight :: Margin -> Int -> Bool
cutRight m len = right < len && mLeft m + mWidth m < len
  where right = if mRight m == mSpanRight m then mRight m - 6 else mRight m

-- | The part of an annotation that is on a given line.
data Mark = None | Through | Single Int Int | Start Int Int | End Int Int

markSpan :: Mark -> Maybe (Int, Int)
markSpan = \case
  Single a b -> Just (a, b)
  Start a b -> Just (a, b)
  End a b -> Just (a, b)
  _ -> Nothing

data Line = Line { lNum :: Int, lText :: T.Text, lStart :: Int, lEnd :: Int, lMark :: Mark }

-- | Split the source into lines, and find the part of the annotation on each line.
annotate :: B.ByteString -> Int -> Int -> Int -> [Line]
annotate src0 num0 start end = go src0 num0 0 where
  go src num o | B.null src = []
               | otherwise = Line num (decode line) o stop mark : go (B.drop 1 rest) (num + 1) (stop + eol)
    where
    (line, rest) = B.break (== '\n') src
    stop = o + B.length line
    eol = if B.null rest then 0 else 1
    col p = T.length (decode (B.take (p - o) line))
    mark
      | start > stop + eol = None
      | start >= o && end <= stop + 1 = let (a, b) = (col start, col end) in Single a (max b (a + 1))
      | start >= o && start <= stop && end > stop = let a = col start in Start a (a + 1)
      | start < o && end > stop + 1 = Through
      | start < o && end >= o =
        let a = max 0 (col end - 1)
            a' = if end > stop then a + 1 else a
        in End a' (a' + 1)
      | otherwise = None

-- | Elide the middle of long annotations.
foldLines :: [Line] -> [Maybe Line]
foldLines ls = case break (hasMark . lMark) ls of
  (_, a : rest) | (mid, b : _) <- break (hasMark . lMark) rest ->
    if length mid <= 3 then Just <$> (a : mid ++ [b])
    else [Just a, listToMaybe mid, Nothing, Just (last mid), Just b]
  (_, a : _) -> [Just a]
  _ -> []
  where hasMark = maybe False (const True) . markSpan

levelStyle :: ErrorLevel -> (Style, Char)
levelStyle = \case
  ELError -> (Red, '^')
  ELWarning -> (Yellow, '-')
  ELInfo -> (Blue, '-')

titleRow :: ErrorLevel -> T.Text -> Row
titleRow level msg = segments ((fst (levelStyle level), T.pack (show level)) :
  if T.null msg then [] else [(Plain, ": "), (Emphasis, msg)])

-- | Render a message that is not about a source file.
renderTitle :: ErrorLevel -> T.Text -> T.Text
renderTitle level = renderRow . titleRow level

renderDiagnostic :: (FileSpan -> T.Text) -> FileRef -> Source -> Diagnostic -> T.Text
renderDiagnostic showPos file source (Diagnostic level (Span pStart pEnd) msg related) =
  T.intercalate "\n" (renderRow <$> title : origin : bar : body ++ [bar] ++ (related >>= note))
  where
  (start, startLine) = lineStart source pStart
  (_, endLine) = lineStart source pEnd
  end = maybe (B.length (srcText source)) id (lineOffset source (endLine + 1))
  folded = endLine - startLine >= 5
  code = slice source (Span start end)
  -- when folding, the last line loses its line terminator
  code' | folded, (a, b) <- B.splitAt (pEnd - start) code = a <> B.takeWhile (/= '\n') b
        | otherwise = code
  allLines = annotate code' (startLine + 1) (pStart - start) (pEnd - start)
  shown = if folded then foldLines allLines else Just <$> allLines
  numWidth = case [lNum l | Just l <- shown] of
    [] -> 0
    ns -> length (show (maximum ns))
  multiline = or [True | Just Line {lMark = Start _ _} <- shown]
  gutter = numWidth + 3
  codeCol = if multiline then gutter + 2 else gutter

  (color, mark) = levelStyle level
  title = titleRow level msg

  origin = puts numWidth Blue "-->" (puts (numWidth + 4) Plain pos I.empty) where
    pos = T.pack (frRel file ++ ":" ++ show line ++ ":" ++ show col)
    (line, col) = case [l | Just l <- shown, pStart - start >= lStart l, pStart - start <= lEnd l] of
      l : _ -> (lNum l, T.length (sliceText source (Span (start + lStart l) pStart)) + 1)
      [] -> (1, 1)

  bar = puts (numWidth + 1) Blue "|" I.empty

  body = shown >>= \case
    Nothing -> [puts gutter color "|" (segments [(Blue, "...")])]
    Just l -> renderLine l

  margin = mkMargin (minimum (maxBound : [T.length (T.takeWhile (== ' ') t) | Line {lText = t} <- allLines, T.any (/= ' ') t]))
    (minimum (maxBound : map fst spans)) (maximum (0 : map snd spans))
    (140 - (3 + length (show (startLine + 1 + length allLines))))
    (maximum (0 : [lEnd l - lStart l | l <- allLines]))
    where spans = [s | l <- allLines, Just s <- [markSpan (lMark l)]]

  renderLine (Line n text0 _ _ m) = case m of
    None -> [row]
    Through -> [puts gutter color "|" row]
    Single a b -> [row, underline a b bar]
    Start a b
      | T.all (== ' ') (T.take a text) -> [puts gutter color "/" row]
      | otherwise -> [row, underline a b (rule a bar)]
    End a b -> [puts gutter color "|" row, underline a b (puts gutter color "|" (rule a bar))]
    where
    text = T.replace "\t" "    " text0
    len = B.length (encode text)
    left = min (mLeft margin) len
    visible = T.take (marginRight margin len - left) (T.drop left text)
    num = T.pack (show n)
    row = (if cutRight margin len then puts (codeCol + T.length visible - 3) Blue "..." else id)
      $ (if mLeft margin > 0 then puts codeCol Blue "..." else id)
      $ puts codeCol Plain visible
      $ puts 0 Blue (T.replicate (numWidth - T.length num) " " <> num <> " |") I.empty
    rule a = fill (gutter + 1) (max 0 (codeCol + a - left) + 1) color '_'
    underline a b r = foldl' (\r' p -> puts (max 0 (codeCol + p - left)) color (T.singleton mark) r') r [a .. b - 1]

  note (fsp, s) = case T.lines (showPos fsp <> ": " <> s) of
    [] -> []
    l : ls -> segments [(Plain, pad 1), (Blue, "= "), (Green, "note"), (Plain, ": " <> l)] :
      [segments [(Plain, pad 9 <> l')] | l' <- ls]
    where pad n = T.replicate (numWidth + n) " "
