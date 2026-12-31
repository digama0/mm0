-- | Source files, positions inside of them, and diagnostics attached to positions.
module MM0.Compiler.Source (
  Offset, Span(..), spanLen, FileRef(..), FileSpan(..), fileName, mkFileRef,
  Source(..), mkSource, emptySource, slice, sliceText, decode, encode,
  lineStart, lineCount, toPos, toPosUtf16, toOffset, lineOffset,
  ErrorLevel(..), Diagnostic(..), errorAt, warnAt, infoAt, errorWith) where

import Control.Exception (Exception)
import qualified Data.ByteString.Char8 as B
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import qualified Data.Text.Encoding.Error as T
import qualified Data.Vector.Unboxed as U
import System.Directory (getCurrentDirectory)
import System.FilePath

-- | A byte offset in a source file.
type Offset = Int

-- | A half-open range of byte offsets.
data Span = Span { spStart :: !Offset, spEnd :: !Offset } deriving (Eq, Ord, Show)

spanLen :: Span -> Int
spanLen (Span a b) = b - a

-- | A source file, identified by the path that is displayed to the user.
data FileRef = FileRef { frPath :: !FilePath, frRel :: !FilePath }

instance Eq FileRef where a == b = frPath a == frPath b
instance Ord FileRef where compare a b = compare (frPath a) (frPath b)
instance Show FileRef where show = frRel

-- | The last component of the path.
fileName :: FileRef -> T.Text
fileName = T.pack . takeFileName . frPath

-- | Refer to a file by its canonical path, displaying it relative to the working directory.
mkFileRef :: FilePath -> IO FileRef
mkFileRef path = FileRef path . (`relativeTo` path) <$> getCurrentDirectory
  where
    relativeTo dir p = go (splitDirectories dir) (splitDirectories p)
    go (a : as) (b : bs) | a == b = go as bs
    go as bs = joinPath ((".." <$ as) ++ bs)

data FileSpan = FileSpan { fsFile :: !FileRef, fsSpan :: !Span } deriving (Eq, Ord, Show)

-- | The contents of a file, with an index of the offsets that begin a line (except the first).
data Source = Source { srcText :: !B.ByteString, srcLines :: !(U.Vector Offset) }

mkSource :: B.ByteString -> Source
mkSource s = Source s (U.fromList (map (+ 1) (B.elemIndices '\n' s)))

emptySource :: Source
emptySource = mkSource B.empty

slice :: Source -> Span -> B.ByteString
slice (Source s _) (Span a b) = B.take (b - a) (B.drop a s)

sliceText :: Source -> Span -> T.Text
sliceText s = decode . slice s

decode :: B.ByteString -> T.Text
decode = T.decodeUtf8With T.lenientDecode

encode :: T.Text -> B.ByteString
encode = T.encodeUtf8

-- | The offset of the start of the line containing an offset, and the (0-based) line number.
lineStart :: Source -> Offset -> (Offset, Int)
lineStart (Source _ ls) o = go 0 (U.length ls) where
  go lo hi
    | lo >= hi = (if lo == 0 then 0 else ls U.! (lo - 1), lo)
    | ls U.! mid <= o = go (mid + 1) hi
    | otherwise = go lo mid
    where mid = (lo + hi) `div` 2

lineCount :: Source -> Int
lineCount = (+ 1) . U.length . srcLines

-- | The offset at which a (0-based) line starts.
lineOffset :: Source -> Int -> Maybe Offset
lineOffset _ 0 = Just 0
lineOffset (Source _ ls) n = ls U.!? (n - 1)

-- | Convert an offset to a 0-based line and column, counting columns with the given function.
toPosWith :: (T.Text -> Int) -> Source -> Offset -> (Int, Int)
toPosWith width s o = (line, width (sliceText s (Span start o)))
  where (start, line) = lineStart s o

toPos :: Source -> Offset -> (Int, Int)
toPos s o = let (start, line) = lineStart s o in (line, o - start)

-- | Like 'toPos', but columns are UTF-16 code units, as expected by LSP clients.
toPosUtf16 :: Source -> Offset -> (Int, Int)
toPosUtf16 = toPosWith utf16Length

utf16Length :: T.Text -> Int
utf16Length = T.foldl' (\n c -> n + utf16Units c) 0

utf16Units :: Char -> Int
utf16Units c = if c > '\xFFFF' then 2 else 1

-- | Convert a 0-based line and UTF-16 column to an offset.
toOffset :: Source -> Int -> Int -> Offset
toOffset s@(Source text _) line col = case lineOffset s line of
  Nothing -> B.length text
  Just start -> start + B.length (encode (T.pack (go col rest))) where
    rest = T.unpack (decode (B.takeWhile (/= '\n') (B.drop start text)))
  where
    go n (c : cs) | n > 0 = c : go (n - utf16Units c) cs
    go _ _ = []

data ErrorLevel = ELInfo | ELWarning | ELError deriving (Eq, Ord)

instance Show ErrorLevel where
  show ELInfo = "info"
  show ELWarning = "warning"
  show ELError = "error"

-- | A message about a position in the current file, with notes about related positions.
data Diagnostic = Diagnostic {
  dLevel :: !ErrorLevel,
  dSpan :: !Span,
  dMessage :: T.Text,
  dRelated :: [(FileSpan, T.Text)] } deriving (Show)

instance Exception Diagnostic

errorAt, warnAt, infoAt :: Span -> T.Text -> Diagnostic
errorAt sp msg = Diagnostic ELError sp msg []
warnAt sp msg = Diagnostic ELWarning sp msg []
infoAt sp msg = Diagnostic ELInfo sp msg []

errorWith :: Span -> T.Text -> [(FileSpan, T.Text)] -> Diagnostic
errorWith = Diagnostic ELError
