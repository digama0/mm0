-- | A small pretty printing library, which makes the same layout choices as mm0-rs.
module MM0.Compiler.Doc (Doc, text, line, softline, softline_, hardline, group, ungroup, nest, render) where

import qualified Data.Text as T

data Doc =
    Nil
  | Text T.Text
  | Append Doc Doc
  | Hardline
  -- | A line break that is replaced by the given text when the group fits on one line.
  | Line T.Text
  | Group Doc
  | Nest Int Doc

instance Semigroup Doc where (<>) = Append
instance Monoid Doc where mempty = Nil

text :: T.Text -> Doc
text = Text

-- | 'line' is a newline or a space. 'softline' decides independently of its context, and
-- 'softline_' does not have a space.
line, softline, softline_, hardline :: Doc
line = Line " "
softline = Group line
softline_ = Group (Line "")
hardline = Hardline

group :: Doc -> Doc
group = Group

-- | Remove an outer group, so that its contents can be put in a larger group.
ungroup :: Doc -> Doc
ungroup (Group d) = d
ungroup d = d

nest :: Int -> Doc -> Doc
nest = Nest

data Mode = Break | Flat deriving (Eq)

render :: Int -> Doc -> T.Text
render width doc0 = T.concat (best 0 [(0, Break, doc0)]) where
  best _ [] = []
  best pos ((i, mode, doc) : rest) = case doc of
    Nil -> best pos rest
    Text s -> s : best (pos + T.length s) rest
    Append a b -> best pos ((i, mode, a) : (i, mode, b) : rest)
    Line s | mode == Flat -> best pos ((i, mode, Text s) : rest)
           | otherwise -> newline i rest
    Hardline -> newline i rest
    Group d | mode == Break && fits pos [d] rest -> best pos ((i, Flat, d) : rest)
            | otherwise -> best pos ((i, mode, d) : rest)
    Nest n d -> best pos ((i + n, mode, d) : rest)
  -- The indentation of a line is that of the first thing on it.
  newline i rest = let j = case rest of (j', _, _) : _ -> j'; [] -> i in
    "\n" : T.replicate j " " : best j rest

  -- Does the first line fit, if the first list of documents is displayed in flat mode?
  fits pos [] rest = fitsRest pos [d | (_, _, d) <- rest]
  fits pos (doc : ds) rest = case doc of
    Nil -> fits pos ds rest
    Text s -> text' pos s (\p -> fits p ds rest)
    Append a b -> fits pos (a : b : ds) rest
    Line s -> text' pos s (\p -> fits p ds rest)
    Hardline -> False
    Group d -> fits pos (d : ds) rest
    Nest _ d -> fits pos (d : ds) rest
  fitsRest _ [] = True
  fitsRest pos (doc : ds) = case doc of
    Nil -> fitsRest pos ds
    Text s -> text' pos s (`fitsRest` ds)
    Append a b -> fitsRest pos (a : b : ds)
    Line _ -> True
    Hardline -> True
    Group d -> fitsRest pos (d : ds)
    Nest _ d -> fitsRest pos (d : ds)
  text' pos s k = let pos' = pos + T.length s in pos' <= width && k pos'
