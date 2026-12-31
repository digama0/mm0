-- | Converting lisp values to text.
module MM0.Compiler.Print (printLisp, showString', alphanumber) where

import Data.IORef
import Data.Char (chr, ord)
import qualified Data.ByteString.Char8 as B
import qualified Data.HashMap.Strict as H
import qualified Data.IntMap.Strict as I
import qualified Data.Text as T
import Numeric (showHex)
import MM0.Compiler.Lisp
import MM0.Compiler.Source

-- | Convert a value to text. The source file is used to display the positions of functions.
printLisp :: Source -> LispVal -> IO T.Text
printLisp src = fmap T.concat . go I.empty where
  go refs = \case
    Atom a -> return [a]
    List [] -> return ["()"]
    List es -> list refs True es Nothing
    DottedList [] r -> go refs r
    DottedList es r -> list refs True es (Just r)
    Annot _ e -> go refs e
    Number i -> return [showT i]
    String s -> return [showString' s]
    Bool b -> return [if b then "#t" else "#f"]
    Syntax s -> return [syntaxName s]
    Undef -> return ["#undef"]
    Proc p -> return [proc p]
    AtomMap m -> do
      es <- mapM (\(a, v) -> (\s -> " [" : a : " " : s ++ ["]"]) <$> go refs v) (H.toList m)
      return $ "(atom-map!" : concat es ++ [")"]
    -- A reference that is inside itself is displayed until it is too deeply nested
    Ref r | I.findWithDefault 0 (refId r) refs > (30 :: Int) -> return ["#<ref>"]
          | otherwise -> readIORef (refCell r) >>= go (I.insertWith (+) (refId r) 1 refs)
    MVar i _ -> return ["?", alphanumber i]
    Goal e -> (\s -> "(goal " : s ++ [")"]) <$> go refs e

  list refs start (e : es) r = do
    s <- go refs e
    s' <- list refs False es r
    return $ (if start then "(" else " ") : s ++ s'
  list refs start [] r = case r of
    Nothing -> return [nil]
    Just (List es) -> list refs start es Nothing
    Just (DottedList es r') -> list refs start es (Just r')
    Just e -> isNil e >>= \case
      True -> return [nil]
      False | start -> go refs e
            | otherwise -> (\s -> " . " : s ++ [")"]) <$> go refs e
    where nil = if start then "()" else ")"

  proc = \case
    Builtin b -> builtinName b
    Closure c -> "#<fn " <> maybe "" (<> " ") (codeName code) <> "at " <> fileName (fsFile pos) <>
        " " <> showT (line + 1) <> ":" <> showT (col + 1) <> ">"
      where
      code = clCode c
      pos = codePos code
      (line, col) = toPos src (spStart (fsSpan pos))
    MatchCont _ -> "#<match cont>"
    RefineCallback -> "#<refine>"
    MmcCompiler -> "#<mmc-compiler>"
    ProofThunk x -> "#<proof of " <> x <> ">"
    MergeMapProc _ -> "#<merge-map>"

showString' :: B.ByteString -> T.Text
showString' s = "\"" <> T.concat (map esc (B.unpack s)) <> "\"" where
  esc = \case
    '\\' -> "\\\\"
    '\n' -> "\\n"
    '\r' -> "\\r"
    '"' -> "\\\""
    c | c >= ' ' && c <= '~' -> T.singleton c
      | otherwise -> "\\x" <> T.justifyRight 2 '0' (T.pack (showHex (ord c) ""))

-- | Name things a, b, ..., z, aa, ab, ...
alphanumber :: Int -> T.Text
alphanumber n0 = T.reverse (T.pack (go (n0 + 1))) where
  go 0 = []
  go n = let (q, r) = (n - 1) `divMod` 26 in chr (ord 'a' + r) : go q

