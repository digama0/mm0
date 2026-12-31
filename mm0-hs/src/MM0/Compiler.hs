-- | The @compile@ command, which has the same options and output as @mm0-rs compile@.
module MM0.Compiler (compile) where

import Control.Monad
import qualified Data.ByteString as B
import qualified Data.ByteString.Lazy as BL
import Data.Char (toLower)
import qualified Data.HashMap.Strict as H
import Data.Maybe
import qualified Data.Text as T
import System.Console.GetOpt
import System.Directory (canonicalizePath, doesPathExist)
import System.Exit
import System.FilePath
import MM0.Compiler.Env
import MM0.Compiler.ExportMMB
import MM0.Compiler.ExportMMU
import MM0.Compiler.Files
import MM0.Compiler.InOut
import MM0.Compiler.Monad
import MM0.Compiler.Source

data Flag = NoProofs | CheckParens | Quiet | Strip | WarnAsError | Output FilePath deriving (Eq)

flags :: [OptDescr Flag]
flags = [
  Option "n" ["no-proofs"] (NoArg NoProofs) "Disable proof checking until (check-proofs #t)",
  Option "" ["warn-unnecessary-parens"] (NoArg CheckParens) "Warn on unnecessary parentheses",
  Option "q" ["quiet"] (NoArg Quiet) "Hide diagnostic messages",
  Option "s" ["strip"] (NoArg Strip) "Don't add debugging data to .mmb files",
  Option "W" ["warn-as-error"] (NoArg WarnAsError) "Report error code 1 for warnings",
  Option "o" ["output"] (ReqArg Output "FILE") "Print 'output' commands to a file ('-' for stdout)"]

compile :: [String] -> IO ()
compile args = case getOpt Permute flags args of
  (opts, [input], []) -> compileFile opts input Nothing
  (opts, [input, output], []) -> compileFile opts input (Just output)
  (_, _, errs) -> die $ concat errs ++
    usageInfo "Usage: mm0-hs compile [OPTIONS] INPUT.{mm0,mm1,mmu} [OUTPUT.{mmb,mmu}]" flags

compileFile :: [Flag] -> FilePath -> Maybe FilePath -> IO ()
compileFile opts input output = do
  exists <- doesPathExist input
  unless exists $ die $ input ++ ": No such file or directory (os error 2)"
  file <- canonicalizePath input >>= mkFileRef
  files <- newFiles (Quiet `elem` opts) defaultOptions {
    oCheckProofs = NoProofs `notElem` opts,
    oCheckParens = CheckParens `elem` opts }
  env <- elabFile files file >>= maybe exitFailure return
  checkErrors files ELError
  forM_ (listToMaybe [f | Output f <- opts]) $ \out -> do
    let (str, err) = runOutput env
    if out == "-" then B.putStr str else B.writeFile out str
    forM_ err $ \(FileSpan f sp, msg) -> do
      printError files f (errorAt sp msg)
      exitFailure
  printMessage files $ T.pack $ show (H.size (eSorts env)) ++ " sorts, " ++
    show (eTerms env) ++ " term/def, " ++ show (H.size (eDecls env) - eTerms env) ++ " ax/thm"
  forM_ output $ \out ->
    if map toLower (takeExtension out) == ".mmu" then BL.writeFile out (exportMMU env) else do
      let (mmb, warnings) = exportMMB (Strip `elem` opts) env
      BL.writeFile out mmb
      mapM_ (printWarning files) warnings
  checkErrors files (if WarnAsError `elem` opts then ELWarning else ELError)
