-- | Loading files, elaborating them in parallel, and displaying their errors.
module MM0.Compiler.Files (
  Files, newFiles, elabFile, printError, printWarning, printMessage, checkErrors) where

import Control.Concurrent
import Control.Concurrent.Async
import Control.Monad
import qualified Data.ByteString as B
import qualified Data.ByteString.Char8 as BC
import Data.Either (isLeft)
import Data.Foldable (toList)
import Data.IORef
import qualified Data.Map.Strict as M
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import Foreign.C.Error (Errno, eISDIR, eNOENT, errnoToIOError)
import System.Directory (canonicalizePath, doesDirectoryExist, doesPathExist)
import System.Exit
import System.FilePath
import MM0.Compiler.AST
import MM0.Compiler.Elaborator
import MM0.Compiler.Env (Env)
import MM0.Compiler.ImportMMU
import MM0.Compiler.Monad (ElabOptions)
import MM0.Compiler.Parser (parseAST)
import MM0.Compiler.Snippet
import MM0.Compiler.Source

-- | A file that has been loaded. The variables are whether the file is already being elaborated,
-- and the result.
data File = File {
  fiSource :: Source,
  fiStarted :: MVar Bool,
  fiResult :: MVar ImportResult }

data Files = Files {
  fsQuiet :: Bool,
  fsOptions :: ElabOptions,
  fsTable :: MVar (M.Map FileRef File),
  fsUnique :: IORef Int,
  -- | The most severe error that was displayed.
  fsLevel :: IORef (Maybe ErrorLevel),
  -- | Taken while writing to standard output.
  fsOutput :: MVar () }

newFiles :: Bool -> ElabOptions -> IO Files
newFiles quiet opts =
  Files quiet opts <$> newMVar M.empty <*> newIORef 0 <*> newIORef Nothing <*> newMVar ()

putLine :: Files -> T.Text -> IO ()
putLine fs s = withMVar (fsOutput fs) $ \_ -> BC.putStrLn (encode s)

-- | Display a message about the progress.
printMessage :: Files -> T.Text -> IO ()
printMessage fs = unless (fsQuiet fs) . putLine fs

-- | Display an error in a file.
printError :: Files -> FileRef -> Diagnostic -> IO ()
printError fs file e = do
  modifyIORef' (fsLevel fs) (max (Just (dLevel e)))
  table <- readMVar (fsTable fs)
  let source f = maybe emptySource fiSource (M.lookup f table)
      position (FileSpan f sp) = let (line, col) = toPosUtf16 (source f) (spStart sp) in
        T.concat [fileName f, ":", showT (line + 1), ":", showT (col + 1)]
  putLine fs $ renderDiagnostic position file (source file) e
  where showT = T.pack . show

-- | Display a warning that has no position.
printWarning :: Files -> T.Text -> IO ()
printWarning fs msg = do
  modifyIORef' (fsLevel fs) (max (Just ELWarning))
  putLine fs (renderTitle ELWarning msg <> "\n")

-- | Exit if there was an error of at least the given level.
checkErrors :: Files -> ErrorLevel -> IO ()
checkErrors fs level = do
  worst <- readIORef (fsLevel fs)
  when (worst >= Just level) exitFailure

-- | Read a file, unless it has already been read.
loadFile :: Files -> FileRef -> IO File
loadFile fs file = modifyMVar (fsTable fs) $ \table -> case M.lookup file table of
  Just f -> return (table, f)
  Nothing -> do
    isDir <- doesDirectoryExist (frPath file)
    when isDir $ failWith eISDIR (frPath file)
    str <- B.readFile (frPath file)
    when (isLeft (T.decodeUtf8' str)) $ ioError (userError "stream did not contain valid UTF-8")
    f <- File (mkSource str) <$> newMVar False <*> newEmptyMVar
    return (M.insert file f table, f)

failWith :: Errno -> FilePath -> IO a
failWith e path = ioError (errnoToIOError "loadFile" e Nothing (Just path))

-- | Elaborate a file. Files are only elaborated once.
elabFile :: Files -> FileRef -> IO (Maybe Env)
elabFile fs file = elabWith fs [] file >>= \case
  Imported env -> return (Just env)
  ImportCycle _ -> return Nothing

-- | Elaborate a file, given the files that are waiting for it.
elabWith :: Files -> [FileRef] -> FileRef -> IO ImportResult
elabWith fs parents file = do
  f <- loadFile fs file
  started <- swapMVar (fiStarted f) True
  if started then readMVar (fiResult f) else do
    r <- elabSource fs (file : parents) file (fiSource f)
    r <$ putMVar (fiResult f) r

elabSource :: Files -> [FileRef] -> FileRef -> Source -> IO ImportResult
elabSource fs stack file src = case takeExtension (frPath file) of
  ".mmb" -> ioError (userError "MMB files cannot be used as input")
  ".mmu" -> do
    (env, err) <- importMMU file src (fsOptions fs) (fsUnique fs)
    finish (toList err) (Imported env)
  _ -> do
    let ast = parseAST src
    mapM_ (printError fs file) (astErrors ast)
    printMessage fs ("elab " <> fileName file)
    (errs, env, cyc) <- elaborate Config {
      cfgFile = file,
      cfgMM0Mode = takeExtension (frPath file) == ".mm0",
      cfgOptions = fsOptions fs,
      cfgUnique = fsUnique fs,
      cfgImport = importFile } ast
    finish errs (maybe (Imported env) ImportCycle cyc)
  where
  finish errs result = do
    printMessage fs ("elabbed " <> fileName file)
    forM_ errs $ \e -> printError fs file e >> putLine fs ""
    return result

  importFile path = do
    let path' = takeDirectory (frPath file) </> T.unpack (decode path)
    exists <- doesPathExist path'
    unless exists $ failWith eNOENT path'
    file' <- canonicalizePath path' >>= mkFileRef
    _ <- loadFile fs file'
    if file' `elem` stack then return (file', return (Just (ImportCycle stack))) else do
      task <- async (elabWith fs stack file')
      return (file', Just <$> wait task)
