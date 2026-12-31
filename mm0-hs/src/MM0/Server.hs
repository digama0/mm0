{-# LANGUAGE CPP #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Redundant <$>" #-}
module MM0.Server (server) where

import qualified Control.Exception as E
import Control.Lens ((^.))
import Control.Monad
import Control.Monad.Reader
import Data.Default
import Data.Functor ((<&>))
import Data.IORef
import Data.List
import Data.Maybe
import qualified Data.HashMap.Strict as H
import qualified Data.Map as Map
import qualified Data.Text as T
import qualified Data.Text.IO as T
import qualified Language.LSP.Server as LSP
import Language.LSP.Protocol.Types
import Language.LSP.Protocol.Message
import qualified Language.LSP.Protocol.Lens as L
import Language.LSP.Diagnostics (partitionBySource)
import Language.LSP.VFS
import Network.URI
import System.Exit
import qualified Data.Text.Mixed.Rope as Rope
import MM0.Compiler.AST (AST, Stmt(..), astErrors, binderSpan)
import qualified MM0.Compiler.AST as CA
import MM0.Compiler.Elaborator
import MM0.Compiler.Env (Env(..), LispData(..))
import qualified MM0.Compiler.Env as CE
import qualified MM0.Compiler.Lisp as CL
import MM0.Compiler.Monad (defaultOptions)
import MM0.Compiler.Parser (parseAST)
import MM0.Compiler.PositionInfo
import MM0.Compiler.Pretty (newPretty)
import MM0.Compiler.Signature
import MM0.Compiler.Source (ErrorLevel(..), FileRef(..), FileSpan(..), Source, Span(..), encode, mkFileRef, mkSource)
import qualified MM0.Compiler.Source as CS

server :: [String] -> IO ()
server ("--debug" : _) = runServer True
server _ = runServer False

-- State management
data FileCache = FC {
  fcAST :: AST,
  fcErrors :: [CS.Diagnostic],
  fcEnv :: Env }

fcSource :: FileCache -> Source
fcSource = CA.astSource . fcAST

-- | Elaborate the contents of a file. Imports are not supported.
elaborateText :: NormalizedUri -> T.Text -> IO FileCache
elaborateText nuri str = do
  let uri' = fromNormalizedUri nuri
      ast = parseAST (mkSource (encode str))
  file <- mkFileRef (fromMaybe "" (uriToFilePath uri'))
  unique <- newIORef 0
  (errs, env, _) <- elaborate Config {
    cfgFile = file,
    cfgMM0Mode = "mm0" `T.isSuffixOf` getUri uri',
    cfgOptions = defaultOptions,
    cfgUnique = unique,
    cfgImport = \_ -> ioError (userError "imports not supported") } ast
  return $ FC ast (astErrors ast ++ errs) env

type HandlerM = LSP.LspM ()

liftLsp :: LSP.LspM () a -> HandlerM a
liftLsp = id

openVirtualFile :: VirtualFileEntry -> Maybe VirtualFile
openVirtualFile (Open vf) = Just vf
openVirtualFile (Closed _) = Nothing

runServer :: Bool -> IO ()
runServer _ = do
  let doInitialize :: LSP.LanguageContextEnv () -> TMessage Method_Initialize ->
        IO (Either (TResponseError Method_Initialize) (LSP.LanguageContextEnv ()))
      doInitialize env _ = return (Right env)

  let onConfigChange :: () -> HandlerM ()
      onConfigChange _ = return ()

  let staticHandlers :: ClientCapabilities -> LSP.Handlers HandlerM
      staticHandlers _ = mconcat
        [ LSP.notificationHandler SMethod_Initialized $ \_ ->
            registerCapabilities
        , LSP.notificationHandler SMethod_TextDocumentDidOpen handleDidOpen
        , LSP.notificationHandler SMethod_TextDocumentDidChange handleDidChange
        , LSP.notificationHandler SMethod_TextDocumentDidClose $ \_ -> return ()
        , LSP.notificationHandler SMethod_TextDocumentDidSave $ \_ -> return ()
        , LSP.requestHandler SMethod_TextDocumentCompletion handleCompletion
        , LSP.requestHandler SMethod_TextDocumentHover handleHover
        , LSP.requestHandler SMethod_TextDocumentDefinition handleDefinition
        , LSP.requestHandler SMethod_TextDocumentDocumentSymbol handleDocumentSymbols
        ]

  let interpretHandler env = LSP.Iso
        { forward = LSP.runLspT env
        , backward = liftIO
        }

  let options = def
        { LSP.optTextDocumentSync = Just syncOptions
        , LSP.optExecuteCommandCommands = Just []
        }

  exitCode <- LSP.runServer LSP.ServerDefinition
    { defaultConfig = ()
    , configSection = "mm0"
    , parseConfig = \_ _ -> Right ()
    , onConfigChange = onConfigChange
    , doInitialize = doInitialize
    , staticHandlers = staticHandlers
    , interpretHandler = interpretHandler
    , options = options
    }

  exitWith (if exitCode == 0 then ExitSuccess else ExitFailure exitCode)

syncOptions :: TextDocumentSyncOptions
syncOptions = TextDocumentSyncOptions
  { _openClose         = Just True
  , _change            = Just TextDocumentSyncKind_Incremental
  , _willSave          = Just False
  , _willSaveWaitUntil = Just False
  , _save              = Just (InR (SaveOptions (Just False)))
  }

registerCapabilities :: HandlerM ()
registerCapabilities = do
  let registrations = [Registration "mm0-hs-completion" "textDocument/completion" Nothing]
  _ <- liftLsp $ LSP.sendRequest SMethod_ClientRegisterCapability
    (RegistrationParams registrations) $ \case
      Left err -> logError $ "Failed to register capabilities: " <> T.pack (show err)
      Right _ -> return ()
  return ()

handleDidOpen :: TNotificationMessage 'Method_TextDocumentDidOpen -> HandlerM ()
handleDidOpen msg = do
  let params = msg ^. L.params
      doc = params ^. L.textDocument
      uri = doc ^. L.uri
      version = doc ^. L.version
      text = doc ^. L.text
  sendDiagnostics (toNormalizedUri uri) (Just version) text

handleDidChange :: TNotificationMessage 'Method_TextDocumentDidChange -> HandlerM ()
handleDidChange msg = do
  let params = msg ^. L.params
      doc = params ^. L.textDocument
      uri = doc ^. L.uri
      version = doc ^. L.version
      nuri = toNormalizedUri uri

  vfs <- liftLsp LSP.getVirtualFiles
  case Map.lookup nuri (_vfsMap vfs) >>= openVirtualFile of
    Nothing -> liftLsp $ logError "Virtual File not found when processing DidChangeTextDocument"
    Just vf ->
      sendDiagnostics nuri (Just version) (Rope.toText $ _file_text vf)

handleCompletion :: TRequestMessage 'Method_TextDocumentCompletion -> (Either (TResponseError 'Method_TextDocumentCompletion) ([CompletionItem] |? (CompletionList |? Null)) -> HandlerM ()) -> HandlerM ()
handleCompletion req responder = do
  let params = req ^. L.params
      doc = params ^. L.textDocument
      uri = doc ^. L.uri

  result <- getCompletions (toNormalizedUri uri)
  case result of
    Left err -> responder $ Left $ toTError err
    Right items -> responder $ Right $ InL items

handleHover :: TRequestMessage 'Method_TextDocumentHover -> (Either (TResponseError 'Method_TextDocumentHover) (Hover |? Null) -> HandlerM ()) -> HandlerM ()
handleHover req responder = do
  let params = req ^. L.params
      doc = params ^. L.textDocument
      pos = params ^. L.position
      uri = doc ^. L.uri
      nuri = toNormalizedUri uri

  getFileCache nuri >>= \case
    Left err -> responder $ Left $ toTError err
    Right fc -> do
      h <- liftIO $ join <$> traverse (uncurry (makeHover fc))
        (positionInfo (fcEnv fc) (fcAST fc) (toOffset (fcSource fc) pos))
      responder $ Right $ maybe (InR Null) InL h

handleDefinition :: TRequestMessage 'Method_TextDocumentDefinition -> (Either (TResponseError 'Method_TextDocumentDefinition) (Definition |? ([DefinitionLink] |? Null)) -> HandlerM ()) -> HandlerM ()
handleDefinition req responder = do
  let params = req ^. L.params
      doc = params ^. L.textDocument
      pos = params ^. L.position
      uri = doc ^. L.uri
      nuri = toNormalizedUri uri

  getFileCache nuri >>= \case
    Left err -> responder $ Left $ toTError err
    Right fc -> case positionInfo (fcEnv fc) (fcAST fc) (toOffset (fcSource fc) pos) of
      Just (_, info) | locs@(_ : _) <- goToDefinition fc uri info ->
        responder $ Right $ InL $ Definition $ InR locs
      _ -> responder $ Right $ InR $ InR Null

handleDocumentSymbols :: TRequestMessage 'Method_TextDocumentDocumentSymbol -> (Either (TResponseError 'Method_TextDocumentDocumentSymbol) ([SymbolInformation] |? ([DocumentSymbol] |? Null)) -> HandlerM ()) -> HandlerM ()
handleDocumentSymbols req responder = do
  let params = req ^. L.params
      doc = params ^. L.textDocument
      uri = doc ^. L.uri

  getFileCache (toNormalizedUri uri) >>= \case
    Left err -> responder $ Left $ toTError err
    Right fc -> do
      symbols <- liftIO $ getSymbols fc
      responder $ Right $ InR $ InL symbols

-- | Helper to convert generic ResponseError to the typed TResponseError required by handlers
toTError :: ResponseError -> TResponseError m
toTError (ResponseError c m _) = TResponseError c m Nothing

logError :: T.Text -> LSP.LspM () ()
logError msg = LSP.sendNotification SMethod_WindowLogMessage $
  LogMessageParams MessageType_Error msg

elSeverity :: ErrorLevel -> DiagnosticSeverity
elSeverity ELError = DiagnosticSeverity_Error
elSeverity ELWarning = DiagnosticSeverity_Warning
elSeverity ELInfo = DiagnosticSeverity_Information

toOffset :: Source -> Position -> Int
toOffset src (Position l c) = CS.toOffset src (fromIntegral l) (fromIntegral c)

toRange :: Source -> Span -> Range
toRange src (Span a b) = Range (pos a) (pos b) where
  pos o = let (l, c) = CS.toPosUtf16 src o in Position (fromIntegral l) (fromIntegral c)

toLocation :: Source -> FileSpan -> Location
toLocation src (FileSpan file sp) = Location (filePathToUri (frPath file)) (toRange src sp)

sendDiagnostics :: NormalizedUri -> Maybe Int32 -> T.Text -> HandlerM ()
sendDiagnostics uri version str = do
  fc <- liftIO $ elaborateText uri str
  let diags = toDiagnostic (fcSource fc) <$> fcErrors fc
  liftLsp $ LSP.publishDiagnostics 100 uri version (partitionBySource diags)

toDiagnostic :: Source -> CS.Diagnostic -> Diagnostic
toDiagnostic src (CS.Diagnostic level sp msg related) = Diagnostic
  { _range = toRange src sp
  , _severity = Just (elSeverity level)
  , _code = Nothing
  , _codeDescription = Nothing
  , _source = Just "MM0"
  , _message = msg
  , _tags = Nothing
  , _relatedInformation = Just [DiagnosticRelatedInformation (toLocation src o) m | (o, m) <- related]
  , _data_ = Nothing
  }

getFileCache :: NormalizedUri -> HandlerM (Either ResponseError FileCache)
getFileCache nuri = do
  vfs <- liftLsp LSP.getVirtualFiles
  text <- case Map.lookup nuri (_vfsMap vfs) >>= openVirtualFile of
    Just vf -> return $ Right $ Rope.toText $ _file_text vf
    Nothing -> liftIO $ E.try $ T.readFile $ fromMaybe "" $ uriToFilePath $ fromNormalizedUri nuri
  case text of
    Left err -> return $ Left $ ResponseError (InR ErrorCodes_InternalError)
      (T.pack ("IO error: " ++ show (err :: IOError))) Nothing
    Right str -> Right <$> liftIO (elaborateText nuri str)

getCompletions :: NormalizedUri -> HandlerM (Either ResponseError [CompletionItem])
getCompletions nuri = getFileCache nuri >>= traverse (fmap (map toCompletionItem) . liftIO . getSymbols)
  where
    toCompletionItem (DocumentSymbol x det sk _ _ _ _ _) =
      CompletionItem
        { _label = x
        , _labelDetails = Nothing
        , _kind = Just (toCIK sk)
        , _tags = Nothing
        , _detail = det
        , _documentation = Nothing
        , _deprecated = Nothing
        , _preselect = Nothing
        , _sortText = Nothing
        , _filterText = Nothing
        , _insertText = Nothing
        , _insertTextFormat = Nothing
        , _insertTextMode = Nothing
        , _textEdit = Nothing
        , _textEditText = Nothing
        , _additionalTextEdits = Nothing
        , _commitCharacters = Nothing
        , _command = Nothing
        , _data_ = Nothing
        }

    toCIK :: SymbolKind -> CompletionItemKind
    toCIK SymbolKind_Method = CompletionItemKind_Method
    toCIK SymbolKind_Function = CompletionItemKind_Function
    toCIK SymbolKind_Constructor = CompletionItemKind_Constructor
    toCIK SymbolKind_Field = CompletionItemKind_Field
    toCIK SymbolKind_Variable = CompletionItemKind_Variable
    toCIK SymbolKind_Class = CompletionItemKind_Class
    toCIK SymbolKind_Interface = CompletionItemKind_Interface
    toCIK SymbolKind_Module = CompletionItemKind_Module
    toCIK SymbolKind_Property = CompletionItemKind_Property
    toCIK SymbolKind_Enum = CompletionItemKind_Enum
    toCIK SymbolKind_File = CompletionItemKind_File
    toCIK SymbolKind_EnumMember = CompletionItemKind_EnumMember
    toCIK SymbolKind_Constant = CompletionItemKind_Constant
    toCIK SymbolKind_Struct = CompletionItemKind_Struct
    toCIK SymbolKind_Event = CompletionItemKind_Event
    toCIK SymbolKind_Operator = CompletionItemKind_Operator
    toCIK SymbolKind_TypeParameter = CompletionItemKind_TypeParameter
    toCIK _ = CompletionItemKind_Value

makeHover :: FileCache -> Stmt -> PosInfo -> IO (Maybe Hover)
makeHover fc stmt (PosInfo sp x info) = fmap (hover . code) <$> case info of
  SortInfo -> return $ showSort <$> H.lookup x (eSorts env)
  VarInfo b -> return $ Just $ fromMaybe (showBinder src b) $ do
    CA.Decl d <- Just (stKind (last (CA.nested stmt)))
    args <- declArgs <$> H.lookup (CA.nText (CA.dName d)) (eDecls env)
    showVar args x
  TermInfo -> decl
  AtomInfo True -> decl
  _ -> return Nothing
  where
  src = fcSource fc
  env = fcEnv fc
  decl = traverse (showDecl (newPretty env src)) (H.lookup x (eDecls env))
  declArgs = \case
    CE.TermD t -> CE.tArgs t
    CE.ThmD t -> CE.thArgs t
  hover ms = Hover (InL $ MarkupContent MarkupKind_Markdown ms) (Just (toRange src sp))
  code s = "```mm0\n" <> s <> "\n```"

goToDefinition :: FileCache -> Uri -> PosInfo -> [Location]
goToDefinition fc uri (PosInfo _ x info) = case info of
  SortInfo -> maybeToList $ toLocation src . CE.sSpan <$> H.lookup x (eSorts env)
  VarInfo b -> [Location uri (toRange src (binderSpan b))]
  TermInfo -> decl
  AtomInfo quoted -> [l | quoted, l <- decl] ++
    maybeToList (H.lookup x (eLisp env) >>= ldSource <&> toLocation src . fst)
  FileInfo -> maybeToList $ flip Location (Range pos0 pos0) <$> relativeUri x uri
  where
  src = fcSource fc
  env = fcEnv fc
  decl = maybeToList $ toLocation src . CE.declSpan <$> H.lookup x (eDecls env)
  pos0 = Position 0 0

relativeUri :: T.Text -> Uri -> Maybe Uri
relativeUri t (Uri uri) = do
  relUri <- parseURIReference $ T.unpack t
  absUri <- parseURI $ T.unpack uri
  return $ Uri $ T.pack $ show $ relUri `relativeTo` absUri

getSymbols :: FileCache -> IO [DocumentSymbol]
getSymbols fc = do
  globals <- forM (H.toList (eLisp env)) $ \(x, d) -> do
    kind <- lispKind <$> CL.unwrap (ldValue d)
    return $ symbol x Nothing <$> ldSource d <*> kind
  decls <- forM (H.toList (eDecls env)) $ \(x, d) -> do
    ty <- showDeclType (newPretty env src) d
    return $ case d of
      CE.TermD t -> symbol x (Just ty) (CE.tSpan t, CE.tFull t) SymbolKind_Constructor
      CE.ThmD t -> symbol x (Just ty) (CE.thSpan t, CE.thFull t) SymbolKind_Method
  let sorts = [symbol x Nothing (CE.sSpan s, CE.sFull s) SymbolKind_Class | (x, s) <- H.toList (eSorts env)]
  return $ sortOn (\ds -> ds ^. L.selectionRange . L.start) (catMaybes globals ++ sorts ++ decls)
  where
  src = fcSource fc
  env = fcEnv fc
  symbol x det (FileSpan _ sp, full) kind =
    DocumentSymbol x det kind Nothing Nothing (toRange src full) (toRange src sp) Nothing

lispKind :: CL.LispVal -> Maybe SymbolKind
lispKind = \case
  CL.List _ -> Just SymbolKind_Array
  CL.DottedList _ _ -> Just SymbolKind_Object
  CL.Number _ -> Just SymbolKind_Number
  CL.String _ -> Just SymbolKind_String
  CL.Bool _ -> Just SymbolKind_Boolean
  CL.Syntax _ -> Just SymbolKind_Event
  CL.Undef -> Nothing
  CL.Proc _ -> Just SymbolKind_Function
  CL.AtomMap _ -> Just SymbolKind_Object
  _ -> Just SymbolKind_Constant
