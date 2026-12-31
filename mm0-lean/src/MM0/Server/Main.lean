import Lean.Data.Lsp
import MM0.Driver.Files
import MM0.Server.PositionInfo
import MM0.Print.Signature

/-! The language server, which uses the messages of Lean's own language server.

A file is elaborated from the start when it changes, in a different thread. Imported files are only
elaborated again if they or their imports have changed. -/

namespace MM0.Server

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Lsp Lean.JsonRpc
open Lean.IO.FS.Stream (readLspMessage writeLspMessage)
open System.Uri (pathToUri fileUriToPath?)
open Std (HashMap)

/-- A file that is open in the editor. -/
structure Document where
  uri : DocumentUri
  version : Int
  source : Source
  /-- This is different each time that the file is elaborated. -/
  generation : Nat
  task : Task (Except IO.Error (Option Elaborated))

structure Context where
  files : Files
  output : Std.Mutex IO.FS.Stream
  /-- This is only changed by the main thread. -/
  documents : IO.Ref (HashMap FileRef Document)
  generation : IO.Ref Nat

abbrev ServerM := ReaderT Context IO

/-! ### Positions -/

private def toRange (src : Source) (sp : Span) : Range :=
  let position (o : Offset) : Position :=
    let (line, character) := src.positionUtf16 o
    { line, character }
  { start := position sp.start, «end» := position sp.stop }

private def toOffset (src : Source) (pos : Position) : Offset := src.offsetUtf16 pos.line pos.character

private def toFile (uri : DocumentUri) : IO FileRef := do
  -- A file that was never saved does not have a path
  let path := (fileUriToPath? uri).getD uri
  try Files.resolve path catch _ => FileRef.ofPath path

private def toUri (file : FileRef) : ServerM DocumentUri := do
  let docs ← (← read).documents.get
  return docs[file]?.elim (pathToUri file.path) (·.uri)

private def toLocation (sp : FileSpan) : ServerM Location := do
  let src := (← (← read).files.source? sp.file).getD default
  return { uri := ← toUri sp.file, range := toRange src sp.span }

/-! ### Requests -/

/-- An open file that has been elaborated. -/
structure View where
  file : FileRef
  uri : DocumentUri
  source : Source
  ast : AST
  env : Env

namespace View

variable (v : View)

private def pretty : Pretty := ⟨v.env, v.source⟩

def hover (pos : Position) : ServerM (Option Hover) := do
  let some (stmt, i) := PosInfo.find? v.ast v.env.parser (toOffset v.source pos) | return none
  let code (s : String) (doc : Option String) : Option String :=
    some (s!"```metamath-zero\n{s}\n```" ++ doc.elim "" ("\n\n" ++ trimMargin ·))
  let decl : ServerM (Option String) := do
    let some d := v.env.decls[i.text]? | return none
    return code (← d.signature v.pretty) d.doc
  let text ← match i.kind with
    | .sort => pure <| v.env.sorts[i.text]?.bind fun s => code s.signature s.doc
    | .var b =>
      -- The type can be missing in the file, so it is better to use the elaborated declaration
      let inferred := do
        let .decl d := (← stmt.nested.getLast?).kind | none
        (← v.env.decls[d.name.text]?).argSignature? i.text
      pure (code (inferred.getD (b.signature v.source)) none)
    | .term => decl
    | .atom quoted =>
      match ← if quoted then decl else pure none with
      | some s => pure (some s)
      | none => pure ((v.env.lisp[i.text]?.bind (·.doc)).map trimMargin)
    | .file => pure none
  return text.map fun value => {
    contents := { kind := .markdown, value }
    range? := toRange v.source i.span }

def definition (pos : Position) : ServerM (Array Location) := do
  let some (_, i) := PosInfo.find? v.ast v.env.parser (toOffset v.source pos) | return #[]
  let decl := (v.env.decls[i.text]?.map (·.span)).toList
  let spans : List FileSpan ← match i.kind with
    | .sort => pure (v.env.sorts[i.text]?.map (·.span)).toList
    | .var b => pure [⟨v.file, b.nameSpan⟩]
    | .term => pure decl
    | .atom quoted =>
      let global := (v.env.lisp[i.text]?.bind (·.source)).map (·.1)
      pure ((if quoted then decl else []) ++ global.toList)
    | .file =>
      let path := (v.file.path.parent.getD ".") / (i.text : System.FilePath)
      try pure [⟨← Files.resolve path, .empty 0⟩] catch _ => pure []
  return (← spans.mapM toLocation).toArray

/-- The kind of a global, unless it is undefined. -/
private def globalKind? (d : LispData) : BaseIO (Option SymbolKind) := do
  return match ← d.val.unwrap with
    | .undef => none
    | .list _ => some .array
    | .dotted .. | .atomMap _ | .annot .. | .ref .. => some .object
    | .number _ => some .number
    | .string _ => some .string
    | .bool _ => some .boolean
    | .syntax _ => some .event
    | .proc _ => some .function
    | .atom _ | .mvar .. | .goal _ => some .constant

def symbols : ServerM (Array DocumentSymbol) := do
  let symbol (name : Atom) (span : FileSpan) (full : Span) (kind : SymbolKind) (detail : BaseIO String) :
      BaseIO (Option DocumentSymbol) := do
    unless span.file == v.file do return none
    return some <| .mk {
      name, kind, detail? := ← detail
      range := toRange v.source full, selectionRange := toRange v.source span.span }
  v.env.stmts.filterMapM fun
    | .sort x => do
      let some s := v.env.sorts[x]? | return none
      symbol x s.span s.full .class (pure s.signature)
    | .decl x => do
      let some d := v.env.decls[x]? | return none
      let (full, kind) := match d with
        | .term t => (t.full, .constructor)
        | .thm t => (t.full, .method)
      symbol x d.span full kind (d.signature v.pretty)
    | .global x => do
      let some d := v.env.lisp[x]? | return none
      let some (span, full) := d.source | return none
      let some kind ← globalKind? d | return none
      symbol x span full kind (d.val.print v.source)
    | .output _ => return none

/-- All names. The details are added when an item is selected, because there can be many. -/
def completions : ServerM CompletionList := do
  let item (label : Atom) (kind : CompletionItemKind) : CompletionItem :=
    { label, kind? := some kind, data? := some v.uri }
  let sorts := v.env.sorts.keys.map (item · .class)
  let decls := v.env.decls.toList.map fun (x, d) =>
    item x (match d with | .term _ => .constructor | .thm _ => .method)
  let globals ← v.env.lisp.toList.filterMapM fun (x, d) => do
    match ← d.val.unwrap with
    | .proc (.builtin b) => return if b.name == x then none else some (item x .function)
    | .proc _ => return some (item x .function)
    | .syntax _ => return some (item x .event)
    | .atom _ | .mvar .. | .goal _ => return some (item x .constant)
    | _ => return some (item x .value)
  let builtins := Builtin.allNames.map (item · .keyword)
  return { isIncomplete := false, items := (builtins ++ sorts ++ decls ++ globals).toArray }

/-- Add the details to an item from `completions`. -/
def resolve (item : CompletionItem) : ServerM CompletionItem := do
  let withDetail (detail : String) (doc : Option String) : CompletionItem := { item with
    detail? := detail
    documentation? := doc.map ({ kind := .markdown, value := · }) }
  match item.kind? with
  -- Built-in functions
  | some .keyword => return item
  | some .class => return v.env.sorts[item.label]?.elim item fun s => withDetail s.signature s.doc
  | some .constructor | some .method =>
    let some d := v.env.decls[item.label]? | return item
    return withDetail (← d.signature v.pretty) d.doc
  | _ =>
    let some d := v.env.lisp[item.label]? | return item
    return withDetail (← d.val.print v.source) d.doc

end View

/-- A question about an open file. If the file does not have an environment, then there is a default
answer. -/
structure Query where
  uri : DocumentUri
  answer : View → ServerM Json
  default : Json := .null

/-- Find the parser of the parameters of a request. -/
private def query? : String → Option (Json → Except String Query)
  | "textDocument/hover" => some (atPosition View.hover)
  | "textDocument/definition" => some (atPosition View.definition)
  | "textDocument/documentSymbol" => some fun j =>
    return { uri := ← document j, answer := (toJson <$> ·.symbols), default := .arr #[] }
  | "textDocument/completion" => some fun j =>
    return { uri := ← document j, answer := (toJson <$> ·.completions), default := .arr #[] }
  | "completionItem/resolve" => some fun j => do
    let item : CompletionItem ← fromJson? j
    let uri ← (item.data?.getD .null).getStr?
    return { uri, answer := (toJson <$> ·.resolve item), default := j }
  | _ => none
where
  document (j : Json) : Except String DocumentUri :=
    return (← j.getObjValAs? TextDocumentIdentifier "textDocument").uri
  atPosition {α : Type} [ToJson α] (f : View → Position → ServerM α) (j : Json) : Except String Query := do
    let pos ← j.getObjValAs? Position "position"
    return { uri := ← document j, answer := (toJson <$> f · pos) }

/-! ### Messages -/

private def send (msg : Message) : ServerM Unit := do
  (← read).output.atomically do writeLspMessage (← get) msg

private def sendError (id : RequestID) (code : ErrorCode) (message : String) : ServerM Unit :=
  send (.responseError id code message none)

/-- Answer a request when the file has been elaborated, without waiting for it. -/
private def answer (id : RequestID) (q : Query) : ServerM Unit := do
  let file ← toFile q.uri
  let some doc := (← (← read).documents.get)[file]? | sendError id .invalidParams "the file is not open"
  let cx ← read
  discard <| IO.mapTask (t := doc.task) fun r => (do
    try
      let view? : Option View := do
        let r ← (← r.toOption)
        return { file, uri := doc.uri, source := doc.source, ast := ← r.ast, env := ← r.env? }
      send (.response id (← view?.elim (pure q.default) q.answer))
    catch e => sendError id .internalError (toString e) : ServerM Unit).run cx

private def toDiagnostic (src : Source) (e : MM0.Diagnostic) : ServerM Lean.Lsp.Diagnostic := do
  let related ← e.related.mapM fun (sp, message) => return { location := ← toLocation sp, message }
  return {
    range := toRange src e.span
    fullRange? := none
    severity? := some (match e.level with | .error => .error | .warning => .warning | .info => .information)
    source? := some "mm0-lean"
    message := e.message
    relatedInformation? := if related.isEmpty then none else some related.toArray }

private def publish (uri : DocumentUri) (version? : Option Int) (diagnostics : Array Lean.Lsp.Diagnostic) :
    Message :=
  let params : PublishDiagnosticsParams := { uri, version?, diagnostics }
  ({ method := "textDocument/publishDiagnostics", param := params } : Notification _)

/-- Start to elaborate an open file. The errors are only sent if the file did not change since then. -/
private def start (file : FileRef) (doc : Document) : ServerM Unit := do
  let cx ← read
  IO.cancel doc.task
  let generation ← cx.generation.modifyGet fun n => (n, n + 1)
  let task ← IO.asTask (prio := .dedicated) (cx.files.elabFile file)
  cx.documents.modify (·.insert file { doc with generation, task })
  discard <| IO.mapTask (t := task) fun r => (do
    let errors ← match r with
      | .ok r => ((r.elim #[] (·.errors)).filter (!·.message.isEmpty)).mapM (toDiagnostic doc.source)
      | .error e => pure #[← toDiagnostic doc.source (.error (.empty 0) (toString e))]
    cx.output.atomically do
      if (← cx.documents.get)[file]?.any (·.generation == generation) then
        writeLspMessage (← get) (publish doc.uri doc.version errors) : ServerM Unit).run cx

/-- Elaborate the open files that are affected by a change. -/
private def refresh (changed : List FileRef) : ServerM Unit := do
  let files := (← read).files
  for file in ← files.invalidate (changed ++ (← files.changedOnDisk)) do
    if let some doc := (← (← read).documents.get)[file]? then start file doc

/-- Set the text of an open file. -/
private def setText (uri : DocumentUri) (version : Int) (source : Source) : ServerM Unit := do
  let cx ← read
  let file ← toFile uri
  cx.files.setSource file source
  cx.documents.modify (·.alter file fun
    | some doc => some { doc with version, source }
    | none => some { uri, version, source, generation := 0, task := .pure (.ok none) })
  refresh [file]

private def applyChange (src : Source) : TextDocumentContentChangeEvent → Source
  | .rangeChange r text => src.replace ⟨toOffset src r.start, toOffset src r.end⟩ text
  | .fullChange text => .ofString text

private def notification (method : String) (params : Json) : ServerM Unit := do
  let parse {α : Type} [FromJson α] : IO α := IO.ofExcept (fromJson? params)
  match method with
  | "textDocument/didOpen" =>
    let { textDocument := d } : DidOpenTextDocumentParams ← parse
    setText d.uri d.version (.ofString d.text)
  | "textDocument/didChange" =>
    let { textDocument := d, contentChanges } : DidChangeTextDocumentParams ← parse
    let some doc := (← (← read).documents.get)[← toFile d.uri]? | return
    setText d.uri ((d.version?.map Int.ofNat).getD doc.version) (contentChanges.foldl applyChange doc.source)
  | "textDocument/didSave" => refresh []
  | "textDocument/didClose" =>
    let { textDocument := d } : DidCloseTextDocumentParams ← parse
    let cx ← read
    let file ← toFile d.uri
    if let some doc := (← cx.documents.get)[file]? then
      IO.cancel doc.task
      cx.documents.modify (·.erase file)
      send (publish doc.uri none #[])
    cx.files.close file
    refresh [file]
  | _ => return

private def capabilities : ServerCapabilities where
  textDocumentSync? := some {
    openClose := true, change := .incremental, willSave := false, willSaveWaitUntil := false
    save? := some { includeText := false } }
  completionProvider? := some { resolveProvider := true }
  hoverProvider := true
  definitionProvider := true
  documentSymbolProvider := true

private def request (id : RequestID) (method : String) (params : Json) : ServerM Unit := do
  match method with
  | "initialize" =>
    let result : InitializeResult := { capabilities, serverInfo? := some { name := "mm0-lean" } }
    send (.response id (toJson result))
  | "shutdown" => send (.response id .null)
  | _ => match query? method with
    | none => sendError id .methodNotFound s!"unknown request '{method}'"
    | some parse => match parse params with
      | .ok q => answer id q
      | .error e => sendError id .invalidParams e

/-- Handle messages until the client asks to exit. The result is the exit code, which depends on
whether there was a request to shut down before. -/
private partial def loop (input : IO.FS.Stream) (isShutdown : Bool := false) : ServerM UInt32 := do
  match ← readLspMessage input with
  | .notification "exit" _ => return if isShutdown then 0 else 1
  | .notification method params =>
    try notification method (toJson params) catch e => IO.eprintln s!"{method}: {e}"
    loop input isShutdown
  | .request id method params =>
    try request id method (toJson params) catch e => sendError id .internalError (toString e)
    loop input (isShutdown || method == "shutdown")
  | .response .. | .responseError .. => loop input isShutdown

/-- Run the language server, and return the exit code. -/
def main : IO UInt32 := do
  let cx : Context := {
    files := ← Files.new .silent {}
    output := ← Std.Mutex.new (← IO.getStdout)
    documents := ← IO.mkRef ∅
    generation := ← IO.mkRef 0 }
  let code ← try (loop (← IO.getStdin)).run cx catch e => do IO.eprintln (toString e); pure 1
  -- Do not wait for files that are still being elaborated
  IO.Process.exit code.toUInt8

end MM0.Server
