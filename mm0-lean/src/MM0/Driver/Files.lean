import Std.Sync.Mutex
import MM0.Elab.Statement
import MM0.Convert.ImportMMU
import MM0.Print.Snippet

/-! Loading files, elaborating them in parallel, and displaying their errors. -/

namespace MM0

open Std (HashMap)

/-- An error that is also displayed at the commands that import the file, directly or not. -/
structure Upstream where
  file : FileRef
  error : Diagnostic
  /-- The number of other errors. -/
  more : Nat := 0

namespace Upstream

def toDiagnostic (u : Upstream) (sp : Span) : Diagnostic :=
  let offset := String.ofList (Nat.toDigits 16 u.error.span.start)
  let more := if u.more == 0 then "" else s!"\n + {u.more} more"
  { level := u.error.level, span := sp
    message := s!"file contains errors:\n{u.file.name}:0x{offset}: {u.error.message}{more}" }

/-- The first of the most severe errors, not counting information. -/
def first? (us : List Upstream) : Option Upstream :=
  [ErrorLevel.error, .warning].findSome? fun level =>
    match us.filter (·.error.level == level) with
    | [] => none
    | u :: us => some { u with more := u.more + us.length }

end Upstream

/-- Everything that is known about a file after elaborating it. -/
structure Elaborated where
  /-- The syntax of the file, except for `.mmu` files. -/
  ast : Option AST := none
  /-- All errors, including those of the parser. -/
  errors : Array Diagnostic
  /-- What is displayed in the files that import this one. -/
  upstream : Option Upstream := none
  result : ImportResult
  deriving Inhabited

/-- The environment, unless there is an import cycle. -/
def Elaborated.env? (e : Elaborated) : Option Env :=
  match e.result with
  | .imported env => some env
  | .cycle _ => none

/-- A file that has been loaded. -/
structure File where
  source : Source
  /-- When the file was changed, or `none` if the text is not from the disk but from an editor. -/
  modified : Option IO.FS.SystemTime
  /-- The files that are imported by this one, as far as they are known. -/
  imports : List FileRef := []
  /-- Is the file already being elaborated? -/
  started : IO.Ref Bool
  result : IO.Promise Elaborated

def File.new (source : Source) (modified : Option IO.FS.SystemTime) : BaseIO File :=
  return { source, modified, started := ← IO.mkRef false, result := ← IO.Promise.new }

/-- What is printed on standard output. -/
inductive Verbosity where
  | silent
  /-- Only errors. -/
  | quiet
  | normal
  deriving BEq

structure Files where
  verbosity : Verbosity
  options : Options
  table : Std.Mutex (HashMap FileRef File)
  /-- A counter that is shared by all files. -/
  unique : IO.Ref Nat
  /-- The most severe error that was displayed. -/
  worst : IO.Ref (Option ErrorLevel)

namespace Files

def new (verbosity : Verbosity) (options : Options) : BaseIO Files :=
  return { verbosity, options, table := ← Std.Mutex.new ∅, unique := ← IO.mkRef 0, worst := ← IO.mkRef none }

variable (fs : Files)

/-! ### Output -/

/-- Display a message about the progress. -/
def printProgress (msg : String) : IO Unit := do
  if fs.verbosity == .normal then IO.println msg

private def addLevel (level : ErrorLevel) : BaseIO Unit :=
  fs.worst.modify fun worst => some (worst.elim level (max level))

/-- Was there an error of at least the given level? -/
def hasErrors (level : ErrorLevel) : BaseIO Bool := return (← fs.worst.get).any (level ≤ ·)

/-- Display an error in a file. -/
def printError (file : FileRef) (e : Diagnostic) : IO Unit := do
  fs.addLevel e.level
  if fs.verbosity == .silent then return
  let table ← fs.table.atomically get
  let source (f : FileRef) : Source := (table[f]?.map (·.source)).getD default
  let position (pos : FileSpan) : String :=
    let (line, col) := (source pos.file).positionUtf16 pos.span.start
    s!"{pos.file.rel}:{line + 1}:{col + 1}"
  IO.println (Snippet.render position file (source file) e)

/-- Display a warning that has no position. -/
def printWarning (msg : String) : IO Unit := do
  fs.addLevel .warning
  IO.println (Snippet.renderTitle .warning msg ++ "\n")

/-! ### Loading -/

/-- Get the canonical path of a file. -/
def resolve (path : System.FilePath) : IO FileRef := do
  unless ← path.pathExists do throw (.userError "No such file or directory (os error 2)")
  FileRef.ofPath (← IO.FS.realPath path)

/-- Read a file, unless it has already been read. -/
private def load (file : FileRef) : IO File := fs.table.atomically do
  if let some f := (← get)[file]? then return f
  if ← file.path.isDir then throw (IO.userError "Is a directory (os error 21)")
  if file.path.extension == some "mmb" then throw (IO.userError "MMB files cannot be used as input")
  let some text := String.fromUTF8? (← IO.FS.readBinFile file.path)
    | throw (IO.userError "stream did not contain valid UTF-8")
  let f ← File.new (.ofString text) (← file.path.metadata).modified
  modify (·.insert file f)
  return f

/-- Elaborate a file, given the files that are waiting for it. Files are only elaborated once. -/
private partial def elabWith (parents : List FileRef) (file : FileRef) : IO (Task (Option Elaborated)) := do
  let f ← fs.load file
  unless ← f.started.swap true do f.result.resolve (← elabSource f)
  return f.result.result?
where
  elabSource (f : File) : IO Elaborated := do
    let ctx ← Context.new file f.source (file.path.extension == some "mm0") fs.options fs.unique
    if file.path.extension == some "mmu" then
      let (env, err) ← importMMU ctx
      finish { errors := err.toArray, result := .imported env } err.toArray
    else
      let ast := AST.parse f.source
      for e in ast.errors do fs.printError file e
      fs.printProgress s!"elab {file.name}"
      let (errs, result) ← elaborate ctx import_ ast
      let imports ← if fs.verbosity == .silent then upstream ast else pure []
      let own := errs.toList.map fun error => { file, error }
      finish {
        ast, result
        errors := ast.errors ++ imports.map (fun (sp, u) => u.toDiagnostic sp) ++ errs
        upstream := Upstream.first? (imports.map (·.2) ++ own) } errs
  /-- The errors in imported files, which have been elaborated at this point. These are not printed,
  because the errors themselves are already printed. -/
  upstream (ast : AST) : IO (List (Span × Upstream)) := do
    let imports := ast.stmts.toList.flatMap Stmt.nested |>.filterMap fun s =>
      match s.kind with | .import sp path => some (sp, path) | _ => none
    imports.filterMapM fun (sp, path) => do
      let some file' ← (some <$> resolveImport path) <|> pure none | return none
      let some f := (← fs.table.atomically get)[file']? | return none
      -- The file is not finished if there is an import cycle
      unless ← IO.hasFinished f.result.result? do return none
      return (← IO.wait f.result.result?).bind (·.upstream) |>.map (sp, ·)
  resolveImport (path : ByteArray) : IO FileRef :=
    resolve ((file.path.parent.getD ".") / (decode path : System.FilePath))
  finish (r : Elaborated) (errs : Array Diagnostic) : IO Elaborated := do
    fs.printProgress s!"elabbed {file.name}"
    for e in errs do
      fs.printError file e
      unless fs.verbosity == .silent do IO.println ""
    return r
  import_ (path : ByteArray) : IO Loading := do
    let stack := file :: parents
    let file' ← resolveImport path
    fs.table.atomically <| modify (·.modify file fun f => { f with imports := file' :: f.imports })
    discard <| fs.load file'
    if stack.contains file' then return { file := file', wait := return .cycle stack }
    let task ← IO.asTask (prio := .dedicated) (elabWith stack file')
    return { file := file', wait := do
      match ← IO.wait task with
      | .ok result => return (← IO.wait result).elim (.cycle []) (·.result)
      | .error _ => return .cycle [] }

/-- Elaborate a file, and everything that it imports. -/
def elabFile (file : FileRef) : IO (Option Elaborated) := do IO.wait (← fs.elabWith [] file)

/-! ### Changing files -/

/-- The text of a file, if it was loaded. -/
def source? (file : FileRef) : BaseIO (Option Source) :=
  return (← fs.table.atomically get)[file]?.map (·.source)

/-- Use the text from an editor instead of the file on the disk. -/
def setSource (file : FileRef) (source : Source) : BaseIO Unit := do
  let f ← File.new source none
  fs.table.atomically <| modify (·.insert file f)

/-- Use the file on the disk again. -/
def close (file : FileRef) : BaseIO Unit := fs.table.atomically <| modify (·.erase file)

/-- The loaded files that have been changed or deleted on the disk. -/
def changedOnDisk : BaseIO (List FileRef) := do
  (← fs.table.atomically get).toList.filterMapM fun (file, f) => do
    let some time := f.modified | return none
    let now? := (← file.path.metadata.toBaseIO).toOption.map (·.modified)
    return if now?.any (· == time) then none else some file

/-- Forget the results for some files and for all files that import them. This returns those files. -/
def invalidate (changed : List FileRef) : BaseIO (List FileRef) := fs.table.atomically do
  let stale := importers (← get) changed
  for file in stale do
    if let some f := (← get)[file]? then
      -- Text from an editor cannot be loaded again
      if f.modified.isSome then modify (·.erase file) else
        let f ← File.new f.source none
        modify (·.insert file f)
  return stale
where
  /-- Add the files that import a file in the list, until there are no others. -/
  importers (table : HashMap FileRef File) (files : List FileRef) : List FileRef := Id.run do
    let mut found := files
    for _ in 0...table.size do
      let more := table.toList.filterMap fun (file, f) =>
        if !found.contains file && f.imports.any found.contains then some file else none
      if more.isEmpty then break
      found := found ++ more
    return found

end Files

end MM0
