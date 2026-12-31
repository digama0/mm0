import MM0.Convert.ExportMMB
import MM0.Convert.ExportMMU
import MM0.Driver.Files

/-! The `compile` command, which has the same options and output as `mm0-rs compile`. -/

namespace MM0.Compiler

structure Args where
  noProofs : Bool := false
  checkParens : Bool := false
  quiet : Bool := false
  strip : Bool := false
  warnAsError : Bool := false
  /-- The file for the results of `output` commands. -/
  output : Option String := none
  files : Array String := #[]

def usage : String := "Usage: mm0-lean compile [OPTIONS] INPUT.{mm0,mm1,mmu} [OUTPUT.{mmb,mmu}]
       mm0-lean server

The server command starts a language server, which uses standard input and output.

Options:
  -n, --no-proofs                Disable proof checking until (check-proofs #t)
      --warn-unnecessary-parens  Warn on unnecessary parentheses
  -q, --quiet                    Hide diagnostic messages
  -s, --strip                    Don't add debugging data to .mmb files
  -W, --warn-as-error            Report error code 1 for warnings
  -o, --output FILE              Print 'output' commands to a file ('-' for stdout)"

/-- Set an option without an argument, given its long or short name. -/
private def flag? (args : Args) : String → Option Args
  | "n" | "no-proofs" => some { args with noProofs := true }
  | "warn-unnecessary-parens" => some { args with checkParens := true }
  | "q" | "quiet" => some { args with quiet := true }
  | "s" | "strip" => some { args with strip := true }
  | "W" | "warn-as-error" => some { args with warnAsError := true }
  | _ => none

def Args.parse (args : Args := {}) : List String → Except String Args
  | [] => return args
  | "-o" :: file :: rest | "--output" :: file :: rest => { args with output := file }.parse rest
  | s :: rest => do
    let unknown := s!"unrecognized option `{s}'"
    let args ← match s.toList with
      | '-' :: '-' :: long =>
        let some args := flag? args (.ofList long) | throw unknown
        pure args
      | '-' :: short@(_ :: _) => short.foldlM (init := args) fun args c =>
        (flag? args c.toString).elim (throw unknown) pure
      | _ => pure { args with files := args.files.push s }
    args.parse rest

private def compileFile (args : Args) (input : String) (output : Option String) : IO UInt32 := do
  let files ← Files.new (if args.quiet then .quiet else .normal) { checkProofs := !args.noProofs, checkParens := args.checkParens }
  let some env := (← files.elabFile (← Files.resolve input)).bind (·.env?) | return 1
  if ← files.hasErrors .error then return 1
  if let some out := args.output then
    let (bytes, err) := InOut.runOutput env
    if out == "-" then (← IO.getStdout).write bytes else IO.FS.writeBinFile out bytes
    if let some (⟨file, sp⟩, msg) := err then
      files.printError file (.error sp msg)
      return 1
  files.printProgress
    s!"{env.sorts.size} sorts, {env.terms} term/def, {env.decls.size - env.terms} ax/thm"
  if let some out := output then
    if (System.FilePath.extension out).any (·.toLower == "mmu") then
      IO.FS.writeFile out (← IO.ofExcept (exportMMU env))
    else
      let (bytes, warnings) ← IO.ofExcept (exportMMB env args.strip)
      IO.FS.writeBinFile out bytes
      warnings.forM files.printWarning
  return if ← files.hasErrors (if args.warnAsError then .warning else .error) then 1 else 0

/-- Run the command, and return the exit code. -/
def compile (args : List String) : IO UInt32 := do
  match Args.parse {} args with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 1
  | .ok args =>
    match args.files.toList with
    | [input] => run args input none
    | [input, output] => run args input (some output)
    | _ => IO.eprintln usage; return 1
where
  run (args : Args) (input : String) (output : Option String) : IO UInt32 :=
    try compileFile args input output catch e => do
      IO.eprintln s!"{input}: {e}"
      return 1

end MM0.Compiler
