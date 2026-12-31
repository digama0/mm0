import MM0.Print.Pretty

/-! The state of the elaborator, and the monad that it runs in. -/

namespace MM0

open Std (HashMap)

/-! ### Local context -/

/-- The metavariables for a variable whose sort is being inferred, one for each expected sort. They
are assigned when the sort is known. -/
structure Constraints where
  unknown : Option LispRef := none
  provable : Option LispRef := none
  /-- The metavariables for each sort, in alphabetical order. -/
  sorts : List (Atom × LispRef) := []

namespace Constraints

def get? (cs : Constraints) (target : InferTarget) : Option LispRef :=
  match target with
  | .unknown => cs.unknown
  | .provable => cs.provable
  | .bound s | .reg s => cs.sorts.lookup s

def insert (cs : Constraints) (target : InferTarget) (r : LispRef) : Constraints :=
  match target with
  | .unknown => { cs with unknown := r }
  | .provable => { cs with provable := r }
  | .bound s | .reg s => { cs with
      sorts := cs.sorts.takeWhile (·.1 < s) ++ (s, r) :: (cs.sorts.dropWhile (·.1 < s)).filter (·.1 != s) }

end Constraints

/-- What is known about the type of a variable. -/
inductive InferSort where
  | bound (sort : Atom) (used : Bool)
  | reg (sort : Atom) (deps : List Atom) (used : Bool)
  | unknown (span : Span) (mustBound dummy : Bool) (constraints : Constraints)

namespace InferSort

def sort? : InferSort → Option Atom
  | bound s _ | reg s .. => some s
  | unknown .. => none

def isBound : InferSort → Bool
  | bound .. => true
  | _ => false

def markUsed : InferSort → InferSort
  | bound s _ => bound s true
  | reg s ds _ => reg s ds true
  | ty => ty

/-- Is this a variable with a known type that is not used? -/
def isUnused : InferSort → Bool
  | bound _ used | reg _ _ used => !used
  | unknown .. => false

end InferSort

structure LocalVar where
  dummy : Bool
  type : InferSort

/-- An argument of a declaration. The type of an argument with a name is in the table of variables. -/
inductive LocalArg where
  | named (span : Span) (x : Atom)
  | anon (span : Span) (type : InferSort)

structure LocalContext where
  vars : HashMap Atom LocalVar := ∅
  /-- The arguments of the declaration in order. -/
  args : Array LocalArg := #[]
  mvars : Array LispRef := #[]
  goals : Array Val := #[]
  /-- The type and proof of each hypothesis or subproof. -/
  proofs : HashMap Atom (Val × Val) := ∅
  proofOrder : Array (Atom × Val) := #[]
  closer : Val := .undef
  deriving Inhabited

namespace LocalContext

def addProof (lc : LocalContext) (x : Atom) (type p : Val) : LocalContext :=
  { lc with proofs := lc.proofs.insert x (type, p), proofOrder := lc.proofOrder.push (x, type) }

def addVar (lc : LocalContext) (x : Atom) (v : LocalVar) : LocalContext :=
  { lc with vars := lc.vars.insert x v }

/-- The first unused name of the form `_1`, `_2`, etc. -/
partial def freshVar (lc : LocalContext) (n : Nat := 1) : Atom :=
  let x := s!"_{n}"
  if lc.vars.contains x then lc.freshVar (n + 1) else x

end LocalContext

/-! ### Options -/

/-- Which kinds of messages are enabled. -/
structure ReportMode where
  error : Bool
  warning : Bool
  info : Bool

def ReportMode.active (m : ReportMode) : ErrorLevel → Bool
  | .error => m.error
  | .warning => m.warning
  | .info => m.info

structure Options where
  checkProofs : Bool := true
  checkParens : Bool := false
  unusedVars : Bool := true
  reporting : ReportMode := ⟨true, true, true⟩
  backtrace : ReportMode := ⟨true, false, false⟩
  /-- The time limit for each statement in nanoseconds. -/
  timeout : Option Nat := some 5000000000
  stackLimit : Nat := 1024
  deriving Inhabited

/-- The role of a term that makes up strings, for `output string` commands. -/
inductive StringTerm where
  | empty | char | concat
  | digit (n : Fin 16)

/-! ### The monad -/

structure Context where
  file : FileRef
  source : Source
  mm0Mode : Bool
  /-- A counter that is shared by all of the files that are being elaborated. -/
  unique : IO.Ref Nat
  env : IO.Ref Env
  lctx : IO.Ref LocalContext
  errors : IO.Ref (Array Diagnostic)
  options : IO.Ref Options
  deadline : IO.Ref (Option Nat)
  /-- The terms used by output commands, once they have been checked. -/
  strings : IO.Ref (Option (HashMap Atom StringTerm))

def Context.new (file : FileRef) (source : Source) (mm0Mode : Bool) (options : Options)
    (unique : IO.Ref Nat) : BaseIO Context :=
  return { file, source, mm0Mode, unique
           env := ← IO.mkRef {}, lctx := ← IO.mkRef {}, errors := ← IO.mkRef #[]
           options := ← IO.mkRef options, deadline := ← IO.mkRef none, strings := ← IO.mkRef none }

inductive Exn where
  | error (e : Diagnostic)
  /-- The continuation with the given number was called at a position. -/
  | jump (id : Nat) (span : Span)

abbrev Elab := ReaderT Context (EIO Exn)

def throwE (e : Diagnostic) : Elab α := throw (.error e)

instance : Inhabited (Elab α) := ⟨throwE (.error default "")⟩

def throwAt (sp : Span) (msg : String) : Elab α := throwE (.error sp msg)

def liftExcept : Except Diagnostic α → Elab α
  | .ok a => return a
  | .error e => throwE e

/-- Return errors instead of throwing them. Continuations can still be called. -/
def tryE (m : Elab α) : Elab (Except Diagnostic α) :=
  tryCatch (return .ok (← m)) fun
    | .error e => return .error e
    | e => throw e

def getEnv : Elab Env := do (← read).env.get
def modifyEnv (f : Env → Env) : Elab Unit := do (← read).env.modify f

def modifyParser (f : ParserEnv → ParserEnv) : Elab Unit := modifyEnv fun env => { env with parser := f env.parser }

def getLocal : Elab LocalContext := do (← read).lctx.get
def setLocal (lc : LocalContext) : Elab Unit := do (← read).lctx.set lc
def modifyLocal (f : LocalContext → LocalContext) : Elab Unit := do (← read).lctx.modify f

def getOptions : Elab Options := do (← read).options.get
def modifyOptions (f : Options → Options) : Elab Unit := do (← read).options.modify f

def report (e : Diagnostic) : Elab Unit := do
  if (← getOptions).reporting.active e.level then (← read).errors.modify (·.push e)

/-- Report errors instead of throwing them. -/
def reporting (default : α) (m : Elab α) : Elab α := do
  match ← tryE m with
  | .ok a => return a
  | .error e => report e; return default

/-- In MM0 files, warn about the use of MM1 features. -/
def warnMM0 (sp : Span) (msg : String) : Elab Unit := do
  if (← read).mm0Mode then report (.warning sp s!"(MM0 mode) {msg}")

def fileSpan (sp : Span) : Elab FileSpan := return ⟨(← read).file, sp⟩

/-- Run an action in a different local context, returning the final context. -/
def withLocal (lc : LocalContext) (m : Elab α) : Elab (α × LocalContext) := do
  let old ← getLocal
  setLocal lc
  let r ← tryE m
  let lc ← getLocal
  setLocal old
  return (← liftExcept r, lc)

def newId : Elab Nat := do (← read).unique.modifyGet fun n => (n, n + 1)

/-- Restart the time limit. -/
def resetTimeout : Elab Unit := do
  let deadline ← (← getOptions).timeout.mapM fun t => return (← IO.monoNanosNow) + t
  (← read).deadline.set deadline

/-- Call a lisp function. This is defined in `MM0.Lisp.Eval`, which depends on everything else. -/
@[extern "mm0_call_function"]
private opaque callFunctionImpl (sp : Span) (f : Val) (args : List Val) (ctx : Context) : EIO Exn Val

@[inherit_doc callFunctionImpl]
def callFunction (sp : Span) (f : Val) (args : List Val) : Elab Val := callFunctionImpl sp f args

/-! ### Lisp values -/

def getGlobal (x : Atom) : Elab (Option Val) := return (← getEnv).lisp[x]?.map (·.val)

def newRef (v : Val) : Elab LispRef := return ⟨← newId, ← Cell.new v⟩

def newMVar (target : InferTarget) (pos : Option FileSpan) : Elab Val := do
  let r ← newRef (.annot? pos (.mvar (← getLocal).mvars.size target))
  modifyLocal fun lc => { lc with mvars := lc.mvars.push r }
  return r.val

/-- Forget metavariables that have been assigned, and renumber the others. -/
def cleanMVars : Elab Unit := do
  let mut mvars := #[]
  for r in (← getLocal).mvars do
    let v ← r.get
    -- Metavariables that are assigned to other metavariables are also forgotten
    if let .mvar n target := v.unannot then
      if n != mvars.size then r.set (.annot? (← v.pos?) (.mvar mvars.size target))
      mvars := mvars.push r
  modifyLocal ({ · with mvars })

def setGoals (gs : List Val) : Elab Unit := do
  let gs ← (← gs.filterM fun g => g.isGoal).mapM fun g =>
    if g.ref?.isSome then return g else return (← newRef g).val
  modifyLocal ({ · with goals := gs.toArray })

/-- Add goals after the existing ones. -/
def addGoals (gs : List Val) : Elab Unit := modifyLocal fun lc => { lc with goals := lc.goals ++ gs }

/-- Remove all goals from the context and return them. -/
def takeGoals : Elab (List Val) := do
  let gs := (← getLocal).goals
  modifyLocal ({ · with goals := #[] })
  return gs.toList

/-! ### Displaying values -/

def display (v : Val) : Elab String := do v.print (← read).source
def getPretty : Elab Pretty := return ⟨← getEnv, (← read).source⟩
def pretty (v : Val) : Elab String := do (← getPretty).text v

/-- Display the type of a goal. -/
def prettyGoal (g : Val) : Elab String := do
  let some t ← g.goal? | return "|- "
  return s!"|- {← pretty t}"

/-! ### Positions -/

/-- The position of the second argument, if it is inside of the declaration at the first one. -/
def FileSpan.within? (decl : FileSpan) (pos : Option FileSpan) : Option Span := do
  let pos ← pos
  guard (pos.file == decl.file && pos.span.start ≥ decl.span.start)
  return pos.span

def FileSpan.within (decl : FileSpan) (pos : Option FileSpan) : Span := (decl.within? pos).getD decl.span

/-- The position of a value, if it was written in the current declaration. -/
def spanOf (decl : FileSpan) (v : Val) : Elab Span := return decl.within (← v.pos?)

def throwOn (decl : FileSpan) (v : Val) (msg : String) : Elab α := do throwAt (← spanOf decl v) msg

def expectAtom (decl : FileSpan) (v : Val) : Elab Atom := do
  let some x ← v.atom? | throwOn decl v "expected an atom"
  return x

end MM0
