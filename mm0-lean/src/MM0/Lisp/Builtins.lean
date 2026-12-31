import MM0.Lisp.InOut
import MM0.Mmc.Predefs
import MM0.Elab.Refine

/-! The builtin functions that do not call other functions, and how errors in lisp code are reported. -/

namespace MM0

/-! ### The call stack -/

/-- A function that is being called: the position of the call and the name of the function. -/
structure Frame where
  span : FileSpan
  name : String

structure CallStack where
  /-- The file that contains the current function. -/
  file : FileRef
  /-- The expression that is being elaborated, where errors are reported. -/
  origin : FileSpan
  /-- The active function calls, with the last one first. -/
  frames : List Frame := []
  /-- The number of calls and values that have to be remembered. -/
  depth : Nat := 0

/-- A position that a message is about. -/
structure Site where
  span : FileSpan
  /-- Should the message be displayed here, instead of where the function was called? -/
  exact : Bool := false
  /-- A description of what is at this position. -/
  name : String

namespace CallStack

variable (cx : CallStack)

def here (sp : Span) : FileSpan := ⟨cx.file, sp⟩

/-- Remember more values. -/
def deeper (n : Nat) : CallStack := { cx with depth := cx.depth + n }

/-- The context inside a function. Tail calls reuse the frame of the function that they are in. -/
def enter (isTail : Bool) (sp : Span) (name : String) (file : FileRef := cx.file) : CallStack :=
  if isTail && !cx.frames.isEmpty then { cx with file } else { cx with
    file
    frames := { span := cx.here sp, name } :: cx.frames
    depth := cx.depth + 1 }

/-- The position of the innermost function call. -/
def callSpan? : Option FileSpan := cx.frames.head?.map (·.span)

/-- The position of the outermost function call, or the given position. -/
def baseSpan (sp : Span) : FileSpan :=
  { cx.origin with span := cx.origin.within ((cx.frames.getLast?.map (·.span)).getD (cx.here sp)) }

/-- Make a message with a backtrace. -/
def message (site : Option Site) (level : ErrorLevel) (message : String) : Elab Diagnostic := do
  let (site, related) := cx.frames.foldl (init := (site, [])) fun (site, related) fr =>
    match site with
    | none => (some { fr with }, related)
    | some s =>
      let (span, other) := if s.exact then (s.span, fr.span) else (fr.span, s.span)
      (some { s with span, name := fr.name }, (other, s.name) :: related)
  return {
    level, message, span := cx.origin.within (site.map (·.span))
    related := if (← getOptions).backtrace.active level then related.reverse else [] }

def throwSite (site : Option Site) (msg : String) : Elab α := do throwE (← cx.message site .error msg)

/-- Throw an error at a position in the current function. -/
def throwAt (sp : Span) (msg : String) (exact := false) : Elab α :=
  cx.throwSite (some { span := cx.here sp, exact, name := "error occurred here" }) msg

/-- Check that the program is not in an infinite loop. -/
def heartbeat : Elab Unit := do
  if let some t ← (← read).deadline.get then
    if t < (← IO.monoNanosNow) then cx.throwSite none "timeout"
  if cx.depth ≥ (← getOptions).stackLimit then cx.throwSite none "stack overflow"

end CallStack

/-- Show the hypotheses and goals. -/
def showState : Elab String := do
  let lc ← getLocal
  let hyps ← lc.proofOrder.mapM fun (x, type) => return s!"{x}: {← pretty type}\n"
  let goals ← lc.goals.mapM fun g => do
    let some type ← g.goal? | return ""
    return s!"|- {← pretty type}\n"
  return String.join (hyps ++ goals).toList

/-! ### Calling a builtin function -/

/-- A call to a builtin function. -/
structure Call where
  stack : CallStack
  isTail : Bool
  /-- The position of the call, and of the function in it. -/
  span : Span
  fnSpan : Span
  fn : Builtin
  args : List Val

namespace Call

variable (c : Call)

def here : FileSpan := c.stack.here c.span

/-- The context inside the function, for functions that call other functions. -/
def inner : CallStack := c.stack.enter c.isTail c.span s!"({c.fn.name})"

def throw (msg : String) : Elab α := c.stack.throwSite (some { span := c.here, name := s!"({c.fn.name})" }) msg

def invalid : Elab α := c.throw "invalid arguments"

def info (msg : String) : Elab Val := do
  report (← c.stack.message (some { span := c.here, name := c.fn.name }) .info msg)
  return .undef

/-! ### Converting arguments -/

def bool (v : Val) : Elab Bool := do
  let some b ← v.bool? | c.invalid
  return b

def atom (v : Val) : Elab Atom := do
  let some x ← v.atom? | c.throw "expected an atom"
  return x

def number (v : Val) : Elab Int := do
  let some n ← v.number? | c.throw "expected a number"
  return n

def int (v : Val) : Elab Int := do
  let some n ← v.number? | c.throw s!"expected a integer, got {← display v}"
  return n

def string (v : Val) : Elab ByteArray := do
  let .string s ← v.unwrap | c.throw s!"expected a string, got {← display v}"
  return s

/-- Convert anything to a string. -/
def toBytes (v : Val) : Elab ByteArray := do
  match ← v.unwrap with
  | .string s => return s
  | .atom x => return x.toUTF8
  | v => return (← display v).toUTF8

def ref (v : Val) : Elab LispRef := do
  let some r := v.ref? | c.throw s!"not a ref-cell: {← display v}"
  return r

/-- Numbers have to fit in a machine word to be used as an index. -/
private def maxIndex : Nat := 2 ^ 63 - 1

def index (what : String) (v : Val) : Elab Nat := do
  let n ← c.int v
  if n < 0 || n > maxIndex then c.throw s!"index out of range: {what}{n}"
  return n.toNat

/-- The key of a map, which is an atom or a string. -/
def key? (v : Val) : BaseIO (Option Atom) := do
  match ← v.unwrap with
  | .atom x => return some x
  | .string s => return some (decode s)
  | _ => return none

def key (v : Val) : Elab Atom := do
  let some x ← key? v | c.throw s!"expected an atom, got {← display v}"
  return x

/-! ### Numbers -/

private def ints : Elab (List Int) := c.args.mapM c.int

/-- Combine all arguments, of which there is at least one. -/
private def fold1 (f : Int → Int → Int) : Elab Val := do
  let n :: ns ← c.ints | c.invalid
  return .number (ns.foldl f n)

private def fold (f : Int → Int → Int) (init : Int) : Elab Val := return .number ((← c.ints).foldl f init)

/-- Check that arguments are in order, stopping at the first ones that are not. -/
private def compare (r : Int → Int → Bool) : Elab Val := do
  let e :: es := c.args | return .bool true
  go (← c.int e) es
where
  go (n : Int) : List Val → Elab Val
    | [] => return .bool true
    | e :: es => do
      let m ← c.int e
      if r n m then go m es else return .bool false

/-- Shift left, or right by negative numbers. -/
private def shiftLeft (n k : Int) : Int := if k ≥ 0 then n * 2 ^ k.toNat else n >>> (-k).toNat

private def shift (direction : Int) : Elab Val := do
  let e :: es := c.args | c.invalid
  return .number <| ← es.foldlM (init := ← c.int e) fun n e => do
    let k ← c.int e
    if k.natAbs > maxIndex then c.throw "shift out of range"
    return shiftLeft n (direction * k)

/-- Exponentiation, which associates to the right. -/
private def power (es : List Val) : Elab Int := do
  match es with
  | [] => return 1
  | [e] => c.int e
  | e :: es =>
    let n ← power es
    if n < 0 || n ≥ 2 ^ 32 then c.throw "exponent out of range"
    return (← c.int e) ^ n.toNat

/-- Apply a bitwise operation to numbers in two's complement. -/
private def bitwise (op : Nat → Nat → Nat) (opSign : Bool → Bool → Bool) (m n : Int) : Int :=
  -- Work with enough bits to represent both numbers, and then restore the sign
  let k := max (Nat.log2 m.natAbs) (Nat.log2 n.natAbs) + 1
  let r := op (m % 2 ^ k).toNat (n % 2 ^ k).toNat
  if opSign (m < 0) (n < 0) then r - 2 ^ k else r

private def and : Int → Int → Int := bitwise (· &&& ·) (· && ·)
private def or : Int → Int → Int := bitwise (· ||| ·) (· || ·)
private def xor : Int → Int → Int := bitwise (· ^^^ ·) (· != ·)

/-! ### Lists and maps -/

private def split (whenEmpty : String) (v : Val) : Elab (Val × Val) := do
  if let some r ← v.uncons then return r
  if ← v.isNil then c.throw whenEmpty
  c.throw s!"expected a list, got {← display v}"

/-- Change a map that is in a mutable reference. The result is false if there is no reference. -/
partial def modifyMap (f : AtomMap → AtomMap) (v : Val) : BaseIO Bool := do
  let some r := v.ref? | return false
  let v ← r.get
  if v.ref?.isSome then return ← modifyMap f v
  let .atomMap m := v.unannot | return false
  r.set (.atomMap (f m))
  return true

private def insertInto (msg : String) (m k : Val) (v : Option Val) : Elab Val := do
  let k ← c.key k
  unless ← modifyMap (fun m => v.elim (m.erase k) (m.insert k)) m do c.throw msg
  return .undef

private def newMap : Elab Val := do
  let m ← c.args.foldlM (init := (∅ : AtomMap)) fun m e => do
    match ← e.list? with
    | some [k] => return m.erase (← c.key k)
    | some [k, v] => return m.insert (← c.key k) v
    | _ => c.invalid
  return (← newRef (.atomMap m)).val

/-! ### Documentation -/

/-- Something that can have documentation. -/
private structure Documented where
  /-- The kinds of declarations that this can be, where `_` is anything. -/
  kinds : List Atom
  doc : Option String
  set : Option String → Env → Env

private def docKinds : List Atom := ["_", "lisp", "term", "def", "axiom", "theorem", "sort"]

/-- The things that have a given name. -/
private def documented (env : Env) (x : Atom) : List Documented := List.filterMap id [
  env.lisp[x]?.map fun d => {
    kinds := ["_", "lisp"], doc := d.doc
    set := fun doc env => { env with lisp := env.lisp.modify x ({ · with doc }) } },
  env.decls[x]?.map fun d => {
    kinds := ["_", "term", "def", "axiom", "theorem"], doc := d.doc
    set := fun doc env => { env with decls := env.decls.modify x (·.withDoc doc) } },
  env.sorts[x]?.map fun s => {
    kinds := ["_", "sort"], doc := s.doc
    set := fun doc env => { env with sorts := env.sorts.modify x ({ · with doc }) } }]

private def getDoc : Elab Val := do
  let (kind, x) ← match c.args with
    | [x] => pure ("_", ← c.atom x)
    | [k, x] => pure (← c.atom k, ← c.atom x)
    | _ => c.invalid
  unless docKinds.contains kind do c.invalid
  let docs := (documented (← getEnv) x).filterMap fun d => if d.kinds.contains kind then d.doc else none
  return docs.head?.elim .undef fun doc => .string doc.toUTF8

private def setDoc : Elab Val := do
  let (kind, x, v) ← match c.args with
    | [x, v] => pure ("_", x, v)
    | [k, x, v] => pure (← c.atom k, x, v)
    | _ => c.invalid
  let x ← c.atom x
  let doc ← if ← v.isDef then some <$> decode <$> c.string v else pure none
  unless docKinds.contains kind do c.invalid
  let some d := (documented (← getEnv) x).find? (·.kinds.contains kind)
    | c.throw s!"could not find declaration named {x} in namespace {kind}"
  modifyEnv (d.set doc)
  return .undef

/-! ### Other functions -/

private def reportAt (level pos msg : Val) : Elab Val := do
  let level ← match ← level.atom? with
    | some "error" => pure .error
    | some "warn" => pure .warning
    | some "info" => pure .info
    | _ => c.throw "expected 'error, 'warn, or 'info"
  let some span ← pos.pos? | c.throw "expected a span"
  if span.file == c.stack.file then
    let message := decode (← c.string msg)
    report <| ← if (← pos.bool?) == some true then
        c.stack.message (some { span, exact := true, name := "(report-at)" }) level message
      else pure { level, span := span.span, message }
  return .undef

/-- Which kinds of messages are changed by `set-reporting` and `set-backtrace`. -/
private def reportMode : Elab (ReportMode → ReportMode) := do
  match c.args with
  | [b] =>
    let b ← c.bool b
    return fun _ => ⟨b, b, b⟩
  | level :: b :: _ =>
    let b ← c.bool b
    match ← c.atom level with
    | "error" => return ({ · with error := b })
    | "warn" => return ({ · with warning := b })
    | "info" => return ({ · with info := b })
    | s => c.throw s!"unknown error level '{s}'"
  | [] => c.invalid

private def setOptions (f : Options → Options) : Elab Val := do modifyOptions f; return .undef

private def newDummy : Elab Val := do
  let (x, s) ← match c.args with
    | [s] => pure ((← getLocal).freshVar, s)
    | [x, s] => pure (← c.atom x, s)
    | _ => c.throw "expected 1 or 2 arguments"
  let some s := (← s.atom?).filter (← getEnv).sorts.contains | c.throw "expected a sort"
  modifyLocal (·.addVar x { dummy := true, type := .bound s false })
  return .atom x

private def newMVar : Elab Val := do
  let target ← match c.args with
    | [] => pure .unknown
    | [s, b] =>
      let s ← c.atom s
      let some b ← b.bool? | c.throw "expected a bool"
      pure (if b then .bound s else .reg s)
    | _ => c.invalid
  MM0.newMVar target (some c.here)

private def mmcInit : Elab Val := do
  if c.args.length > 1 then c.throw "too many arguments"
  if let some msg := Mmc.missingPredef? (← getEnv) then c.throw msg
  for m in c.args do
    let .atomMap m' ← m.unwrap | c.throw s!"not an atom map: {← display m}"
    let undeclared := Mmc.undeclaredPredefs m'
    unless undeclared.isEmpty do c.throw s!"undeclared predefs: {", ".intercalate undeclared}"
  return .proc (.mmcCompiler (← IO.mkRef default))

/-- Use the position of the error of the current function instead of the one that was thrown. -/
private def rethrow (m : Elab α) : Elab α := do
  match ← tryE m with
  | .ok a => return a
  | .error e => c.throw e.message

/-- Run a function that does not call other functions. -/
def runSimple : Elab Val := do
  let test (v : Val) (p : Val → Bool) : Elab Val := return .bool (p (← v.unwrap))
  match c.fn, c.args with
  | .display, [s] => c.info (decode (← c.string s))
  | .error, [s] => c.throw (decode (← c.string s))
  | .print, [v] => c.info (← MM0.display v)
  | .reportAt, [level, pos, msg] => c.reportAt level pos msg
  | .begin, es => return es.getLastD .undef
  -- Numbers
  | .add, _ => c.fold (· + ·) 0
  | .mul, _ => c.fold (· * ·) 1
  | .pow, es => return .number (← c.power es)
  | .max, _ => c.fold1 max
  | .min, _ => c.fold1 min
  | .sub, [e] => return .number (-(← c.int e))
  | .sub, _ => c.fold1 (· - ·)
  | .div, _ => c.fold1 Int.tdiv
  | .mod, _ => c.fold1 Int.tmod
  | .lt, _ => c.compare (· < ·)
  | .le, _ => c.compare (· ≤ ·)
  | .gt, _ => c.compare (· > ·)
  | .ge, _ => c.compare (· ≥ ·)
  | .numEq, _ => c.compare (· == ·)
  | .shl, _ => c.shift 1
  | .shr, _ => c.shift (-1)
  | .band, _ => c.fold and (-1)
  | .bor, _ => c.fold or 0
  | .bxor, _ => c.fold xor 0
  | .bnot, _ => return .number ((← c.ints).foldl and (-1)).not
  -- Strings
  | .toString, [e] => return .string (← toBytes e)
  | .stringToAtom, [e] => return .atom (decode (← c.string e))
  | .stringAppend, es => return .string ((← es.mapM toBytes).foldl (· ++ ·) .empty)
  | .stringLen, [e] => return .number (← c.string e).size
  | .stringNth, [i, e] =>
    let i ← c.index "" i
    let s ← c.string e
    if h : i < s.size then return .number s[i].toNat
    else c.throw s!"index out of range: index {i}, length {s.size}"
  | .substr, [i, j, e] =>
    let i ← c.index "start " i
    let j ← c.index "end " j
    if i > j then c.throw s!"start {i} > end {j}"
    let s ← c.string e
    if j > s.size then c.throw s!"index out of range: end {j}, length {s.size}"
    return .string (s.extract i j)
  | .stringToList, [e] => return .list ((← c.string e).toList.map fun b => .number b.toNat)
  | .listToString, [e] =>
    let (es, r) ← e.elements
    let bytes ← es.mapM fun e => do
      let n ← c.int e
      if n < 0 || n > 255 then c.throw s!"character out of range: {n}"
      return n.toNat.toUInt8
    unless ← r.isNil do c.throw s!"list->string: not a list: {← MM0.display e}"
    return .string ⟨bytes.toArray⟩
  -- Booleans and lists
  | .equal, e :: es => return .bool (← es.allM (e.equal ·))
  | .not, es => return .bool !(← es.anyM (·.truthy))
  | .and, es => return .bool (← es.allM (·.truthy))
  | .or, es => return .bool (← es.anyM (·.truthy))
  | .list, es => return .list es
  | .cons, es =>
    let some r := es.getLast? | return .list []
    match es.dropLast with
    | [] => return r
    | es => return if ← r.isNil then .list es else .dottedList es r
  | .head, [e] => return (← c.split "evaluating 'hd ()'" e).1
  | .tail, [e] => return (← c.split "evaluating 'tl ()'" e).2
  | .nth, [i, e] =>
    let i ← c.number i
    let (es, r) ← e.elements
    if i ≥ 0 then if let some e := es[i.toNat]? then return e
    unless ← r.isNil do c.throw s!"expected a list, got {← MM0.display r}"
    return .undef
  -- Types
  | .isBool, [e] => test e fun | .bool _ => true | _ => false
  | .isAtom, [e] => test e fun | .atom _ => true | _ => false
  | .isNumber, [e] => test e fun | .number _ => true | _ => false
  | .isString, [e] => test e fun | .string _ => true | _ => false
  | .isAtomMap, [e] => test e fun | .atomMap _ => true | _ => false
  | .isPair, [e] => return .bool (← e.uncons).isSome
  | .isNull, [e] => return .bool (← e.isNil)
  | .isProc, [e] => return .bool (← e.isProc)
  | .isDef, [e] => return .bool (← e.isDef)
  | .isRef, [e] => return .bool e.ref?.isSome
  | .isMVar, [e] => return .bool (← e.isMVar)
  | .isGoal, [e] => return .bool (← e.isGoal)
  -- References and maps
  | .newRef, es => return (← MM0.newRef (es.headD .undef)).val
  | .getRef, [r] => (← c.ref r).get
  | .setRef, [r, v] => (← c.ref r).set v; return .undef
  | .setWeak, [r, v] => (← c.ref r).set v; return v
  | .copySpan, [from_, e] => return (← from_.pos?).elim e e.respan
  | .stackSpan, [i] =>
    let i ← c.number i
    let frame := if i < 0 then none else c.stack.frames[i.toNat]?
    return frame.elim .undef fun fr => .annot fr.span .undef
  | .newAtomMap, _ => c.newMap
  | .insert, m :: k :: rest => c.insertInto "expected a mutable map" m k rest.head?
  | .insertNew, m :: k :: rest =>
    if let (.atomMap _, none) := (← m.unwrap, m.ref?) then discard (c.key k); return .undef
    c.insertInto "expected a map" m k rest.head?
  -- Tactics
  | .newMVar, _ => c.newMVar
  | .prettyPrint, [e] => return .string (← pretty e).toUTF8
  | .newGoal, [e] => return .annot c.here (.goal e)
  | .goalType, [e] =>
    let some type ← e.goal? | c.throw "expected a goal"
    return type
  | .inferType, [e] => c.rethrow (MM0.inferType c.span e)
  | .inferSort, [e] => return (← c.rethrow (inferTarget c.span e)).sort?.elim .undef .atom
  | .getMVars, _ => return .list ((← getLocal).mvars.iter.map LispRef.val).toList
  | .getGoals, _ => return .list (← getLocal).goals.toList
  | .setGoals, gs => MM0.setGoals gs; return .undef
  | .setCloseFn, es =>
    let closer := es.headD .undef
    unless (← closer.isProc) || !(← closer.isDef) do c.throw "expected a procedure"
    modifyLocal ({ · with closer })
    return .undef
  | .localCtx, _ => return .list ((← getLocal).proofOrder.iter.map fun (x, _) => .atom x).toList
  | .stat, _ => c.info (← showState)
  | .refineExtraArgs, _ :: e :: es => if es.isEmpty then return e else c.throw "too many arguments"
  | .newDummy, _ => c.newDummy
  -- Declarations
  | .getDecl, [x] =>
    let x ← c.atom x
    return (← getEnv).declToLisp x
  | .getDoc, _ => c.getDoc
  | .setDoc, _ => c.setDoc
  | .evalString, es => return .string (← InOut.evalString c.here es)
  | .mmcInit, _ => c.mmcInit
  -- Options
  | .setTimeout, [e] =>
    let n ← c.number e
    let timeout := if n > 0 && n < 2 ^ 64 then some (n.toNat * 1000000) else none
    modifyOptions ({ · with timeout })
    resetTimeout
    return .undef
  | .setStackLimit, [e] =>
    let n ← c.number e
    setOptions ({ · with stackLimit := if n < 0 then maxIndex else min n.toNat maxIndex })
  | .setReporting, _ => let f ← c.reportMode; setOptions fun o => { o with reporting := f o.reporting }
  | .setBacktrace, _ => let f ← c.reportMode; setOptions fun o => { o with backtrace := f o.backtrace }
  | .checkProofs, [b] => let b ← c.bool b; setOptions ({ · with checkProofs := b })
  | .warnUnnecessaryParens, [b] => let b ← c.bool b; setOptions ({ · with checkParens := b })
  | .warnUnusedVars, [b] => let b ← c.bool b; setOptions ({ · with unusedVars := b })
  | b, _ => c.throw b.arity.error

end Call

end MM0
