import Std.Data.HashMap
import MM0.Syntax.AST

/-! The names of the special forms and builtin functions of the lisp. -/

namespace MM0

inductive Syntax where
  | define | lambda | quote | unquote | if | begin | focus | let | letrec
  | match | matchFn | matchFns | setMergeStrategy
  deriving DecidableEq

namespace Syntax

def all : List Syntax := [
  define, lambda, quote, unquote, «if», begin, focus, «let», letrec,
  «match», matchFn, matchFns, setMergeStrategy]

def name : Syntax → Atom
  | define => "def"
  | lambda => "fn"
  | quote => "quote"
  | unquote => "unquote"
  | «if» => "if"
  | begin => "begin"
  | focus => "focus"
  | «let» => "let"
  | letrec => "letrec"
  | «match» => "match"
  | matchFn => "match-fn"
  | matchFns => "match-fn*"
  | setMergeStrategy => "set-merge-strategy"

private def table : Std.HashMap Atom Syntax := .ofList (all.map fun s => (s.name, s))

def ofName? (x : Atom) : Option Syntax := table[x]?

end Syntax

/-- The number of arguments that a function accepts. -/
inductive Arity where
  | exactly (n : Nat)
  | atLeast (n : Nat)

namespace Arity

def allows : Arity → Nat → Bool
  | exactly n, k => k == n
  | atLeast n, k => n ≤ k

def error : Arity → String
  | exactly n => s!"expected {n} argument(s)"
  | atLeast n => s!"expected at least {n} argument(s)"

/-- The number of local variables that hold the arguments, where extra arguments are in one list. -/
def vars : Arity → Nat
  | exactly n => n
  | atLeast n => n + 1

end Arity

inductive Builtin where
  | display | error | print | reportAt | begin | apply
  | add | mul | pow | max | min | sub | div | mod
  | lt | le | gt | ge | numEq | shl | shr | band | bor | bxor | bnot
  | equal | toString | stringToAtom | stringAppend | stringLen | stringNth | substr
  | stringToList | listToString | not | and | or | list | cons | head | tail | nth | map
  | isBool | isAtom | isPair | isNull | isNumber | isString | isProc | isDef | isRef
  | newRef | getRef | setRef | setWeak | copySpan | stackSpan | async
  | isAtomMap | newAtomMap | lookup | insert | insertNew | mergeMap
  | setTimeout | setStackLimit | isMVar | isGoal | newMVar | prettyPrint | newGoal | goalType
  | inferType | inferSort | getMVars | getGoals | setGoals | setCloseFn | localCtx
  | toExpr | refine | have | stat | getDecl | onDecls | addDecl | addTerm | addThm
  | getDoc | setDoc | newDummy | checkProofs | warnUnnecessaryParens | warnUnusedVars
  | setReporting | setBacktrace | refineExtraArgs | evalString | mmcInit
  deriving DecidableEq

namespace Builtin

/-- The name and arity of every builtin function. -/
private def all : List (Builtin × Atom × Arity) := [
  (display, "display", .exactly 1), (error, "error", .exactly 1), (print, "print", .exactly 1),
  (reportAt, "report-at", .exactly 3), (begin, "begin", .atLeast 0), (apply, "apply", .atLeast 2),
  (add, "+", .atLeast 0), (mul, "*", .atLeast 0), (pow, "^", .atLeast 0),
  (max, "max", .atLeast 1), (min, "min", .atLeast 1),
  (sub, "-", .atLeast 1), (div, "//", .atLeast 1), (mod, "%", .atLeast 1),
  (lt, "<", .atLeast 1), (le, "<=", .atLeast 1), (gt, ">", .atLeast 1), (ge, ">=", .atLeast 1),
  (numEq, "=", .atLeast 1), (shl, "shl", .atLeast 1), (shr, "shr", .atLeast 1),
  (band, "band", .atLeast 0), (bor, "bor", .atLeast 0), (bxor, "bxor", .atLeast 0),
  (bnot, "bnot", .atLeast 0), (equal, "==", .atLeast 1),
  (toString, "->string", .exactly 1), (stringToAtom, "string->atom", .exactly 1),
  (stringAppend, "string-append", .atLeast 0), (stringLen, "string-len", .exactly 1),
  (stringNth, "string-nth", .exactly 2), (substr, "substr", .exactly 3),
  (stringToList, "string->list", .exactly 1), (listToString, "list->string", .exactly 1),
  (not, "not", .atLeast 0), (and, "and", .atLeast 0), (or, "or", .atLeast 0),
  (list, "list", .atLeast 0), (cons, "cons", .atLeast 0), (head, "hd", .exactly 1),
  (tail, "tl", .exactly 1), (nth, "nth", .exactly 2), (map, "map", .atLeast 1),
  (isBool, "bool?", .exactly 1), (isAtom, "atom?", .exactly 1), (isPair, "pair?", .exactly 1),
  (isNull, "null?", .exactly 1), (isNumber, "number?", .exactly 1), (isString, "string?", .exactly 1),
  (isProc, "fn?", .exactly 1), (isDef, "def?", .exactly 1), (isRef, "ref?", .exactly 1),
  (newRef, "ref!", .atLeast 0), (getRef, "get!", .exactly 1), (setRef, "set!", .exactly 2),
  (setWeak, "set-weak!", .exactly 2), (copySpan, "copy-span", .exactly 2),
  (stackSpan, "stack-span", .exactly 1), (async, "async", .atLeast 1),
  (isAtomMap, "atom-map?", .exactly 1), (newAtomMap, "atom-map!", .atLeast 0),
  (lookup, "lookup", .atLeast 2), (insert, "insert!", .atLeast 2), (insertNew, "insert", .atLeast 2),
  (mergeMap, "merge-map", .atLeast 0), (setTimeout, "set-timeout", .exactly 1),
  (setStackLimit, "set-stack-limit", .exactly 1), (isMVar, "mvar?", .exactly 1),
  (isGoal, "goal?", .exactly 1), (newMVar, "mvar!", .atLeast 0), (prettyPrint, "pp", .exactly 1),
  (newGoal, "goal", .exactly 1), (goalType, "goal-type", .exactly 1),
  (inferType, "infer-type", .exactly 1), (inferSort, "infer-sort", .exactly 1),
  (getMVars, "get-mvars", .atLeast 0), (getGoals, "get-goals", .atLeast 0),
  (setGoals, "set-goals", .atLeast 0), (setCloseFn, "set-close-fn", .atLeast 0),
  (localCtx, "local-ctx", .exactly 0), (toExpr, "to-expr", .exactly 1),
  (refine, "refine", .atLeast 0), («have», "have", .atLeast 2), (stat, "stat", .exactly 0),
  (getDecl, "get-decl", .exactly 1), (onDecls, "on-decls", .exactly 1),
  (addDecl, "add-decl!", .atLeast 4), (addTerm, "add-term!", .atLeast 3),
  (addThm, "add-thm!", .atLeast 4), (getDoc, "get-doc", .atLeast 1), (setDoc, "set-doc!", .atLeast 2),
  (newDummy, "dummy!", .atLeast 1), (checkProofs, "check-proofs", .exactly 1),
  (warnUnnecessaryParens, "warn-unnecessary-parens", .exactly 1),
  (warnUnusedVars, "warn-unused-vars", .exactly 1), (setReporting, "set-reporting", .atLeast 1),
  (setBacktrace, "set-backtrace", .atLeast 1), (refineExtraArgs, "refine-extra-args", .atLeast 2),
  (evalString, "eval-string", .atLeast 0), (mmcInit, "mmc-init", .atLeast 0)]

/-- The table has every function, in order. -/
private theorem all_complete (b : Builtin) : (all[b.ctorIdx]?.map (·.1)) = some b := by
  cases b <;> rfl

private def names : Array (Atom × Arity) := (all.map (·.2)).toArray
private def table : Std.HashMap Atom Builtin := .ofList (all.map fun (b, x, _) => (x, b))

def name (b : Builtin) : Atom := (names[b.ctorIdx]?.map (·.1)).getD ""
def arity (b : Builtin) : Arity := (names[b.ctorIdx]?.map (·.2)).getD (.atLeast 0)
def ofName? (x : Atom) : Option Builtin := table[x]?
/-- The names of all built-in functions. -/
def allNames : List Atom := all.map (·.2.1)

end Builtin

end MM0
