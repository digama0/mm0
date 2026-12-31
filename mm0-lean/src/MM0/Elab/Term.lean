import MM0.Elab.Monad

/-! Elaborating expressions, and inferring the types of local variables. -/

namespace MM0

open Std (HashMap)

/-! ### Elaborating expressions -/

private def typeError (expected got : String) : String := s!"type error: expected {expected}, got {got}"

/-- A variable that was used but not declared. -/
def LocalVar.undeclared (sp : Span) : LocalVar := { dummy := true, type := .unknown sp false true {} }

/-- Insert a coercion if an expression does not have the expected sort. The position is that of the
original expression. -/
private def coerce (decl : FileSpan) (src : Val) (sort : Atom) (e : Val) (target : InferTarget) : Elab Val := do
  let pos ← src.pos?
  let env ← getEnv
  let e := pos.elim e e.respan
  let to (s : Atom) : Elab Val := do
    if s == sort then return e
    if let some c := env.coe? sort s then return c.apply pos e
    throwOn decl src (typeError s sort)
  match target with
  | .unknown => return e
  | .provable =>
    if env.sortIs sort .provable then return e
    let some s := env.coeProvable sort | throwOn decl src (typeError "provable sort" sort)
    to s
  | .reg s => to s
  | .bound _ => throwOn decl src s!"expected a variable, got {← display src}"

/-- Get the sort of an expression that has been elaborated. -/
private def inferSortAt (decl : FileSpan) (e : Val) : Elab Atom := do
  match ← e.unwrap with
  | .atom x =>
    let some v := (← getLocal).vars[x]? | throwOn decl e "variable not found"
    let some s := v.type.sort? | throwOn decl e "variable has unknown type"
    return s
  | .list (hd :: _) =>
    let t ← expectAtom decl hd
    let some t := (← getEnv).term? t | throwOn decl hd s!"term '{t}' not declared"
    return t.ret
  | _ => throwOn decl e "invalid expression"

def inferSort (sp : Span) (e : Val) : Elab Atom := do inferSortAt (← fileSpan sp) e

mutual

/-- Elaborate an expression in a declaration at the given position. There is a warning for local
definitions if the declaration is public. -/
private partial def elabTermAt (decl : FileSpan) (isPublic : Bool) (e : Val) (target : InferTarget) : Elab Val := do
  match ← e.unwrap with
  | .atom x =>
    let isVar := (← getLocal).vars.contains x
    if !isVar && ((← getEnv).term? x).isSome then application decl isPublic e e [] target
    else variableAt decl e x target
  | .list _ | .dotted .. => match ← e.list? with
    | some [e] => elabTermAt decl isPublic e target
    | some (hd :: es) => application decl isPublic e hd es target
    | _ => fallback decl e target
  | _ => fallback decl e target

private partial def variableAt (decl : FileSpan) (e : Val) (x : Atom) (target : InferTarget) : Elab Val := do
  let lc ← getLocal
  let x := if x == "_" then lc.freshVar else x
  let v ← match lc.vars[x]? with
    | some v => pure v
    | none => pure (.undeclared (← spanOf decl e))
  let markUsed := modifyLocal (·.addVar x { v with type := v.type.markUsed })
  match v.type, target with
  | .reg .., .bound _ => throwOn decl e "expected a bound variable, got regular variable"
  | .bound s _, .bound s' =>
    markUsed
    if s != s' then throwOn decl e (typeError s' s)
    return .annot? (← e.pos?) (.atom x)
  | .unknown sp mustBound dummy constraints, _ =>
    let r ← match constraints.get? target with
      | some r => pure r.val
      | none => newMVar target (some { decl with span := sp })
    let mustBound := mustBound || target matches .bound _
    let constraints := r.ref?.elim constraints (constraints.insert target)
    modifyLocal (·.addVar x { v with type := .unknown sp mustBound dummy constraints })
    return r
  | .bound s _, _ | .reg s .., _ =>
    markUsed
    coerce decl e s (.atom x) target

private partial def application (decl : FileSpan) (isPublic : Bool) (e hd : Val) (es : List Val)
    (target : InferTarget) : Elab Val := do
  let some x ← hd.atom? | throwOn decl hd "expected an atom"
  if (← getLocal).vars.contains x then throwOn decl hd s!"term '{x}' is shadowed by a local variable"
  let some t := (← getEnv).term? x | throwOn decl hd s!"term '{x}' not declared"
  let sp ← spanOf decl hd
  if isPublic && t.vis.has .local then
    report (.warning sp s!"using private definition '{x}' in a public context")
  let args ← (es.zip t.args.types).mapM fun (e, ty) => elabTermAt decl isPublic e ty.target
  if es.length != t.arity then throwAt sp s!"expected {t.arity} arguments, got {es.length}"
  coerce decl e t.ret (.list (.annot? (← hd.pos?) (.atom x) :: args)) target

private partial def fallback (decl : FileSpan) (e : Val) (target : InferTarget) : Elab Val := do
  let some f ← getGlobal "to-expr-fallback" | throwOn decl e s!"Not a valid expression: {← display e}"
  let r ← callFunction (← spanOf decl e) f [target.sort?.elim .undef .atom, e]
  coerce decl e (← inferSortAt decl r) r target

end

def elabTerm (sp : Span) (isPublic : Bool) (e : Val) (target : InferTarget) : Elab Val := do
  elabTermAt (← fileSpan sp) isPublic e target

def lookupSort (sp : Span) (msg : String) (s : Atom) : Elab Sort' := do
  let some s := (← getEnv).sorts[s]? | throwAt sp msg
  return s

/-! ### Local variables -/

/-- Add a variable, and return true if the variable already exists. -/
def pushVar (sp : Span) (x : Option Atom) (v : LocalVar) : Elab Bool := do
  let isOld := x.any (← getLocal).vars.contains
  modifyLocal fun lc => { lc with
    vars := x.elim lc.vars (lc.vars.insert · v)
    args := if v.dummy then lc.args else lc.args.push (x.elim (.anon sp v.type) (.named sp)) }
  return isOld

/-- Decide the type of an undeclared variable, or return nothing if there is an error. The result is
the position of the variable if it becomes an argument. -/
private def inferVar (canDummy : Bool) (x : Atom) (v : LocalVar) (sp : Span) (mustBound dummy : Bool)
    (cs : Constraints) : Elab (Array Diagnostic × Option LocalArg) := do
  let env ← getEnv
  let candidates := cs.sorts.map (·.1)
  let isProvable := cs.provable.isSome
  let allowed (s : Atom) := !isProvable || (env.coeProvable s).isSome
  let single : List Atom → Option Atom | [s] => some s | _ => none
  let result := match candidates with
    | [] => single (if isProvable then env.provableSorts else env.sorts.keys)
    | [s] => if allowed s then some s else none
    | ss => ss.find? fun s => allowed s && ss.all fun t => s == t || (env.coe? s t).isSome
  let some s := result |
    let names := (if isProvable then ["<provable>"] else []) ++ candidates
    return (#[.error sp s!"could not infer consistent type from \{{", ".intercalate names}}"], none)
  let pos ← fileSpan sp
  let assign (r : LispRef) (t : Atom) : Elab Unit :=
    r.set ((if s == t then none else env.coe? s t).elim (.atom x) (·.apply pos (.atom x)))
  cs.unknown.forM (assign · s)
  cs.provable.forM (assign · ((env.coeProvable s).getD s))
  cs.sorts.forM fun (t, r) => assign r t
  let isBound := canDummy && v.dummy || mustBound
  let stillDummy := isBound && canDummy && dummy
  modifyLocal (·.addVar x {
    dummy := v.dummy && stillDummy
    type := if isBound then .bound s true else .reg s [] true })
  let binder := if isBound then s!"\{{x}: {s}}" else s!"({x}: {s})"
  let warnings := if (← read).mm0Mode then
      #[.warning sp s!"(MM0 mode) inferred {binder}, type inference is not allowed in MM0 files"]
    else #[]
  return (warnings, if !stillDummy && v.dummy then some (.named sp x) else none)

/-- Decide the types of all variables, and return the errors. -/
def finalizeVars (canDummy checkUnused : Bool) : Elab (Array Diagnostic) := do
  let mut errors := #[]
  let mut args := #[]
  let unknown := (sortedEntries (← getLocal).vars).filterMap fun (x, v) => match v.type with
    | .unknown sp mustBound dummy cs => some (x, v, sp, mustBound, dummy, cs)
    | _ => none
  for (x, v, sp, mustBound, dummy, cs) in unknown.mergeSort fun a b => a.2.2.1.start ≤ b.2.2.1.start do
    let (errs, arg) ← inferVar canDummy x v sp mustBound dummy cs
    errors := errors ++ errs
    args := args ++ arg.toArray.map (x, ·)
  let newArgs := (args.toList.mergeSort (·.1 ≤ ·.1)).toArray.map (·.2)
  modifyLocal fun lc => { lc with args := newArgs ++ lc.args }
  if checkUnused && (← getOptions).unusedVars then
    let lc ← getLocal
    for arg in lc.args do
      if let .named sp x := arg then
        if !x.startsWith "_" && lc.vars[x]?.any (·.type.isUnused) then report (.warning sp "Unused variable")
  return errors

/-! ### Dependencies -/

/-- The variables that each variable of a declaration depends on. -/
structure VarDeps where
  vars : HashMap Atom Deps := ∅
  /-- The number of bound variables. -/
  bound : Nat := 0

namespace VarDeps

/-- Add a bound variable, unless there are too many. -/
def pushBound (vd : VarDeps) (x : Option Atom) : Option VarDeps :=
  if vd.bound ≥ maxBoundVars then none else some {
    vars := x.elim vd.vars (vd.vars.insert · (1 <<< vd.bound))
    bound := vd.bound + 1 }

/-- The dependencies of a set of variables. -/
def of (vd : VarDeps) (xs : List Atom) : Deps := Deps.union (xs.map (vd.vars.getD · 0))

def pushDummies (vd : VarDeps) (lc : LocalContext) : Option VarDeps :=
  (sortedEntries lc.vars).foldlM (init := vd) fun vd (x, v) =>
    if v.dummy && v.type.isBound then vd.pushBound x else some vd

/-- The free variables of an expression. -/
partial def ofExpr (vd : VarDeps) (env : Env) (e : Val) : BaseIO Deps := do
  match ← e.unwrap with
  | .atom x => return vd.of [x]
  | .list (hd :: es) =>
    let some t := (← hd.atom?).bind env.term? | return 0
    let args := t.args.types.zip (← es.mapM (vd.ofExpr env))
    let bvs := args.filterMap fun | (.bound _, ds) => some ds | _ => none
    let free := args.filterMap fun
      | (.reg _ deps, ds) => some ((Deps.select deps bvs).foldl .minus ds)
      | _ => none
    return .union (Deps.select t.deps.toNat bvs ++ free)
  | _ => return 0

end VarDeps

/-- The arguments of a declaration that is being elaborated. -/
structure Args where
  {arity bound : Nat}
  ctx : Telescope arity bound
  deps : VarDeps

namespace Args

def empty : Args := { ctx := .nil, deps := {} }
instance : Inhabited Args := ⟨empty⟩

/-- Add an argument, or return nothing if there are too many bound variables. -/
def push (args : Args) (x : Option Atom) (type : InferSort) : Option Args :=
  match type with
  | .reg s ds _ =>
    let ds := args.deps.of ds
    some { ctx := .reg args.ctx x s (.ofNat _ ds)
           deps := { args.deps with vars := x.elim args.deps.vars (args.deps.vars.insert · ds) } }
  | .bound s _ => return { ctx := .bound args.ctx x s, deps := ← args.deps.pushBound x }
  | .unknown .. => none

end Args

end MM0
