import MM0.Elab.Term

/-! The proof elaborator, which is used by the `refine` function.

It is a state machine, because it can be suspended to call lisp functions. -/

namespace MM0

/-! ### The states of the elaborator -/

/-- Which arguments of a theorem are given explicitly. -/
inductive InferMode where
  | regular | explicit | boundOnly

def InferMode.isExplicit : InferMode → VarType → Bool
  | explicit, _ | boundOnly, .bound _ => true
  | _, _ => false

namespace Refine

private inductive Expr where
  /-- An application, with the positions of the expression and of the head. -/
  | app (span headSpan : Span) (mode : InferMode) (head : Atom) (args : List Val)
  | typed (type e : Val)
  | verbatim (e : Val)
  | proc

/-- A term or theorem that is being applied to arguments. -/
structure Application (α : Type) where
  span : Span
  headSpan : Span
  target : α
  /-- The arguments that have not been elaborated yet. -/
  rest : List Val
  /-- The head, and the arguments that have been elaborated. -/
  done : Array Val

namespace Application

def push (app : Application α) (e : Val) : Application α := { app with done := app.done.push e }
def result (app : Application α) : Val := .list app.done.toList

end Application

/-- What to do with the result of the current task. -/
inductive Task where
  | assignGoal (g : Val) (goals proofs : List Val)
  /-- Add goals after the ones that are created before this task. -/
  | deferGoals (goals : List Val)
  /-- The result is a proof of something else, and is converted to a proof of the target. -/
  | convert (target : Val) (conv : Option Val)
  | coerceTo (target : Val)
  /-- The result is a type that should be equal to the target, and the type of the proof. -/
  | typedAt (span : Span) (target p : Val)
  | proofOf (p : Val)
  | termArg (types : List VarType) (ret : Atom) (app : Application InferTarget)
  | theoremArg (mode : InferMode) (types : List VarType) (t : Thm) (app : Application Val)
  | hypArg (hyps : List Val) (conv : Option (Option Val)) (app : Application Val)

inductive State where
  /-- Prove goals with proofs in order. -/
  | goals (goals proofs : List Val)
  | proof (target p : Val)
  | expr (target : InferTarget) (e : Val)
  | termArgs (types : List VarType) (ret : Atom) (app : Application InferTarget)
  | theoremArgs (mode : InferMode) (types : List VarType) (t : Thm) (app : Application Val)
  /-- The remaining hypotheses, and the conversion to the target unless there are too many arguments. -/
  | hypArgs (hyps : List Val) (conv : Option (Option Val)) (app : Application Val)
  | return (e : Val)

/-- What to do after a step. -/
inductive Step where
  | continue (stack : List Task) (state : State)
  | done (e : Val)
  /-- Call `refine-extra-args` with a target, a proof, and extra arguments. -/
  | extraArgs (target p : Val) (args : List Val) (stack : List Task)
  /-- Call a procedure to prove a target. -/
  | callProc (target f : Val) (stack : List Task)
  deriving Inhabited

private def parse (decl : FileSpan) (e : Val) : Elab Expr := do
  let syntaxError := throwOn decl e "refine: syntax error"
  match ← e.unwrap with
  | .atom x => let sp ← spanOf decl e; return .app sp sp .regular x []
  | .proc _ => return .proc
  | .list [] => let sp ← spanOf decl e; return .app sp sp .regular "_" []
  | .list _ | .dotted .. =>
    let sp ← spanOf decl e
    let (hd :: es, _) ← e.elements | syntaxError
    let some x ← hd.atom? | throwOn decl hd "refine: expected an atom"
    let app (mode : InferMode) (t : Val) (es : List Val) : Elab Expr := do
      let some x ← t.atom? | throwOn decl t "refine: expected an atom"
      -- The position of the whole expression is used if the head has no position
      return .app sp ((decl.within? (← t.pos?)).getD sp) mode x es
    match x, es with
    | "!", t :: es => app .explicit t es
    | "!!", t :: es => app .boundOnly t es
    | "!", [] | "!!", [] => throwOn decl hd s!"{x}: expected at least one argument"
    | ":verb", [p] => return .verbatim p
    | ":verb", _ => throwOn decl hd "verb: expected one argument"
    | ":", [p, type] => return .typed type p
    | ":", _ => throwOn decl hd "':' expected two arguments"
    | _, _ => app .regular hd es
  | _ => syntaxError

end Refine

/-! ### Types -/

/-- The sort of an expression, and whether it is a bound variable. -/
def inferTarget (sp : Span) (e : Val) : Elab InferTarget := do
  let decl ← fileSpan sp
  match ← e.unwrap with
  | .atom x =>
    let some v := (← getLocal).vars[x]? | throwOn decl e s!"unknown variable '{x}'"
    return match v.type with
      | .bound s _ => .bound s
      | .reg s .. => .reg s
      | .unknown .. => .unknown
  | .mvar _ target => return target
  | .list _ | .dotted .. =>
    let some (hd, _) ← e.uncons | throwOn decl e "not a term"
    let x ← expectAtom decl hd
    let some t := (← getEnv).term? x | throwOn decl hd s!"unknown term '{x}'"
    return .reg t.ret
  | _ => throwOn decl e s!"not a proof: {← display e}"

/-- The statement that is proved by a proof. -/
def inferType (sp : Span) (e : Val) : Elab Val := do
  let decl ← fileSpan sp
  match ← e.unwrap with
  | .atom h =>
    let some (type, _) := (← getLocal).proofs[h]? | throwOn decl e s!"unknown hypothesis '{h}'"
    return type
  | .goal type => return type
  | .list _ | .dotted .. =>
    let (hd :: es, _) ← e.elements | throwOn decl e "not a proof"
    let x ← expectAtom decl hd
    if x == ":conv" then
      let type :: _ := es | throwOn decl e "bad :conv"
      return type
    let some t := (← getEnv).thm? x | throwOn decl hd s!"unknown theorem '{x}'"
    if es.length < t.arity then throwOn decl e "not enough arguments"
    return (t.instantiate (argVector _ es)).2
  | _ => throwOn decl e s!"not a proof: {← display e}"

/-! ### Unification -/

namespace Unify

/-- The proof that two expressions are equal, or nothing if they are identical. -/
abbrev Conv := Option Val

private inductive Assignment where
  | notMVar | assigned | cyclic | notBound

/-- Get the reference that contains a metavariable. -/
private partial def mvar? (v : Val) : BaseIO (Option (LispRef × InferTarget)) := do
  let some r := v.ref? | return none
  let v ← r.get
  if let .mvar _ target := v.unannot then return some (r, target) else mvar? v

private partial def occurs (r : LispRef) : Val → BaseIO Bool
  | .annot _ e => occurs r e
  | .ref id cell => do
    if r.id == id then return true
    occurs r (← cell.get)
  | .list es => es.anyM (occurs r)
  | .dotted es e => do return (← es.anyM (occurs r)) && (← occurs r e)
  | _ => return false

/-- Assign the first expression to be the second, if it is a metavariable. -/
private def assign (m e : Val) : Elab Assignment := do
  let some (r, target) ← mvar? m | return .notMVar
  let other := (← mvar? e).map (·.1)
  if other == some r then return .assigned
  let e := other.elim e LispRef.val
  if ← occurs r e then return .cyclic
  if let .bound _ := target then
    let ok ← match ← e.unwrap with
      | .atom x => pure ((← getLocal).vars[x]?.any (·.type.isBound))
      | .mvar _ (.bound _) => pure true
      | _ => pure false
    unless ok do return .notBound
  if (← e.pos?).isSome then r.set e else r.set (.annot? (← (← r.get).pos?) e)
  return .assigned

/-- The first element of a term, and the name of the term. -/
private def headAtom? (e : Val) : BaseIO (Option (Val × Atom)) := do
  let some (hd, _) ← e.uncons | return none
  return (← hd.atom?).map (hd, ·)

mutual

/-- Unify two expressions, where the error includes the expressions. -/
private partial def unify (e1 e2 : Val) : Elab (Except String Conv) := do
  match ← core e1 e2 with
  | .ok c => return .ok c
  | .error msg => return .error s!"{← (← getPretty).unifyError e1 e2}\n{msg}"

private partial def core (e1 e2 : Val) : Elab (Except String Conv) := do
  if e1.address == e2.address then return .ok none
  if let (some r, some s) := (e1.ref?, e2.ref?) then if r == s then return .ok none
  let cyclic := .error "occurs-check failed, can't build infinite assignment"
  let r1 ← assign e1 e2
  match r1 with
  | .assigned => return .ok none
  | .cyclic => return cyclic
  | _ => match r1, ← assign e2 e1 with
    | _, .assigned => return .ok none
    | _, .cyclic => return cyclic
    | .notBound, _ => return .error s!"type error: expected bound var, got {← display e2}"
    | _, .notBound => return .error s!"type error: expected bound var, got {← display e1}"
    | _, _ => match ← e1.unwrap, ← e2.unwrap with
      | .atom x, .atom y =>
        return if x == y then .ok none else .error s!"variables do not match: {x} != {y}"
      | .atom _, _ | _, .atom _ => return .error s!"variable vs term: {← display e1} != {← display e2}"
      | _, _ => terms e1 e2

private partial def terms (e1 e2 : Val) : Elab (Except String Conv) := do
  let bad (e : Val) : Elab (Except String Conv) := return .error s!"bad term: {← display e}"
  let some (hd, t1) ← headAtom? e1 | bad e1
  let some (_, t2) ← headAtom? e2 | bad e2
  let es1 := (← e1.elements).1.tail
  let es2 := (← e2.elements).1.tail
  if t1 == t2 then
    if es1.length != es2.length then
      -- The arguments are still unified, and the first error is the one that is returned
      for (x, y) in es1.iter.zip es2.iter do if let .error e ← core x y then return .error e
      return .error s!"bad terms: {← display e1}, {← display e2}"
    let mut cs := #[]
    for (x, y) in es1.iter.zip es2.iter do
      match ← core x y with
      | .ok c => cs := cs.push (x, c)
      | .error e => return .error e
    return .ok <| if cs.any (·.2.isSome) then some (.list (hd :: (cs.iter.map fun (x, c) => c.getD x).toList)) else none
  let env ← getEnv
  let some d1 := env.term? t1 | bad e1
  let some d2 := env.term? t2 | bad e2
  let msg := s!"terms do not match: {t1} != {t2}"
  let r ← if d2.isDef && (d1.index < d2.index || !d1.isDef) then
      pure ((← unfold d2 es2 e2 e1).map (·.map fun c => .list [.atom ":sym", c]))
    else if d1.isDef then unfold d1 es1 e1 e2
    else return .error msg
  return r.mapError fun e => s!"{msg}\n{e}"

/-- Unfold a definition, and unify the result with the other expression. -/
private partial def unfold (d : Term) (es : List Val) (e other : Val) : Elab (Except String Conv) := do
  let .def _ (some v) := d.kind | return .error s!"not a definition: {d.name}"
  if es.length < d.arity then return .error s!"bad term: {← display e}"
  let v ← v.unfold (argVector _ es) fun s => newMVar (.bound s) none
  match ← unify v other with
  | .error e => return .error e
  | .ok c => return .ok (some (.list [.atom ":unfold", .atom d.name, .list (es.take d.arity), c.getD v]))

end

/-- Convert a proof to a proof of the target. -/
def Conv.apply (c : Conv) (target p : Val) : Val :=
  c.elim p fun c => .list [.atom ":conv", target, c, p]

end Unify

open Unify (Conv)

/-- Unify two expressions. If this is not possible then the error is reported. -/
def unify (sp : Span) (e1 e2 : Val) : Elab Conv := do
  match ← Unify.unify e1 e2 with
  | .ok c => return c
  | .error msg => report (.error sp msg); return some (.atom ":sorry")

/-- Convert a proof of a type to a proof of the target, if necessary. -/
private def coerceProof (sp : Span) (target type p : Val) : Elab Val :=
  return (← unify sp target type).apply target p

private def coerceTerm (sp : Span) (target : InferTarget) (s : Atom) (isBound : Bool) (e : Val) : Elab Val := do
  let env ← getEnv
  let to (t : Atom) : Elab Val := do
    if s == t then return e
    if let some c := env.coe? s t then return c.apply (← fileSpan sp) e
    throwAt sp s!"type error: expected {t}, got {s}"
  match target with
  | .unknown => return e
  | .provable =>
    if env.sortIs s .provable then return e
    let some t := env.coeProvable s | throwAt sp s!"type error: expected provable, got {s}"
    to t
  | .bound t => if isBound then to t else throwAt sp "type error: expected bound var, got regular"
  | .reg t => to t

private def newGoal (sp : Span) (type : Val) : Elab Val := do
  let g := (← newRef (.annot (← fileSpan sp) (.goal type))).val
  addGoals [g]
  return g

/-! ### The main loop -/

namespace Refine

private def newArg (type : VarType) (app : Application α) : Elab Val := do
  newMVar type.target (some (← fileSpan app.headSpan))

private def stepProof (decl : FileSpan) (stack : List Task) (target p : Val) : Elab Step := do
  match ← parse decl p with
  | .app sp _ _ "?" _ => return .continue stack (.return (← newRef (.annot (← fileSpan sp) (.goal target))).val)
  | .app sp _ _ "_" [] => return .continue stack (.return (← newGoal sp target))
  | .app sp headSpan _ "_" es =>
    let type ← newMVar .unknown (some (← fileSpan headSpan))
    return .extraArgs target (← newGoal sp type) es stack
  | .app sp headSpan mode x es =>
    let hd := .annot (← fileSpan headSpan) (.atom x)
    if let some (type, _) := (← getLocal).proofs[x]? then
      if es.isEmpty then return .continue stack (.return (← coerceProof sp target type hd))
      return .extraArgs target hd es stack
    let some t := (← getEnv).thm? x | throwAt headSpan s!"unknown theorem/hypothesis '{x}'"
    return .continue stack <|
        .theoremArgs mode t.args.types t { span := sp, headSpan, target, rest := es, done := #[hd] }
  | .typed type p' =>
    return .continue (.typedAt (← spanOf decl p) target p' :: stack) (.expr .unknown type)
  | .verbatim p =>
    return .continue stack (.return (← coerceProof decl.span target (← inferType decl.span p) p))
  | .proc => return .callProc target p stack

private def stepExpr (decl : FileSpan) (stack : List Task) (target : InferTarget) (e : Val) : Elab Step := do
  match ← tryE (parse decl e) with
  | .ok (.app _ headSpan _ "_" _) =>
    return .continue stack (.return (← newMVar target (some (← fileSpan headSpan))))
  | .ok (.app sp headSpan _ x es) =>
    if let (some v, []) := ((← getLocal).vars[x]?, es) then
      let some s := v.type.sort? | throwAt sp s!"variable '{x}' has unknown type"
      return .continue stack (.return (← coerceTerm sp target s v.type.isBound (.atom x)))
    if let (some t, false) := ((← getEnv).term? x, target matches .bound _) then
      return .continue stack <|
        .termArgs t.args.types t.ret { span := sp, headSpan, target, rest := es, done := #[.atom x] }
    let (some s, []) := (target.sort?, es) | throwAt sp s!"unknown term '{x}'"
    discard <| lookupSort sp "bad sort" s
    modifyLocal (·.addVar x { dummy := true, type := .bound s true })
    return .continue stack (.return (.atom x))
  | .ok (.typed type e) =>
    let some s := (← type.atom?).filter (← getEnv).sorts.contains | throwAt decl.span "expected a sort"
    return .continue stack (.expr (if target matches .bound _ then .bound s else .reg s) e)
  | .ok (.verbatim e) => return .continue stack (.return e)
  | .ok .proc => return .continue stack (.return e)
  | .error err =>
    let some f ← getGlobal "to-expr-fallback" | throwE err
    match ← tryE (callFunction decl.span f [target.sort?.elim .undef .atom, e]) with
    | .ok e => return .continue stack (.return e)
    | .error _ => throwE err

/-- Continue with the task that was waiting for a result. -/
private def resume (decl : FileSpan) (stack : List Task) (e : Val) : Task → Elab Step
  | .deferGoals gs => do addGoals gs; return .continue stack (.return e)
  | .assignGoal g gs ps => do g.ref?.forM (·.set e); return .continue stack (.goals gs ps)
  | .convert target c => return .continue stack (.return (Conv.apply c target e))
  | .coerceTo target => do
    let sp ← spanOf decl e
    return .continue stack (.return (← coerceProof sp target (← inferType sp e) e))
  | .typedAt sp target p => do
    let c ← unify sp target e
    return .continue (.convert target c :: stack) (.proof e p)
  | .proofOf p => return .continue stack (.proof e p)
  | .termArg tys ret app => return .continue stack (.termArgs tys ret (app.push e))
  | .theoremArg mode tys t app => return .continue stack (.theoremArgs mode tys t (app.push e))
  | .hypArg hyps c app => return .continue stack (.hypArgs hyps c (app.push e))

private def step (decl : FileSpan) (stack : List Task) : State → Elab Step
  | .goals gs [] => do addGoals gs; return .continue stack (.return .undef)
  | .goals [] _ => return .continue stack (.return .undef)
  | .goals (g :: gs) (p :: ps) => do
    let some target ← g.goal? | return .continue stack (.goals gs (p :: ps))
    return .continue (.assignGoal g gs ps :: stack) (.proof target p)
  | .proof target p => stepProof decl stack target p
  | .expr target e => stepExpr decl stack target e
  | .termArgs (ty :: tys) ret app => do
    if let e :: es := app.rest then
      return .continue (.termArg tys ret { app with rest := es } :: stack) (.expr ty.target e)
    return .continue stack (.termArgs tys ret (app.push (← newArg ty app)))
  | .termArgs [] ret app =>
    return .continue stack (.return (← coerceTerm decl.span app.target ret false app.result))
  | .theoremArgs mode (ty :: tys) t app => do
    if mode.isExplicit ty then
      if let e :: es := app.rest then
        return .continue (.theoremArg mode tys t { app with rest := es } :: stack) (.expr ty.target e)
    return .continue stack (.theoremArgs mode tys t (app.push (← newArg ty app)))
  | .theoremArgs _ [] t app => do
    let (hyps, ret) := t.instantiate (argVector _ app.done.toList.tail)
    let c ← if app.rest.length ≤ hyps.length then some <$> unify app.headSpan app.target ret else pure none
    return .continue stack (.hypArgs hyps c app)
  | .hypArgs (h :: hs) c app => do
    if let p :: ps := app.rest then
      return .continue (.hypArg hs c { app with rest := ps } :: stack) (.proof h p)
    return .continue stack (.hypArgs hs c (app.push (← newGoal app.span h)))
  | .hypArgs [] (some c) app => return .continue stack (.return (Conv.apply c app.target app.result))
  | .hypArgs [] none app => return .extraArgs app.target app.result app.rest stack
  | .return e => match stack with
    | [] => return .done e
    | task :: stack => resume decl stack e task

/-- Run until the proof is finished, or a lisp function has to be called. -/
partial def run (decl : FileSpan) (stack : List Task) (state : State) : Elab Step := do
  match ← step decl stack state with
  | .continue stack state => run decl stack state
  | result => return result

end Refine

end MM0
