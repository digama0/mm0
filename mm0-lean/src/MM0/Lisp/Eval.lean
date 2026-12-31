import MM0.Mmc.Compiler
import MM0.Elab.AddDecl
import MM0.Lisp.Builtins

/-! Running lisp code.

Code in tail position is not evaluated by a recursive call. It is returned to a loop instead, so that
tail recursive lisp functions run in constant space. -/

namespace MM0

/-- The result of doing one step of a computation. -/
private inductive Next where
  | done (v : Val)
  | eval {n : Nat} (cx : CallStack) (env : Locals n) (e : Ir n)

namespace Item

private def isEval : Item n m → Bool
  | eval _ => true
  | _ => false

private def _root_.MM0.Items.allEval : Items n m → Bool
  | .nil => true
  | .cons i is => i.isEval && is.allEval

end Item

namespace Eval

/-- Does a function expression refer to a builtin function? Its value does not have to be remembered. -/
private def isBuiltin : Ir n → Bool
  | .const v => match v.unannot with | .proc (.builtin _) => true | _ => false
  | _ => false

/-- The result of matching a pattern. The variables are always bound, but only have the right values if
the pattern matches. -/
private abbrev Matched (k : Nat) := Bool × Locals k

private def Matched.assoc (r : Matched (a + j + k)) : Matched (a + (j + k)) := Nat.add_assoc a j k ▸ r

private def failed (vars : Locals a) (k : Nat) : Matched (a + k) := (false, vars.pad k)

/-- Add the variables of a pattern to a scope. -/
private def bindVars (env : Locals n) (vars : Locals (0 + k)) : Locals (n + k) :=
  env.append (Nat.zero_add k ▸ vars)

mutual

private partial def run : Next → Elab Val
  | .done v => return v
  | .eval cx env e => do run (← step cx env e)

private partial def eval (cx : CallStack) (env : Locals n) (e : Ir n) : Elab Val := do run (← step cx env e)

private partial def step (cx : CallStack) (env : Locals n) : Ir n → Elab Next
  | .const v => return .done v
  | .var i => return .done (env.get i)
  | .global sp x => do
    if let some v ← getGlobal x then return .done v
    let some b := Builtin.ofName? x | cx.throwAt sp s!"Reference to unbound variable '{x}'"
    return .done (.proc (.builtin b))
  | .list sp is => return .done (.annot (cx.here sp) (.list (← values cx env is)))
  | .dotted is r => do
    let vs ← values cx env is
    return .done (.dottedList vs (← eval (cx.deeper vs.length) env r))
  | .app isTail sp fnSpan f is => do
    let f' ← eval cx env f
    let args ← values (if isBuiltin f then cx else cx.deeper 1) env is
    apply cx isTail sp fnSpan f' args
  | .ite c t f => return .eval cx env (if ← (← eval cx env c).truthy then t else f)
  | .lambda info body => return .done (.proc (.closure (← newId) info env body))
  | .match isTail sp e bs => do branches cx isTail env sp (← eval cx env e) bs
  | .seq is e => return .eval cx (← items cx env #[] is).1 e
  | .focus sp is => return .done (← focus cx env sp is)
  | .setMergeStrategy sp x e => do
    unless (← getEnv).lisp.contains x do
      cx.throwAt sp s!"unknown definition '{x}', cannot set merge strategy"
    let merge ← (← eval cx env e).mergeStrategy
    modifyEnv fun env => { env with lisp := env.lisp.modify x ({ · with merge }) }
    return .done .undef
  | .globalDef full sp x doc e => do
    globalDef cx full sp x doc (← eval cx env e)
    return .done .undef
  | .refine e => do
    refineGoals cx (← eval cx env e)
    return .done .undef

-- ### Sequences

/-- Evaluate an item. The result is the new scope, and the value if it is an expression. -/
private partial def item (cx : CallStack) (env : Locals n) : Item n m → Elab (Locals m × Option Val)
  | .eval e => return (env, ← eval cx env e)
  | .effect e => do discard <| eval cx env e; return (env, none)
  | .def e => return (.cons (← eval cx env e) env, none)
  | .defRef => return (.cons (← newRef .undef).val env, none)
  | .defRec i e => do
    let v ← eval cx env e
    (env.get i).ref?.forM (·.set v)
    return (.cons v env, none)

/-- Evaluate items in sequence. The result is the final scope and the values of the expressions. -/
private partial def items (cx : CallStack) (env : Locals n) (vs : Array Val) :
    Items n m → Elab (Locals m × Array Val)
  | .nil => return (env, vs)
  | .cons i is => do
    match ← item cx env i with
    | (env, some v) => items (cx.deeper 1) env (vs.push v) is
    | (env, none) => items cx env vs is

private partial def values (cx : CallStack) (env : Locals n) (is : Items n m) : Elab (List Val) :=
  return (← items cx env #[] is).2.toList

private partial def globalDef (cx : CallStack) (full sp : Span) (x : Atom) (doc : Option String) (new : Val) :
    Elab Unit := do
  let old := (← getEnv).lisp[x]?
  let val ← match old with
    | some d => merge cx full d.merge d.val new
    | none => pure new
  if !val.isDefStrict then return
  let source := some (cx.here sp, full)
  modifyEnv fun env => if old.isNone then { env with
      stmts := env.stmts.push (.global x)
      lisp := env.lisp.insert x { source, doc, val } }
    else { env with lisp := env.lisp.modify x fun d => { d with val, doc := doc <|> d.doc } }

-- ### Function application

/-- Call a function, given the position of the application and of the function. -/
private partial def apply (cx : CallStack) (isTail : Bool) (sp fnSpan : Span) (f : Val) (args : List Val) :
    Elab Next := do
  cx.heartbeat
  let .proc p ← f.unwrap | cx.throwAt sp "not a function, cannot apply"
  unless p.arity.allows args.length do cx.throwAt sp p.arity.error
  match p, args with
  | .builtin fn, _ => builtin { stack := cx, isTail, span := sp, fnSpan, fn, args }
  | .closure _ info env body, _ =>
    let some env := env.bindArgs args info.arity | cx.throwAt sp info.arity.error
    return .eval (cx.enter isTail sp (info.name.elim "[fn]" (s!"({·})")) info.pos.file) env body
  | .cont k, _ =>
    if ← k.valid.get then throw (.jump k.id fnSpan)
    cx.throwAt fnSpan "continuation has expired"
  | .mergeMap s, [old, new] => return .done (← mergeMap cx sp s old new)
  | .mmcCompiler state, _ => .done <$> Mmc.call (cx.origin.within (cx.here sp)) state args
  | .refineCallback, [p] =>
    let target ← newMVar .unknown ((← p.pos?).getD (cx.here sp))
    return .done (← refine cx isTail sp [] (.proof target p))
  | .refineCallback, [target, p] => return .done (← refine cx isTail sp [] (.proof target p))
  | .refineCallback, _ => cx.throwAt sp "expected two arguments"
  | .proofThunk x, _ => return .done (((← getEnv).thm? x).elim .undef Thm.proofToLisp)
  | .mergeMap _, _ => return .done .undef

private partial def call (cx : CallStack) (sp fnSpan : Span) (f : Val) (args : List Val) : Elab Val := do
  run (← apply cx false sp fnSpan f args)

-- ### Pattern matching

private partial def branches (cx : CallStack) (isTail : Bool) (env : Locals n) (sp : Span) (v : Val) :
    Branches n → Elab Next
  | .nil => do cx.throwAt sp s!"match failed: {← display v}"
  | .cons (.plain pat body) bs => do
    let (ok, vars) ← pattern (cx.deeper 2) env .nil v pat
    if ok then return .eval cx (bindVars env vars) body
    branches cx isTail env sp v bs
  | .cons (.withCont pat body) bs => do
    let (ok, vars) ← pattern (cx.deeper 2) env .nil v pat
    if ok then
      let k : Continuation := { id := ← newId, valid := ← IO.mkRef true }
      let env' := .cons (.proc (.cont k)) (bindVars env vars)
      let r ← tryCatch (some <$> eval (cx.deeper 1) env' body) fun e => do
        k.valid.set false
        match e with
        | .jump id _ => if id == k.id then return none else throw e
        | e => throw e
      if let some v := r then return .done v
    branches cx isTail env sp v bs

private partial def pattern (cx : CallStack) (env : Locals n) (vars : Locals a) (v : Val) :
    Pattern n a k → Elab (Matched (a + k))
  | .skip => return (true, vars)
  | .fail => return (false, vars)
  | .var => return (true, .cons v vars)
  | .eqVar i => return (← (vars.get i).equal v, vars)
  | .atom x => return (← v.atom? <&> (· == some x), vars)
  | .number n => return (← v.number? <&> (· == some n), vars)
  | .bool b => return (← v.bool? <&> (· == some b), vars)
  | .string s => return (match ← v.unwrap with | .string t => s == t | _ => false, vars)
  | .undef => return (!(← v.isDef), vars)
  | .exprAtom x => do
    let v ← match ← v.unwrap with
      | .list [e] => e.unwrap
      | v => pure v
    return (match v with | .atom y => x == y | _ => false, vars)
  | .mvarAny => return (← v.isMVar, vars)
  | .mvarUnknown => return (match ← v.unwrap with | .mvar _ target => target.sort?.isNone | _ => false, vars)
  | .mvar ps => do match ← v.unwrap with
    | .mvar _ (.bound s) => all cx env vars ps [.atom s, .bool true]
    | .mvar _ (.reg s) => all cx env vars ps [.atom s, .bool false]
    | _ => return failed vars _
  | .goal p => do
    let some type ← v.goal? | return failed vars _
    pattern cx env vars type p
  | .dotted (len := len) (j := j) (k := k) ps p => do
    let some (es, r) ← v.splitAt len | return failed vars _
    let (ok, vars) ← all cx env vars ps es
    if ok then return (← pattern cx env vars r p).assoc
    return Matched.assoc (failed vars k)
  | .list (len := len) ps => do
    let some (es, r) ← v.splitAt len | return failed vars _
    if ← r.isNil then all cx env vars ps es else return failed vars _
  | .listAtLeast (len := len) ps more => do
    let some (es, r) ← v.splitAt len | return failed vars _
    if (← r.list?).any (more ≤ ·.length) then all cx env vars ps es else return failed vars _
  | .and (len := len) ps => all cx env vars ps (.replicate len v)
  | .or ps => any cx env vars v ps
  | .not p => do
    let (ok, vars) ← pattern cx env vars v p
    return (!ok, vars)
  | .test sp f => return (← (← call cx sp sp (← eval cx env f) [v]).truthy, vars)

/-- Match patterns against values, until one of them does not match. -/
private partial def all (cx : CallStack) (env : Locals n) (vars : Locals a) :
    Patterns n a len k → List Val → Elab (Matched (a + k))
  | .nil, _ => return (true, vars)
  | .cons (k := k) p ps, vs => do
    let (ok, vars) ← pattern cx env vars (vs.headD .undef) p
    if ok then return (← all cx env vars ps vs.tail).assoc
    return Matched.assoc (failed vars k)

/-- Match patterns against a value, until one of them matches. -/
private partial def any (cx : CallStack) (env : Locals n) (vars : Locals a) (v : Val) :
    Patterns n a len k → Elab (Matched (a + k))
  | .nil => return (false, vars)
  | .cons (k := k) p ps => do
    let (ok, vars) ← pattern cx env vars v p
    if ok then return Matched.assoc (true, vars.pad k)
    return (← any cx env vars v ps).assoc

-- ### Merging

/-- Combine an old and a new value of a global definition. -/
private partial def merge (cx : CallStack) (sp : Span) (s : MergeStrategy) (old new : Val) : Elab Val :=
  match s with
  | .replace => return new
  | .atomMap s => mergeMap cx sp s old new
  | .custom f => call cx sp sp f [old, new]

private partial def mergeMap (cx : CallStack) (sp : Span) (s : MergeStrategy) (old new : Val) : Elab Val := do
  if !(← new.isDef) then return old
  let .atomMap m ← new.unwrap | cx.throwAt sp "merge-map: not an atom map"
  if m.isEmpty then return old
  let .atomMap m₀ ← old.unwrap | cx.throwAt sp "merge-map: not an atom-map"
  let inner := cx.enter false sp "(merge-map)"
  let entries ← m.toList.mapM fun (k, v) => do
    let some v₀ := m₀[k]? | return (k, v)
    -- The new value is the first argument, like in mm0-rs
    return (k, ← merge inner sp s v v₀)
  let addTo (m : AtomMap) : AtomMap := entries.foldl (fun m (k, v) => m.insert k v) m
  if ← Call.modifyMap (fun _ => addTo m₀) old then return old
  return .atomMap (addTo m₀)

-- ### Tactics

/-- Elaborate a proof until there is a result, and call the functions that are used by it. -/
private partial def refine (cx : CallStack) (isTail : Bool) (sp : Span) (tasks : List Refine.Task)
    (state : Refine.State) : Elab Val := do
  let inner := cx.enter isTail sp "(refine)"
  let resume (tasks : List Refine.Task) (f : Val) (args : List Val) : Elab Val := do
    let v ← call (inner.deeper 1) sp sp f args
    refine inner true sp tasks (.return v)
  match ← tryE (Refine.run cx.origin tasks state) with
  | .error e => cx.throwAt e.span e.message (exact := true)
  | .ok (.done v) => cleanMVars; return v
  | .ok (.extraArgs target p es tasks) =>
    let f := (← getGlobal "refine-extra-args").getD (.proc (.builtin .refineExtraArgs))
    resume (.coerceTo target :: tasks) f (.proc .refineCallback :: target :: p :: es)
  | .ok (.callProc target f tasks) => resume tasks f [.proc .refineCallback, target]
  | .ok (.continue tasks state) => refine cx isTail sp tasks state

/-- Use a value to close the current goals, if it is not `#undef`. -/
private partial def refineGoals (cx : CallStack) (v : Val) : Elab Unit := do
  if ← v.isDef then
    let sp ← spanOf cx.origin v
    discard <| refine cx false sp [] (.goals (← takeGoals) [v])

private partial def focus (cx : CallStack) (env : Locals n) (sp : Span) (is : Items n m) : Elab Val := do
  let g :: gs := (← getLocal).goals.toList | cx.throwAt sp "no goals"
  modifyLocal ({ · with goals := #[g] })
  let inner := cx.deeper 1
  tactics inner env is
  -- Goals are not checked if there are definitions, like in mm0-rs
  if is.allEval then close inner
  setGoals gs
  return .undef
where
  tactics {n m} (cx : CallStack) (env : Locals n) : Items n m → Elab Unit
    | .nil => return
    | .cons i is => do
      let (env, v) ← item cx env i
      v.forM (refineGoals cx)
      tactics cx env is
  close (cx : CallStack) : Elab Unit := do
    let closer := (← getLocal).closer
    if ← closer.isDef then
      discard <| call cx sp sp closer []
    else unless (← getLocal).goals.isEmpty do
      let state ← showState
      for g in ← takeGoals do report (.error (← spanOf (cx.here sp) g) (← prettyGoal g))
      cx.throwAt sp s!"focused goal has not been solved\n\n{state}"

-- ### Builtin functions that call other functions

private partial def builtin (c : Call) : Elab Next := do
  let cx := c.stack
  -- Functions that are arguments use their own position, if they have one
  let applyArg (f : Val) (args : List Val) : Elab Next := do
    apply cx c.isTail c.span (((← f.pos?).map (·.span)).getD c.fnSpan) f args
  match c.fn, c.args with
  | .apply, f :: es =>
    let last := es.getLastD .undef
    let some es' ← last.list? | c.throw s!"apply: last argument is not a list: {← display last}"
    applyArg f (es.dropLast ++ es')
  | .async, f :: es => applyArg f es
  | .map, [f] => applyArg f []
  | .map, f :: ls => return .done (← map c f ls)
  | .lookup, m :: k :: rest =>
    let some k ← Call.key? k | return .done .undef
    let .atomMap m' ← m.unwrap | c.throw s!"not an atom map: {← display m}"
    if let some v := m'[k]? then return .done v
    let v := rest.headD .undef
    if ← v.isProc then applyArg v [] else return .done v
  | .mergeMap, [] => return .done (.proc (.mergeMap .replace))
  | .mergeMap, [s] => return .done (.proc (.mergeMap (← s.mergeStrategy)))
  | .mergeMap, [old, new] => return .done (← mergeMap cx c.span .replace old new)
  | .mergeMap, [s, old, new] => return .done (← mergeMap cx c.span (← s.mergeStrategy) old new)
  | .mergeMap, _ => c.throw "merge-map: expected 0 to 3 arguments"
  | .toExpr, [e] =>
    return .done (← refine cx c.isTail c.span [.deferGoals (← takeGoals)] (.expr .unknown e))
  | .refine, ps => return .done (← refine cx c.isTail c.span [] (.goals (← takeGoals) ps))
  | .have, x :: es => «have» c x es; return .done .undef
  | .onDecls, [f] =>
    let sp := ((← f.pos?).map (·.span)).getD c.fnSpan
    let mut i := 0
    -- The function can add more declarations
    while true do
      let some s := (← getEnv).stmts[i]? | break
      let v := match s with
        | .sort x => some (Val.list [.atom "sort", .atom x])
        | .decl x => some (.atom x)
        | _ => none
      v.forM fun v => discard <| call c.inner c.span sp f [v]
      i := i + 1
    return .done .undef
  | .addDecl, k :: es => match ← c.atom k with
    | "term" | "def" => AddDecl.addTerm (cx.baseSpan c.span) es; return .done .undef
    | "axiom" | "theorem" => «theorem» c es; return .done .undef
    | k => c.throw s!"invalid declaration type '{k}'"
  | .addTerm, es => AddDecl.addTerm (cx.baseSpan c.span) es; return .done .undef
  | .addThm, es => «theorem» c es; return .done .undef
  | _, _ => return .done (← c.runSimple)

private partial def map (c : Call) (f : Val) (ls : List Val) : Elab Val := do
  let ls ← ls.mapM (·.elements)
  let n := (ls.head?.map (·.1.length)).getD 0
  let rec rows (ls : List (List Val)) (vs : Array Val) : Elab (List Val) := do
    if ls.any (·.isEmpty) then return vs.toList
    let v ← call (c.inner.deeper 3) c.span c.span f (ls.filterMap (·.head?))
    rows (ls.map (·.tail)) (vs.push v)
  let vs ← rows (ls.map (·.1)) #[]
  unless ← ls.allM fun (es, r) => return es.length == n && (← r.isNil) do
    c.inner.throwAt c.span "mismatched input length"
  return .list vs

private partial def «have» (c : Call) (x : Val) (es : List Val) : Elab Unit := do
  let h ← c.atom x
  let refine (goals : List Val) (tasks : List Refine.Task) (state : Refine.State) : Elab Val := do
    refine c.inner false c.span (tasks ++ [.deferGoals goals]) state
  let p ← match es with
    | [type, p] => refine (← takeGoals) [.proofOf p] (.expr .unknown type)
    | [p] => do
      let goals ← takeGoals
      let target ← newMVar .unknown (c.stack.here (← spanOf c.here x))
      refine goals [] (.proof target p)
    | _ => c.invalid
  let type ← inferType ((c.inner.callSpan?).getD c.here).span p
  modifyLocal (·.addProof h type p)

private partial def «theorem» (c : Call) (es : List Val) : Elab Unit := do
  let decl := c.stack.baseSpan c.span
  if let some (awaiting, f) ← AddDecl.addThm decl es then
    let sp ← spanOf decl f
    let pf ← call c.inner sp sp f []
    AddDecl.finishThm (c.inner.callSpan?.getD decl) awaiting pf

end

/-! ### Starting an evaluation -/

private def start (sp : Span) (m : CallStack → Elab α) : Elab α := do
  let origin ← fileSpan sp
  let cx := { file := origin.file, origin }
  tryCatch (m cx) fun
    | .jump _ sp => cx.throwAt sp "continuation has expired"
    | e => throw e

private def evalIr (sp : Span) (e : Ir 0) : Elab Val := start sp fun cx => eval cx .nil e

end Eval

open Eval

@[export mm0_call_function]
private def callFunctionImpl' (sp : Span) (f : Val) (args : List Val) (ctx : Context) : EIO Exn Val :=
  start sp (fun cx => call cx sp sp f args) ctx

/-- Evaluate an expression, with a doc comment if it is a global definition. -/
def evalLisp (e : SExpr) (isGlobal := false) (doc := "") : Elab Val := do
  evalIr e.span (← LispParser.topLevel isGlobal doc e)

def evalFormula (f : Formula) : Elab Val := do
  let e ← LispParser.formula f
  evalIr e.span (← LispParser.qexpr .nil .value e)

/-- Evaluate an expression and use the result to close the current goals. -/
def evalProof (e : SExpr) : Elab Unit := do discard <| evalIr e.span (← LispParser.refine e)

def applyMerge (sp : Span) (s : MergeStrategy) (old new : Val) : Elab Val :=
  start sp fun cx => merge cx sp s old new

end MM0
