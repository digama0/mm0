import MM0.Mmc.Syntax
import MM0.Mmc.Unify

/-! Type checking MMC programs.

Expressions without effects are evaluated by the type checker, so the result of checking a procedure
only contains the operations that remain: storing arrays, system calls, and calls of procedures. -/

namespace MM0.Mmc

/-- An effect of a procedure that can be compiled. -/
inductive Op (procs : Nat) where
  | array (v : VarId) (bytes : List UInt8)
  /-- Write bytes of the array that is stored in a variable. -/
  | write (fd count : UInt32) (v : VarId)
  | call (f : Fin procs)

/-- Type checking also collects the effects, in the order in which they happen. -/
abbrev Check (procs : Nat) := StateRefT (Array (Op procs)) Infer

namespace Check

open Infer

instance : Inhabited (Check procs α) := ⟨fun _ => default⟩

/-- The variables in scope. -/
abbrev Vars (n : Nat) := Vector VarId n

/-- What is known about an expression before it is checked. This is only a hint. -/
inductive Expect where
  | any
  | ty (t : Ty)
  /-- An expression with a known value. -/
  | sn (e : Pure) (t : Ty)

namespace Expect

def ty? : Expect → Option Ty
  | any => none
  | ty t | sn _ t => some t

def ofTy? : Option Ty → Expect
  | none => any
  | some (.sn e t) => sn e t
  | some t => ty t

/-- Evaluate the type. -/
def eval? (x : Expect) : Infer (Option Ty) := x.ty?.mapM fun t => return (← evalTy t).ty

def int? (x : Expect) : Infer (Option IntTy) := return (← x.eval?).bind Ty.int?

end Expect

/-- An expression that was checked. -/
structure Checked where
  span : Span
  ty : Ty
  val : Value
  deriving Inhabited

/-- A place that was checked. -/
structure CheckedPlace where
  span : Span
  ty : Ty
  val : Except Span Place
  deriving Inhabited

private def failed (sp : Span) : Checked := ⟨sp, .error, .ok .error⟩

def expectPlace (sp : Span) : Except Span Place → Infer Place
  | .ok p => return p
  | .error blame => do impure sp blame; return .error

/-- A type that has to be known in the end. -/
private def expectedOr (sp : Span) (x : Expect) : Infer Ty := x.ty?.elim (newTy sp (required := true)) pure

/-- Report the number of arguments if it is wrong. -/
private def expectArgs (sp : Span) (expected got : Nat) : Infer Bool := do
  if expected != got then errorAt sp (return s!"expected {expected} arguments, got {got}")
  return expected == got

/-- Compute an expression at runtime. The result is its type, or `none` if it is not known how to do this. -/
private partial def synthesize? (sp : Span) (e : Pure) : Infer (Option Ty) := do
  match e with
  | .unit => return some .unit
  | .var _ | .const _ | .bool _ | .int _ => valueTy? e
  | .unop op a =>
    if (← synthesize? sp a).isNone then return none
    return some <| match op with
      | .neg => .signed
      | .not => .bool
      | .as t => .int t
  | .binop op a b =>
    let some s ← synthesize? sp a | return none
    let some t ← synthesize? sp b | return none
    return some (if op.isArith then .int (op.operandTy s.int? t.int?) else .bool)
  | .sizeof _ =>
    let e' ← eval e
    if e' != e then return ← synthesize? sp e'
    return some .nat
  | .ite c a b =>
    if (← synthesize? sp c).isNone then return none
    let some s ← synthesize? sp a | return none
    let some t ← synthesize? sp b | return none
    return if (← relate sp none s t .equal).isNone then some s else none
  | .error => return some .error
  | _ => return none

/-- Like `synthesize?`, but it is an error if this is not known. -/
private def synthesize (sp : Span) (e : Pure) (t : Ty) : Infer (Option Ty) := do
  if let some t ← synthesize? sp e then return some t
  let flow ← getFlow
  errorAt sp do return s!"{← Show.flow flow}|- {← Show.ty t}\n:= {← Show.expr e}\n\
    Note: the target expression is known but we don't know how to evaluate it"
  return none

/-- Use an expression at another type. -/
def coerce (r : Checked) (t : Ty) : Infer Checked := do
  match ← relate r.span r.val.toOption r.ty t .coerce with
  | none => return r
  | some (.typed t) => return { r with ty := t }
  | some (.borrow p t) =>
    let some s ← placeTy? p | return { r with ty := .error }
    if (← relate r.span (some p.toPure) s t .sameSize).isSome then return { r with ty := .error }
    return { r with ty := t }
  | some .error => return { r with ty := .error }

/-- Turn a proposition into a boolean expression. -/
private partial def propToExpr? (p : Ty) : Infer (Option Pure) := do
  let combine (op : Binop) (empty : Bool) (ps : List Ty) : Infer (Option Pure) := do
    let some es := (← ps.mapM propToExpr?).mapM id | return none
    return some <| match es with
      | [] => .bool empty
      | e :: es => es.foldl (.binop op) e
  match (← evalTy p).ty with
  | .true | .unit => return some (.bool true)
  | .false => return some (.bool false)
  | .imp p q | .wand p q =>
    let some a ← propToExpr? p | return none
    let some b ← propToExpr? q | return none
    return some (.binop .or (.unop .not a) b)
  | .and ps | .list ps => combine .and false ps
  | .or ps => combine .or true ps
  | .pure e => return some e
  | .mvar i =>
    let e ← newExpr (((← getThe InferState).solution.tys[i]?.map (·.span)).getD default)
    modifySolution fun s => { s with tys := s.tys.assign i (.pure e) }
    return some e
  | _ => return none

/-- Continue with one of the points where a program can come together again. -/
private def merge (base : Flow) (flows : List Flow) : Infer Unit := do
  let mut base := base
  let mut same := true
  for f in flows do
    base := { base with diverged := base.diverged && f.diverged }
    if f.generation != base.generation then same := false; break
  setFlow <| if same then base else match flows with
    | [f] => f
    | f :: _ => if base.diverged then f else base
    | [] => base

/-! ### Patterns -/

/-- The types of the parts of a pattern, which can depend on the values of earlier parts. -/
private inductive Parts where
  /-- A single part, or none. -/
  | one (t : Option Ty)
  | list (ts : List Ty)
  /-- A value, and a proof that it is equal to an expression. -/
  | sn (e : Pure) (t : Ty)
  /-- A value in memory, and a pointer to it. -/
  | pointer (t : Ty)
  | fields (s : Subst) (sp : Span) (p : Pat) (rest : List Arg)

namespace Parts

private def ofFields (sp : Span) (s : Subst) : List Arg → Infer Parts
  | [] => return .one none
  | .mk _ p none :: rest => return .fields s sp p rest
  | .mk _ p (some e) :: rest => do
    let (_, s) ← (Subst.define sp p e).run s
    ofFields sp s rest

/-- The type of the next part. -/
private def ty? : Parts → Infer (Option Ty)
  | one t => return t
  | list ts => return ts.head?
  | sn _ t | pointer t => return some t
  | fields s sp p _ => some <$> (Subst.ty sp p.ty).run' s

/-- Continue after a part with a value. -/
private def next (sp : Span) (val : Pure) : Parts → Infer Parts
  | one _ => return .one none
  | list ts => return .list ts.tail
  | sn e _ => return .one (some (.pure (.binop .eq val e)))
  | pointer _ => do
    if let .var v := val then return .one (some (.addr (.var v)))
    errorAt sp (return "Can't match on a place")
    return .one (some (.addr .error))
  | fields s sp p rest => do
    let (_, s) ← (Subst.push sp p (.ok val)).run s
    ofFields sp s rest

end Parts

/-- How a type is matched by a tuple pattern. -/
private inductive TupleMatch where
  | unknown
  | parts (k : TupleKind) (ps : Parts)
  | fail (report : Bool)

private def matchTuple (sp : Span) (size : Nat) (t : Ty) : Infer TupleMatch := do
  let s ← evalTy t
  let sized (n : Nat) (k : TupleKind) (ps : Parts) : TupleMatch := if n == size then .parts k ps else .fail true
  match s.ty with
  | .mvar _ => return .unknown
  | .error => return .fail true
  | .unit | .true => return sized 0 .unit (.one none)
  | .array t n =>
    if let .int k ← eval n then
      if k != size then return .fail true
    return if ← unify n (.int size) then .parts .array (.list (.replicate size t)) else .fail true
  | .own t => return sized 2 .own (.pointer t)
  | .shr l t => return sized 2 .own (.pointer (.ref l t))
  | .list ts => return sized ts.length .list (.list (ts.map fun t => (s.map t).toTy))
  | .and ts => return sized ts.length .and (.list (ts.map fun t => (s.map t).toTy))
  | .sn e t => return sized 2 .sn (.sn e t)
  | .struct fields =>
    if Arg.count fields != size then return .fail true
    return .parts .struct (← Parts.ofFields sp {} fields)
  | _ => return .fail false

/-- The value of a tuple, given the values of its parts. -/
private def _root_.MM0.Mmc.TupleKind.build? (k : TupleKind) (es : List (Option Pure)) : Option Pure :=
  match k with
  | .unit => some .unit
  | .sn => es.head?.join
  | .own => es[1]?.join
  | .and => es.head?.getD (some .unit)
  | .list | .struct => .list <$> es.mapM id
  | .array => .array <$> es.mapM id

mutual

/-- A pattern that is checked, but whose type can still become more precise. -/
private inductive OpenPat where
  /-- The variables that are in scope before the pattern are also stored. -/
  | mk (span : Span) (before : List Local) (var : Local) (kind : OpenKind)

private inductive OpenKind where
  | name (x : Atom)
  | tuple (ps : List OpenPat)
  | error (p : OpenPat)

end

private instance : Inhabited OpenPat := ⟨.mk default [] ⟨0, .error, .error⟩ (.name "_")⟩

private def OpenPat.local : OpenPat → Local | .mk _ _ l _ => l
private def OpenPat.ty (p : OpenPat) : Ty := p.local.ty

/-- Add the variable of a pattern to the context. -/
private def openPat (sp : Span) (v : VarId) (val : Option Pure) (t : Ty) (k : OpenKind) : Infer OpenPat := do
  let before := (← getFlow).locals
  return .mk sp before (← addLocal v val t) k

/-- Check the types of a pattern again, now that more is known. -/
private partial def closePat (p : OpenPat) : Infer Pat := do
  let .mk _ before _ _ := p
  setLocals before
  let (p, _) ← go p none
  setLocals before
  return p
where
  go (p : OpenPat) (t : Option Ty) : Infer (Pat × Pure) := do
    let .mk sp before l k := p
    let hasError ← match t with
      | some t => pure (← relate sp none l.ty t .equal).isSome
      | none => pure false
    let (k, e) ← show Infer (PatKind × Pure) from do match k with
      | .name x =>
        setLocals (l :: before)
        return (.name x, .var l.var)
      | .error p =>
        let (p, e) ← go p (some p.ty)
        return (.error p, e)
      | .tuple ps =>
        let (k, parts) ← match ← matchTuple sp ps.length l.ty with
          | .fail _ =>
            let ps' ← ps.mapM fun p => return (← go p none).1
            return (.error (.mk (← freshLike l.var) (.list (ps.map (·.ty))) (.tuple .list ps')), .error)
          | .unknown => pure (.list, .list (ps.map (·.ty)))
          | .parts k ps => pure (k, ps)
        let mut parts := parts
        let mut ps' := []
        let mut es := []
        for p in ps do
          let .mk sp .. := p
          let (p, e) ← go p (← parts.ty?)
          parts ← parts.next sp e
          ps' := ps' ++ [p]
          es := es ++ [some e]
        return (.tuple k ps', (k.build? es).getD .error)
    match t.filter fun _ => hasError with
    | none => return (.mk l.var l.ty k, e)
    | some t => return (.mk l.var t (.error (.mk (← freshLike l.var) l.ty k)), e)

/-- Create the variables of a pattern. -/
private def bindPat {m n} (vars : Vars m) : PatExp procs m n → Infer (Vars n)
  | .name _ x id => return vars.push (← id.elim (fresh x) (nameVar · x))
  | .typed p _ => bindPat vars p
  | .tuple _ ps => return (← bindPats vars ps).push (← fresh "_")
where
  bindPats {m n} (vars : Vars m) : PatExps procs m n → Infer (Vars n)
    | .nil => return vars
    | .cons p ps => do bindPats (← bindPat vars p) ps

/-- The variables that were in scope before. -/
private def restrict (vars : Vars n) (h : m ≤ n) : Vars m := (vars.take m).cast (Nat.min_eq_left h)

theorem _root_.MM0.Mmc.PatExp.le : PatExp procs m n → m ≤ n
  | .name .. => Nat.le_succ _
  | .typed p _ => p.le
  | .tuple _ ps => Nat.le_succ_of_le (go ps)
where
  go {m n} : PatExps procs m n → m ≤ n
    | .nil => Nat.le_refl _
    | .cons p ps => Nat.le_trans p.le (go ps)

/-- A parameter with a pattern that can still change. -/
private structure OpenArg where
  isMut : Bool
  pat : OpenPat
  val : Option Pure

private def closeArgs (args : List OpenArg) : Infer (List Arg) :=
  args.foldrM (init := []) fun a rest => return .mk a.isMut (← closePat a.pat) a.val :: rest

/-! ### Expressions -/

/-- The variable that a place is a part of, and the parts that lead to it from the outside. Every part is
given by functions to get and to replace it. -/
private def path? : Place → Option (VarId × List ((Pure → Pure) × (Pure → Pure → Pure)))
  | .var v => some (v, [])
  | .index p _ i => add p (.index · i) (.updateIndex · i)
  | .slice p _ i n => add p (.slice · i n) (.updateSlice · i n)
  | .proj p _ i => add p (.proj · i) (.updateProj · i)
  | .error => none
where
  add (p : Place) (get : Pure → Pure) (set : Pure → Pure → Pure) := do
    let (v, path) ← path? p
    return (v, (get, set) :: path)

/-- Check the arguments of a call or the fields of a tuple, given how to check an argument with a type.
The result contains the values, and gives a value to the parameters. -/
private def checkArgs (sp : Span) (args : List (Exp procs n)) (params : List Arg)
    (check : Exp procs n → (isMut : Bool) → Ty → Check procs Value) : Check procs (List Value × Subst) := do
  let mut args := args
  let mut vals := []
  let mut s : Subst := {}
  for a in params do
    if let some e := a.val then
      let (_, s') ← (Subst.define sp a.pat e : StateT Subst Infer Unit).run s
      s := s'
    else if let e :: rest := args then
      let (t, s') ← (Subst.ty e.span a.ty : StateT Subst Infer Ty).run s
      let v ← check e a.isMut t
      let (_, s') ← (Subst.push sp a.pat v : StateT Subst Infer Unit).run s'
      args := rest
      vals := vals ++ [v]
      s := s'
  return (vals, s)

/-- Check something with effects that are only possible in a statement. -/
private def withoutEffects (what : String) (x : Check procs α) : Check procs α := do
  let before := (← getThe (Array (Op procs))).size
  let r ← x
  if (← getThe (Array (Op procs))).size != before then cannotCompile s!"it contains {what} with an effect"
  return r

mutual

/-- Find the type and value of an expression. -/
partial def infer (vars : Vars n) (e : Exp procs n) (x : Expect) : Check procs Checked := do
  let .mk sp kind := e
  let ok (t : Ty) (v : Pure) : Check procs Checked := return ⟨sp, t, .ok v⟩
  let error (at' : Span) (msg : Show String) : Check procs Checked := do errorAt at' msg; return failed sp
  match kind with
  | .outer h e => infer (restrict vars h) e x
  | .var i =>
    let l ← getVar vars[i]
    ok l.ty l.val
  | .const x c => ok (← importTy c.ty) (.const x)
  | .bool b => ok .bool (.bool b)
  | .unit => ok .unit .unit
  | .int k =>
    let t := (← x.int?).filter (·.contains k)
    ok (t.elim (if k < 0 then .signed else .nat) .int) (.int k)
  | .unop op e =>
    let t := if op == .not then .bool else .signed
    return ⟨sp, t, (← check vars e t).val.map (.unop op)⟩
  | .binop op a b => binop vars sp op a b x
  | .lazy op a b =>
    let c ← check vars a .bool
    let t ← expectedOr sp x
    let other (b : Bool) : Exp procs n := .mk sp (.bool b)
    match op with
    | .and =>
      let (_, no) ← branches vars vars (check · b t) (check · (other false) t)
      return ⟨sp, t, return .binop .and (← c.val) (← no.val)⟩
    | .or =>
      let (yes, _) ← branches vars vars (check · (other true) t) (check · b t)
      return ⟨sp, t, return .binop .or (← c.val) (← yes.val)⟩
  | .typed e t => check vars e (← type vars t x.ty?)
  | .as e t =>
    let t ← type vars t x.ty?
    let r ← infer vars e .any
    let s := (← evalTy r.ty).ty
    let unsupported := error sp do return s!"{← Show.ty s} as {← Show.ty t} conversion not supported"
    match s, t with
    | .int s, .int t' =>
      if s.le t' then return ⟨sp, t, r.val⟩
      if t' == .nat then return ← unsupported
      return ⟨sp, t, r.val.map (.unop (.as t'))⟩
    | .own _, .int t | .shr .., .int t | .addr _, .int t =>
      let word : IntTy := ⟨false, some 64⟩
      if word.le t then return ⟨sp, .int word, r.val⟩ else unsupported
    | _, _ => unsupported
  | .cast e pf =>
    let r ← infer vars e .any
    let t ← expectedOr sp x
    if let .some pf := pf then
      let proofFor (v : Pure) : Ty := .wand (.hasTy v r.ty) (.hasTy v t)
      proof vars pf <| ← match r.val with
        | .ok v => pure (proofFor v)
        | .error _ => do
          let v ← fresh "_"
          pure (.all (.mk v r.ty (.name "_")) (proofFor (.var v)))
    return ⟨sp, t, r.val⟩
  | .pun e pf =>
    let r ← infer vars e .any
    let v ← expectPure r.span r.val
    let t ← expectedOr sp x
    if let .some pf := pf then proof vars pf (.hasTy v t)
    ok t v
  | .sn e pf => singleton vars sp e pf.toOption x
  | .list es => list vars sp es.toList x
  | .index a i pf =>
    let t ← expectedOr sp x
    let size ← newExpr sp
    let r ← array vars sp a t size
    let i ← check vars i .nat
    unless ← inBounds vars sp size pf (return .binop .lt (← expectPure i.span i.val) size) do return failed sp
    return ⟨sp, t, return .index (← r.val) (← i.val)⟩
  | .slice a i len pf =>
    let t ← match ← x.eval? with
      | some (.array t _) => pure t
      | _ => newTy sp (required := true)
    let size ← newExpr sp
    let r ← array vars sp a t size
    let i ← check vars i .nat
    let len ← check vars len .nat
    let n ← expectPure len.span len.val
    let bound : Infer Pure := return .binop .le (.binop .add (← expectPure i.span i.val) n) size
    unless ← inBounds vars sp size pf bound do return failed sp
    return ⟨sp, .array t n, return .slice (← r.val) (← i.val) n⟩
  | .proj e fieldSpan field =>
    let r ← infer vars e .any
    let t := (← evalTy r.ty).ty
    let part (ts : List Ty) (val : Nat → Value) : Check procs (Option Checked) :=
      match field with
      | .number i => return ts[i]?.map (⟨sp, ·, val i⟩)
      | .name _ => return none
    let r? ← match t.stripRef with
      | .error => return failed sp
      | .list ts => part ts fun i => r.val.map (.proj · i)
      | .and ts => part ts fun _ => r.val
      | .struct fields =>
        let i? ← match field with
          | .number i => pure (some i)
          | .name x => match Pat.findIn? x (fields.map (·.pat)) with
            | some [i] => pure (some i)
            | some _ => throwAt sp "MMC: a field inside of a tuple pattern is not supported by mm0-lean"
            | none => pure none
        i?.bindM fun i => do
          let free := r.val.toOption.elim [] Pure.vars
          return (← fieldTy? sp fields free r.val i).map (⟨sp, ·, r.val.map (.proj · i)⟩)
      | t => return ← error r.span do return s!"Expected a struct expression, got\n  {← Show.ty t}"
    if let some r := r? then return r
    let name := match field with
      | .name x => x
      | .number i => toString i
    error fieldSpan do return s!"Struct\n  {← Show.ty t.stripRef}\ndoes not have field '{name}'"
  | .deref e =>
    let some (t, p) ← deref vars e | return failed sp
    ok t p.toPure
  | .ghost e =>
    let withoutGhost (t : Ty) : Infer Ty := return { ← evalTy t with ghost := false }.toTy
    let x ← match x with
      | .any => pure .any
      | .ty t => .ty <$> withoutGhost t
      | .sn e t => .sn e <$> withoutGhost t
    let r ← infer vars e x
    return ⟨sp, { Stripped.of r.ty with ghost := true }.toTy, r.val⟩
  | .ref e =>
    let p ← place vars e
    return ⟨sp, .ref .extern p.ty, p.val.map Place.toPure⟩
  | .borrow e =>
    let p ← place vars e
    let v ← expectPlace p.span p.val
    ok (.addr v) (.addr v)
  | .mm0 id e es =>
    let vals ← es.toList.mapM fun e => do
      let r ← infer vars e .any
      expectPure r.span r.val
    ok (x.ty?.getD .nat) (.mm0 id e vals)
  | .uninit =>
    let t := { Stripped.of (← expectedOr sp x) with uninit := false }.toTy
    ok (.uninit t) .unit
  | .sizeof t => ok .nat (.sizeof (← type vars t none))
  | .typeof e =>
    let r ← infer vars e .any
    ok (.hasTy (← expectPure r.span r.val) r.ty) .unit
  | .assert e =>
    cannotCompile "it contains an assertion"
    let b? ← x.ty?.bindM (propToExpr? ·)
    let r ← infer vars e (b?.elim (.ty .bool) (.sn · .bool))
    ok (r.val.toOption.elim .true .pure) .unit
  | .assign lhs rhs old =>
    let r ← assign vars sp lhs rhs (← old.mapM fun (x, i) => return (vars[i], ← fresh x))
    return if r then ⟨sp, .unit, .ok .unit⟩ else failed sp
  | .entail es =>
    cannotCompile "it contains a proof"
    let t ← expectedOr sp x
    for e in es.toList do discard <| infer vars e .any
    ok t .unit
  | .block b => withoutEffects "an inner block" do
    let (t, v) ← block vars sp b x
    return ⟨sp, t, v⟩
  | .ite c a b =>
    let c ← check vars c .bool
    let t ← expectedOr sp x
    let (a, b) ← branches vars vars (check · a t) (check · b t)
    return ⟨sp, t, return .ite (← c.val) (← a.val) (← b.val)⟩
  | .dite h c a b =>
    let c ← check vars c .bool
    let t ← expectedOr sp x
    let cond ← expectPure c.span c.val
    let withHyp (e : Exp procs (n + 1)) (p : Pure) (vars : Vars (n + 1)) : Check procs Checked := do
      discard <| addLocal vars.back (some .unit) (.pure p)
      check vars e t
    let (a, b) ← branches (vars.push (← fresh h)) (vars.push (← fresh h)) (withHyp a cond)
      (withHyp b (.unop .not cond))
    return ⟨sp, t, return .ite (← c.val) (← a.val) (← b.val)⟩
  | .while muts variant c body hasBreak => «while» vars sp muts variant.toOption c body hasBreak
  | .unreachable pf =>
    cannotCompile "it contains code that is not reachable"
    discard <| check vars pf .false
    diverge
    ok (x.ty?.getD .false) .unit
  | .break e =>
    discard <| check vars e .unit
    let flow ← getFlow
    unless flow.diverged do
      modifyThe InferState fun s => { s with loops := match s.loops with
        | [] => []
        | l :: ls => { l with exits := l.exits ++ [flow] } :: ls }
      diverge
    ok (x.ty?.getD .false) .unit
  | .continue es variant =>
    unless ← expectArgs sp 0 es.toList.length do return failed sp
    checkVariant vars {} variant.toOption ((← getThe InferState).loops.head?.bind (·.variant))
    diverge
    ok (x.ty?.getD .false) .unit
  | .return es =>
    cannotCompile "it contains a return"
    let some results := (← read).results | error sp (return "Can't use return in this position")
    unless ← expectArgs sp (Arg.count results) es.toList.length do return failed sp
    discard <| checkArgs sp es.toList results fun e _ t => return (← check vars e t).val
    diverge
    ok (x.ty?.getD .false) .unit
  | .call .. =>
    if let .mk _ (.call _ _ (.proc _) ..) := e then cannotCompile "it contains a call inside an expression"
    withoutEffects "an expression" (call vars e x)
  | .hole => match x with
    | .any | .ty _ =>
      let flow ← getFlow
      error sp do return s!"{← Show.flow flow}|- {← x.ty?.elim (return "?") Show.ty}"
    | .sn e t =>
      let some t ← synthesize sp e t | return failed sp
      ok t e
  | .failed =>
    modifyThe InferState fun s => { s with hasErrors := true }
    return failed sp

/-- Check that an expression has a type. -/
partial def check (vars : Vars n) (e : Exp procs n) (t : Ty) : Check procs Checked := do
  coerce (← infer vars e (.ty t)) t

/-- Check a proof of a proposition. -/
private partial def proof (vars : Vars n) (e : Exp procs n) (t : Ty) : Check procs Unit := do
  cannotCompile "it contains a proof"
  discard <| check vars e t

/-- Check an expression without effects. -/
private partial def checkPure (vars : Vars n) (e : Exp procs n) (t : Ty) : Check procs Pure := do
  let r ← infer vars e (.ty t)
  let v ← expectPure e.span r.val
  match ← relate e.span (some v) r.ty t .coerce with
  | some .error => return .error
  | _ => return v

private partial def binop (vars : Vars n) (sp : Span) (op : Binop) (a b : Exp procs n) (x : Expect) :
    Check procs Checked := do
  let result (t : Ty) (a b : Checked) : Checked := ⟨sp, t, return .binop op (← a.val) (← b.val)⟩
  if op == .eq || op == .ne then
    let a ← infer vars a .any
    return result .bool a (← infer vars b (.ty a.ty))
  let hint ← x.int?
  let a ← infer vars a (.ofTy? (hint.map .int))
  let t := (a.ty.int? <|> hint).getD .int
  let b ← infer vars b (.ofTy? (hint.map fun _ => .int (if op.isShift then { t with signed := false } else t)))
  let int? (r : Checked) : Infer (Option IntTy) := (Expect.ty r.ty).int?
  let t' := op.operandTy (← int? a) (← int? b)
  let a ← coerce a (.int t)
  let b ← coerce b (.int t')
  return result (if op.isArith then .int t' else .bool) a b

/-- Check both branches of a condition. -/
private partial def branches (vars : Vars n) (vars' : Vars m) (yes : Vars n → Check procs Checked)
    (no : Vars m → Check procs Checked) : Check procs (Checked × Checked) :=
  withoutEffects "a branch" do
    let base ← getFlow
    let a ← yes vars
    let after ← getFlow
    setFlow base
    let b ← no vars'
    merge base [after, ← getFlow]
    return (a, b)

private partial def singleton (vars : Vars n) (sp : Span) (e : Exp procs n) (pf : Option (Exp procs n))
    (x : Expect) : Check procs Checked := do
  let r ← infer vars e (.ofTy? (← x.eval?))
  let v ← expectPure e.span r.val
  let some pf := pf | return ⟨sp, .sn v r.ty, .ok v⟩
  let known ← match x with
    | .sn e _ => pure e
    | _ => newExpr sp
  proof vars pf (.pure (.binop .eq v known))
  return ⟨sp, .sn known r.ty, .ok v⟩

private partial def list (vars : Vars n) (sp : Span) (es : List (Exp procs n)) (x : Expect) :
    Check procs Checked := do
  let sized (k : Nat) (r : Check procs Checked) : Check procs Checked := do
    if ← expectArgs sp k es.length then r else return failed sp
  let checkAll (ts : List Ty) : Check procs (Except Span (List Pure)) := do
    let rs ← (es.zip ts).mapM fun (e, t) => check vars e t
    return rs.mapM (m := Except Span) (·.val)
  let tuple (t : Ty) (ts : List Ty) : Check procs Checked := return ⟨sp, t, (← checkAll ts).map .list⟩
  match ← x.eval? with
  | some .unit | some .true => sized 0 (return ⟨sp, .unit, .ok .unit⟩)
  | some t@(.array elem size) =>
    let t' : Ty := .array elem (.int es.length)
    let .int k ← eval size | mismatch sp t' t .equal; return failed sp
    sized k.toNat do return ⟨sp, t', (← checkAll (es.map fun _ => elem)).map .array⟩
  | some t@(.list ts) => sized ts.length (tuple t ts)
  | some t@(.and ts) => sized ts.length do
    let mut val := none
    for (e, t) in es.zip ts do
      let r ← check vars e t
      let v ← expectPure r.span r.val
      if let some w := val then
        unless ← unify w v do
          errorAt sp do return s!"And introduction expression mismatch:\n  {← Show.expr w}\n!=\n  {← Show.expr v}\n\
            Note: and-intro requires all expressions evaluate to the same value"
      else val := some v
    return match val with
      | some v => ⟨sp, t, .ok v⟩
      | none => ⟨sp, .unit, .ok .unit⟩
  | some t@(.struct fields) => sized (Arg.count fields) do
    let (vals, _) ← checkArgs sp es fields fun e _ t => return (← check vars e t).val
    return ⟨sp, t, (vals.mapM (m := Except Span) id).map .list⟩
  | some (.sn ..) => sized 2 <| match es with
    | [e, pf] => singleton vars sp e (some pf) x
    | _ => return failed sp
  | some (.own _) | some (.shr ..) => throwAt sp "MMC: the constructor of a pointer is not supported by mm0-lean"
  | some .error => return failed sp
  | _ =>
    let ts ← es.mapM fun e => newTy e.span
    tuple (.list ts) ts

/-- Check an expression that has to be an array. -/
private partial def array (vars : Vars n) (sp : Span) (e : Exp procs n) (t : Ty) (size : Pure) :
    Check procs Checked := do
  let t := .array t size
  let r ← infer vars e (.ty t)
  let r := match r.ty with
    | .ref _ _ => { r with span := sp, ty := r.ty.stripRef }
    | _ => r
  coerce r t

/-- Check a proof that an index is in the bounds of an array. Without a proof, this is checked at runtime. -/
private partial def inBounds (vars : Vars n) (sp : Span) (size : Pure) (pf : OptExp procs n)
    (bound : Infer Pure) : Check procs Bool := do
  match pf with
  | .some pf => proof vars pf (.pure (← bound)); return true
  | .none =>
    cannotCompile "it contains a bounds check"
    return (← synthesize sp size .nat).isSome

/-- Follow a pointer. -/
private partial def deref (vars : Vars n) (e : Exp procs n) : Check procs (Option (Ty × Place)) := do
  let r ← infer vars e .any
  match (← evalTy r.ty).ty with
  | .addr p =>
    if let some t ← placeTy? p then return some (t, p)
    errorAt r.span (return "Expected a place expression")
  | .error => pure ()
  | _ => mismatch r.span r.ty (.addr .error) .equal
  return none

/-- Find the type of a place. -/
partial def place (vars : Vars n) (e : Exp procs n) : Check procs CheckedPlace := do
  let .mk sp kind := e
  let failed : CheckedPlace := ⟨sp, .error, .ok .error⟩
  let array? (a : Exp procs n) : Check procs (Option (CheckedPlace × Ty × Ty × Pure)) := do
    let p ← place vars a
    match (← evalTy p.ty).ty with
    | t@(.array elem size) => return some (p, t, elem, size)
    | .error => return none
    | t => mismatch sp t (.array (← newTy sp) (← newExpr sp)) .equal; return none
  match kind with
  | .var i => return ⟨sp, (← getVar vars[i]).ty, .ok (.var vars[i])⟩
  | .index a i pf =>
    let some (p, t, elem, size) ← array? a | return failed
    let i ← check vars i .nat
    unless ← inBounds vars sp size pf (return .binop .lt (← expectPure i.span i.val) size) do return failed
    return ⟨sp, elem, return .index (← p.val) t (← i.val)⟩
  | .slice a i len pf =>
    let some (p, t, elem, size) ← array? a | return failed
    let i ← check vars i .nat
    let len ← check vars len .nat
    let n ← expectPure len.span len.val
    let bound : Infer Pure := return .binop .le (.binop .add (← expectPure i.span i.val) n) size
    unless ← inBounds vars sp size pf bound do return failed
    return ⟨sp, .array elem n, return .slice (← p.val) t (← i.val) n⟩
  | .deref e =>
    let some (t, p) ← deref vars e | return failed
    return ⟨sp, t, .ok p⟩
  | _ => errorAt sp (return "Expected a place expression"); return failed

/-- Check an assignment, given the variables that can change and the variables for their old values. The
result is whether there was no error. -/
private partial def assign (vars : Vars n) (sp : Span) (lhs rhs : Exp procs n) (old : List (VarId × VarId)) :
    Check procs Bool := do
  cannotCompile "it contains an assignment"
  let p ← place vars lhs
  let some (v, _) := path? (← expectPlace p.span p.val) | return false
  discard <| infer vars rhs (.ty p.ty)
  let l ← getVar v
  let some w := old.lookup v
    | errorAt sp do return s!"Missing 'with' clause for assignment. Try inserting \{... with {← Show.var v}}"
      return false
  discard <| addLocal w none l.ty
  let generation ← newGeneration
  modifyFlow fun f => { f with assigned := (v, generation) :: f.assigned.filter (·.1 != v) }
  return true

private partial def variant? (vars : Vars n) : Option (Variant (Exp procs n)) → Check procs (Option (Variant Pure))
  | none => return none
  | some (.down e) => return some (.down (← checkPure vars e .nat))
  | some (.upTo e inclusive bound) =>
    return some (.upTo (← checkPure vars e .signed) inclusive (← checkPure vars bound .signed))

/-- Check a proof that the variant decreases. -/
private partial def checkVariant (vars : Vars n) (s : Subst) (pf : Option (Exp procs n))
    (variant : Option (Variant Pure)) : Check procs Unit := do
  let some pf := pf | return
  let new (e : Pure) : Infer Pure := (Subst.expr pf.span e).run' s
  match variant with
  | none =>
    let message := "A (variant h) clause was provided to a function or label that does not declare a variant"
    errorAt pf.span (return message)
  | some (.down e) => proof vars pf (.pure (.binop .lt (← new e) e))
  | some (.upTo e inclusive bound) =>
    let e' ← new e
    proof vars pf (.pure (.binop .and (.binop .lt e e') (.binop (if inclusive then .le else .lt) e' bound)))

private partial def «while» (vars : Vars n) (sp : Span) (muts : List (Fin n))
    (variant : Option (Variant (Exp procs n))) (c : Exp procs n) (body : LoopBody procs n) (hasBreak : Bool) :
    Check procs Checked := do
  cannotCompile "it contains a loop"
  let muts := muts.map (vars[·])
  unless muts.isEmpty do
    let generation ← newGeneration
    modifyFlow fun f => { f with assigned := muts.map (·, generation) ++ f.assigned.filter (!muts.contains ·.1) }
  let variant ← variant? vars variant
  let base ← getFlow
  /- The body has the type `false`, because `mm0-rs` wants every path to end with `continue` or `break` -/
  modifyThe InferState fun s => { s with loops := { variant, exits := [] } :: s.loops }
  let c ← check vars c .bool
  let after ← getFlow
  let always ← match c.val with
    | .ok e => pure <| match ← eval e with
      | .bool b => some b
      | _ => none
    | _ => pure none
  let assume (v : VarId) : Check procs Unit := do
    let e ← expectPure c.span c.val
    discard <| addLocal v (some .unit) (.pure e)
    if always == some false then diverge
  match body with
  | .hyp h b =>
    let v ← fresh h
    assume v
    discard <| block (vars.push v) sp b (.ty .false)
  | .plain b =>
    if always.isSome then assume (← fresh "_")
    discard <| block vars sp b (.ty .false)
  let exits := (← getThe InferState).loops.head?.elim [] (·.exits)
  modifyThe InferState fun s => { s with loops := s.loops.tail }
  let changed := ((← getFlow) :: after :: exits).flatMap (·.assigned) |>.filterMap fun (v, generation) =>
    if base.assigned.lookup v == some generation || muts.contains v then none else some v
  unless changed.isEmpty do
    errorAt sp do return s!"While loop mutates a value without marking it as 'mut' in the loop header. \
      Try adding:\n  (mut {" ".intercalate (← changed.eraseDups.mapM Show.var)})"
    return failed sp
  let (t, diverged) : Ty × Bool := match c.val with
    | .ok e => if hasBreak then (.unit, false) else (.pure (.unop .not e), always == some true)
    | .error _ => (.unit, false)
  setFlow { after with diverged := after.diverged || diverged }
  return ⟨sp, t, .ok .unit⟩

/-- Check a call, and do it if this is possible. -/
private partial def call (vars : Vars n) (e : Exp procs n) (x : Expect) : Check procs Checked := do
  let .mk outer (.call sp name f sig tys args pf) := e | infer vars e x
  let tys ← tys.toList.mapM (type vars · none)
  let (params, variant, results) ← importing tys fun v => do
    let params ← sig.params.mapM v.arg
    let variant ← sig.variant.mapM fun
      | .down e => return .down (← v.expr e)
      | .upTo e inclusive bound => return .upTo (← v.expr e) inclusive (← v.expr bound)
    return (params, variant, ← sig.results.mapM v.arg)
  let (vals, s) ← checkArgs sp args.toList params fun e isMut t => do
    if isMut then
      let p ← place vars e
      return .ok (.addr (← expectPlace p.span p.val))
    else return (← check vars e t).val
  checkVariant vars s pf.toOption variant
  let mut s := s
  /- The new values of the parameters that change -/
  if !sig.outs.isEmpty then
    let generation ← newGeneration
    for (i, r) in sig.outs.zip results do
      let (r, s') ← (Subst.arg sp r : StateT Subst Infer Arg).run s
      let some (.ok (.addr p)) := vals[i]? | return failed outer
      let some (v, path) := path? p | return failed outer
      let w ← freshLike r.pat.var
      discard <| addLocal w none (← getVar v).ty
      let (_, new) := path.foldl (fun (whole, new) (get, set) => (get whole, set whole new)) (.var v, .var w)
      s := (s'.addFree (.ok new)).insert r.pat.var (.ok new)
    modifyFlow ({ · with generation })
  let (results, _) ← ((results.drop sig.outs.length).mapM (Subst.arg sp) : StateT Subst Infer (List Arg)).run s
  let t : Ty := match results with
    | [] => .unit
    | [r] => if r.val.isSome then .unit else r.ty
    | rs => .struct rs
  runCall f vals
  let t ← if t == .false then do diverge; pure (x.ty?.getD t) else pure t
  let value : Value := if sig.isFunc then do return .call name tys (← vals.mapM id) else .error sp
  return ⟨outer, t, value⟩
where
  runCall (f : Callee procs) (args : List Value) : Check procs Unit := do
    let number? (e : Value) : Infer (Option UInt32) := do
      let .ok e := e | return none
      let .int n ← eval e | return none
      return some n.toNat.toUInt32
    match f, args with
    | .proc f, _ => modifyThe (Array (Op procs)) (·.push (.call f))
    | .syscall .write, [fd, count, _, p] =>
      let some fd ← number? fd | notConstant
      let some count ← number? count | notConstant
      let some v ← stored? p | cannotCompile "a system call uses something that is not a constant array of bytes"
      modifyThe (Array (Op procs)) (·.push (.write fd count v))
    | _, _ => cannotCompile "it contains a system call other than 'sys_write'"
  notConstant := cannotCompile "a system call uses a number that is not constant"
  /-- The variable with the array that a pointer refers to. -/
  stored? (p : Value) : Check procs (Option VarId) := do
    let .ok p := p | return none
    let .addr (.var v) ← eval p | return none
    return (← getThe (Array (Op procs))).findSome? fun
      | .array w _ => if v == w then some v else none
      | _ => none

/- Types -/

/-- Check a type, given the type that is used if it has to be inferred. -/
partial def type (vars : Vars n) (t : TyExp procs n) (expected : Option Ty) : Check procs Ty := do
  let any (t : TyExp procs n) := type vars t none
  let value (e : Exp procs n) (x : Expect) : Check procs (Pure × Ty) := do
    let r ← infer vars e x
    return (← expectPure e.span r.val, r.ty)
  match t with
  | .const t => return t
  | .infer sp => expected.elim (newTy sp) pure
  | .array t size => return .array (← any t) (← value size (.ty .nat)).1
  | .unary mk t => return mk (← any t)
  | .reference mk t =>
    let l ← newLifetime default
    return mk l (← any t)
  | .binary mk s t => return mk (← any s) (← any t)
  | .nary mk ts => return mk (← ts.toList.mapM any)
  | .addr e =>
    let p ← place vars e
    return .addr (← expectPlace p.span p.val)
  | .sn e =>
    let (e, t) ← value e .any
    return .sn e t
  | .struct ps =>
    let (_, args) ← params vars ps
    return .struct (← closeArgs args)
  | .all ps t =>
    let (vars, ps) ← patterns vars ps (.one none)
    let t ← type vars t none
    ps.foldrM (fun (p, _) t => return .all (← closePat p) t) t
  | .ite c s t => return .ite (← checkPure vars c .bool) (← any s) (← any t)
  | .pure e => return .pure (← checkPure vars e .bool)
  | .hasTy e t => return .hasTy (← value e .any).1 (← any t)
  | .user sp x d tys args =>
    let tys ← tys.toList.mapM any
    let ps ← importing tys fun v => d.params.mapM v.arg
    let (vals, _) ← checkArgs sp args.toList ps fun e _ t => return (← check vars e t).val
    return .user x tys (← vals.mapM (expectPure sp ·))
  | .failed => modifyThe InferState fun s => { s with hasErrors := true }; return .error

/-- Check a pattern, where the value and type can be known. This also returns the value that the variables
of the pattern represent. -/
private partial def pattern {m n} : (vars : Vars m) → PatExp procs m n → (names : Vars n) →
    (e : Option Pure) → (t : Option Ty) → Check procs (OpenPat × Option Pure)
  | _, .name sp x _, names, e, t => do
    let v := names.back
    let t ← t.elim (newTy sp) pure
    return (← openPat sp v e t (.name x), some (.var v))
  | vars, .typed p t', names, e, t => do
    let t' ← type vars t' t
    let (p', v) ← pattern vars p names e (some t')
    if let some t := t then
      let .mk sp _ l _ := p'
      if (← relate sp e t t' .subtype).isSome then
        return (← openPat sp (← freshLike l.var) none t (.error p'), none)
    return (p', v)
  | vars, .tuple sp ps, names, e, t => do
    let t ← t.elim (newTy sp) pure
    let v := names.back
    let names := names.pop
    let (kind, val) ← show Check procs (OpenKind × Option Pure) from do
      match ← matchTuple sp ps.length t with
      | .unknown => return (.tuple ((← patternsWith vars ps names (some (.one none))).map (·.1)), none)
      | .parts k parts =>
        let ps ← patternsWith vars ps names (some parts)
        return (.tuple (ps.map (·.1)), k.build? (ps.map (·.2)))
      | .fail report =>
        let ps := (← patternsWith vars ps names (some (.one none))).map (·.1)
        let t' := .list (ps.map (·.ty))
        if report then errorAt sp do return s!"Failed to pattern match type\n  {← Show.ty t}\n \
          with the given pattern of type\n  {← Show.ty t'}"
        return (.error (← openPat sp (← fresh "_") none t' (.tuple ps)), some .error)
    return (← openPat sp v e t kind, val)

/-- Check patterns whose variables have been created. -/
private partial def patternsWith {m n} : (vars : Vars m) → PatExps procs m n → (names : Vars n) →
    Option Parts → Check procs (List (OpenPat × Option Pure))
  | _, .nil, _, _ => return []
  | vars, .cons (m := k) p ps, names, parts => do
    let names' : Vars k := restrict names (PatExp.le.go ps)
    let t ← parts.bindM (Parts.ty? ·)
    let (p', v) ← pattern vars p names' none t
    let .mk sp .. := p'
    let parts ← match parts, v with
      | some parts, some v => some <$> (parts.next sp v : Infer Parts)
      | _, _ => pure none
    return (p', v) :: (← patternsWith names' ps names parts)

/-- Create the variables of patterns, and check them. -/
private partial def patterns {m n} (vars : Vars m) (ps : PatExps procs m n) (parts : Parts) :
    Check procs (Vars n × List (OpenPat × Option Pure)) := do
  let names ← bindPat.bindPats vars ps
  return (names, ← patternsWith vars ps names (some parts))

/-- Check parameters or fields. -/
private partial def params {m n} : Vars m → Params procs m n → Check procs (Vars n × List OpenArg)
  | vars, .nil => return (vars, [])
  | vars, .arg sp attr p rest => do
    let names ← bindPat vars p
    let t ← (attr.global?.filter fun _ => p matches .name ..).mapM (importTy ·)
    let t ← if attr.isMut then pure (some (.ref .extern (← t.elim (newTy sp) pure))) else pure t
    let (pat, _) ← pattern vars p names none t
    let (vars, rest) ← params names rest
    return (vars, { isMut := attr.isMut, pat, val := none } :: rest)
  | vars, .let _ attr p e rest => do
    let names ← bindPat vars p
    let before := (← getFlow).locals
    let (pat, _) ← pattern vars p names none none
    let after := (← getFlow).locals
    setLocals before
    let val ← checkPure vars e pat.ty
    setLocals after
    discard <| synthesize? e.span val
    let (vars, rest) ← params names rest
    return (vars, { isMut := attr.isMut, pat, val := some val } :: rest)

/- Blocks -/

/-- Check a block, where the value is `none` if it has an effect. -/
partial def block (vars : Vars n) (sp : Span) (b : Block procs n) (x : Expect) : Check procs (Ty × Value) := do
  let base ← getFlow
  let t ← match x.ty? with
    | some t => pure t
    | none => if hasValue b then newTy sp else pure .unit
  let v ← statements vars b t
  merge base [← getFlow]
  return (t, v)
where
  hasValue {n} : Block procs n → Bool
    | .done e => e.toOption.isSome
    | .effect _ b | .assign _ _ _ _ b | .let _ _ b => hasValue b

private partial def statements (vars : Vars n) (b : Block procs n) (t : Ty) : Check procs Value := do
  match b with
  | .done .none => return .ok .unit
  | .done (.some e) => return (← coerce (← statement vars e (.ty t)) t).val
  | .effect e rest =>
    discard <| statement vars e .any
    statements vars rest t
  | .assign sp lhs rhs old rest =>
    let olds ← old.toArray.toVector.mapM fun (x, _) => (fresh x : Infer VarId)
    discard <| assign vars sp lhs rhs ((old.zip olds.toList).map fun ((_, i), v) => (vars[i], v))
    statements ((vars ++ olds).cast (by simp)) rest t
  | .let p rhs rest =>
    let names ← bindPat vars p
    let before := (← getFlow).locals
    let (lhs, _) ← pattern vars p names none none
    setLocals before
    let r ← statement vars rhs (.ty lhs.ty)
    let r' ← coerce r lhs.ty
    let val := if r'.ty matches .error && !(r.ty matches .error) then some .error else r'.val.toOption
    /- Check the pattern again, because more is known about its type -/
    let (lhs, _) ← pattern vars p names val (some r'.ty)
    if let some bytes ← bytes? r'.ty val then
      modifyThe (Array (Op procs)) (·.push (.array lhs.local.var bytes))
    let v ← statements names rest t
    discard <| closePat lhs
    return v
where
  /-- An expression whose effects can happen. -/
  statement {n} (vars : Vars n) (e : Exp procs n) (x : Expect) : Check procs Checked :=
    match e with
    | .mk _ (.call ..) => call vars e x
    | _ => infer vars e x
  /-- The contents of an array of bytes. -/
  bytes? (t : Ty) (v : Option Pure) : Infer (Option (List UInt8)) := do
    let some v := v | return none
    let .array elem _ := (← evalTy t).ty | return none
    let .int ⟨_, some 8⟩ := (← evalTy elem).ty | return none
    let .array es ← eval v | return none
    return (← es.mapM eval).mapM fun
      | .int n => some (n % 256).toNat.toUInt8
      | _ => none

end

/-! ### Items -/

/-- Find where the arrays are stored. -/
private def assemble (arrays : List (VarId × Fin n)) : List (Op procs) → Code procs n
  | [] => .done
  | .array v bytes :: ops =>
    .array bytes (assemble ((v, Fin.last n) :: arrays.map fun (v, i) => (v, i.castSucc)) ops)
  | .write fd count v :: ops => match arrays.lookup v with
    | some i => .write fd count i (assemble arrays ops)
    | none => assemble arrays ops
  | .call f :: ops => .call f (assemble arrays ops)

/-- Check the results of a procedure, where the first ones are new values of parameters. -/
private def results (vars : Vars n) (params : List OpenArg) : Results procs n →
    Check procs (List Nat × List OpenArg)
  | .out o rest => do
    let t ← match o.ty with
      | some t => type vars t none
      | none => match params[o.param]? with
        | some a => (Subst.ty a.pat.1 a.pat.ty : StateT Subst Infer Ty).run' {}
        | none => pure .error
    let v ← fresh o.name
    let pat ← openPat o.span v none t (.name o.name)
    let (outs, rs) ← results (vars.push v) params rest
    return (o.param :: outs, { isMut := false, pat, val := none } :: rs)
  | .rest rs => return ([], (← Check.params vars rs).2)

/-- Check a procedure. The first result is its type, and the second one checks the body. -/
private def procedure (sp : Span) : ProcExp procs → Check procs (Signature × Check procs Unit)
  | .mk isFunc tyParams ps rs variant body => do
    let (vars, ps) ← params #v[] ps
    let (outs, rs) ← results vars ps rs
    let rs ← closeArgs rs
    let before := (← getFlow).locals
    let variant ← variant? vars variant
    let ps ← closeArgs ps
    let v := exporting ()
    let variant ← variant.mapM fun
      | .down e => return .down (← v.expr e)
      | .upTo e inclusive bound => return .upTo (← v.expr e) inclusive (← v.expr bound)
    let sig := { isFunc, tyParams, outs, variant, params := ← ps.mapM (v.arg ·), results := ← rs.mapM (v.arg ·) }
    return (sig, do
      setLocals before
      if tyParams != 0 || !ps.isEmpty then cannotCompile "it has parameters"
      if !rs.isEmpty then cannotCompile "it returns a value"
      let t : Ty := match rs with
        | [] => .unit
        | [r] => r.ty
        | rs => .struct rs
      withReader (fun d : Decls => { d with results := some rs }) do discard <| block vars sp body (.ty t))

/-- Check the declaration of a constant or global variable. -/
private def declaration (sp : Span) (isConst : Bool) (p : PatExp procs 0 n) (rhs : Exp procs 0) :
    Check procs (Item procs) := do
  let (p, _) ← pattern #v[] p (← bindPat #v[] p) none none
  setLocals []
  let rhs ← if isConst then checkPure #v[] rhs p.ty else do
    discard <| check #v[] rhs p.ty
    pure .error
  let .mk _ t (.name _) := ← closePat p | throwAt sp "MMC: a pattern in a declaration is not supported by mm0-lean"
  let v := exporting ()
  if !isConst then return .global (← v.ty t)
  return .const { ty := ← v.ty (← evalTy t).toTy, value := ← v.expr rhs }

/-- Check an item. The result is a signature for a procedure that can be compiled. -/
def item (sp : Span) : ItemExp procs → Check procs (Signature ⊕ Item procs)
  | .proc syscall p => do
    let (sig, checkBody) ← procedure sp p
    if let some i := syscall then return .inr (.syscall i sig)
    checkBody
    return .inl sig
  | .decl isConst p rhs => .inr <$> declaration sp isConst p rhs
  | .type tyParams ps t => do
    let (vars, ps) ← params #v[] ps
    let t ← type vars t none
    let ps ← closeArgs ps
    let v := exporting ()
    return .inr (.type { tyParams, params := ← ps.mapM (v.arg ·), value := ← v.ty t })

/-- Run the type checker, and report the errors. The result also says if there was no error. -/
def run (program : Program procs) (x : Check procs α) : Elab (α × Bool × Except String (Code procs 0)) := do
  let decls : Decls := {
    const? := fun x => match program.find? x with
      | some (_, .const c) => some c
      | _ => none
    type? := fun x => match program.find? x with
      | some (_, .type t) => some t
      | _ => none }
  let ((a, ops), st) ← StateRefT'.run (ReaderT.run (StateRefT'.run x #[]) decls) {}
  let errors := if !st.errors.isEmpty || st.hasErrors then st.errors else
    /- `mm0-rs` crashes in this case -/
    (st.solution.tys.toList.find? fun m => m.required && isUnknown st.solution m).toArray.map fun m =>
      { span := m.span, message := return "Can't infer type" }
  let messages : Show (Array Diagnostic) := errors.mapM fun e =>
    return .error e.span (← e.message) (related := e.related)
  for e in ((messages.run st.solution).run {}).1 do report e
  return (a, errors.isEmpty && !st.hasErrors, st.uncompiled.elim (.ok (assemble [] ops.toList)) .error)
where
  isUnknown (s : Solution) (m : MVar Ty) : Bool :=
    match m.value with
    | .unassigned => true
    | .link i => (s.tys.find? i).isNone
    | .value _ => false

end Check

end MM0.Mmc
