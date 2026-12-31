import MM0.Elab.Monad
import MM0.Mmc.Program

/-! Metavariables, evaluation and unification of the types of MMC programs. -/

namespace MM0.Mmc

/-! ### The state -/

inductive MVarValue (α : Type) where
  | unassigned
  | link (i : Nat)
  | value (a : α)

structure MVar (α : Type) where
  span : Span
  /-- Is it an error if this has no value in the end? -/
  required : Bool := false
  value : MVarValue α := .unassigned

abbrev MVars (α : Type) := Array (MVar α)

namespace MVars

/-- Follow the links to other metavariables. -/
partial def root (ms : MVars α) (i : Nat) : Nat :=
  match ms[i]? with
  | some { value := .link j, .. } => ms.root j
  | _ => i

def find? (ms : MVars α) (i : Nat) : Option α :=
  match ms[ms.root i]? with
  | some { value := .value a, .. } => some a
  | _ => none

def set' (ms : MVars α) (i : Nat) (v : MVarValue α) : MVars α := ms.modify (ms.root i) ({ · with value := v })

def assign (ms : MVars α) (i : Nat) (a : α) : MVars α := ms.set' i (.value a)

def link (ms : MVars α) (i j : Nat) : MVars α :=
  let j := ms.root j
  if ms.root i == j then ms else ms.set' i (.link j)

end MVars

/-- The metavariables, and the names of variables. -/
structure Solution where
  names : Std.HashMap VarId Atom := ∅
  lifetimes : MVars Lifetime := #[]
  exprs : MVars Pure := #[]
  tys : MVars Ty := #[]

/-- A variable in the context, where the value is the variable itself if it is not known. -/
structure Local where
  var : VarId
  ty : Ty
  val : Pure

/-- What is known at a point of the program. -/
structure Flow where
  /-- The variables in scope, with the most recent one first. -/
  locals : List Local := []
  /-- A number that is different after a call that changes variables. -/
  generation : Nat := 0
  /-- When variables were assigned. Like in `mm0-rs`, this does not change what is known about them. -/
  assigned : List (VarId × Nat) := []
  /-- Is it impossible to get here? -/
  diverged : Bool := false

/-- The numbers of variables and metavariables in messages, in the order in which they are printed. -/
structure Numbering where
  lifetimes : Array Nat := #[]
  exprs : Array Nat := #[]
  tys : Array Nat := #[]
  vars : List (Atom × Array VarId) := []

/-- Messages are printed at the end, when more metavariables have a value. -/
abbrev Show := ReaderT Solution (StateM Numbering)

structure TypeError where
  span : Span
  message : Show String
  related : List (FileSpan × String) := []

/-- A loop around an expression. -/
structure Loop where
  variant : Option (Variant Pure)
  /-- What is known at the points where the loop ends. -/
  exits : List Flow

/-- What names refer to. -/
structure Decls where
  const? : Atom → Option ConstDecl
  type? : Atom → Option TypeDecl
  /-- The results of the current procedure. -/
  results : Option (List Arg) := none

structure InferState where
  solution : Solution := {}
  flow : Flow := {}
  /-- A number for the next generation. -/
  generation : Nat := 1
  loops : List Loop := []
  errors : Array TypeError := #[]
  /-- Does the program use something with an error that was already reported? -/
  hasErrors : Bool := false
  /-- Why it is impossible to compile this procedure. -/
  uncompiled : Option String := none

abbrev Infer := ReaderT Decls (StateRefT InferState Elab)

instance : Inhabited (Infer α) := ⟨fun _ _ => default⟩

/-! ### Printing -/

namespace Show

private def number (get : Numbering → Array Nat) (set : Numbering → Array Nat → Numbering) (i : Nat) : Show Nat :=
  modifyGet fun s =>
    match (get s).idxOf? i with
    | some k => (k, s)
    | none => ((get s).size, set s ((get s).push i))

/-- The name of a variable, with a number if it is not the first one with this name. -/
def var (v : VarId) : Show String := do
  let x := (← read).names[v]?.getD "_"
  let k ← number (fun s => (s.vars.lookup x).getD #[])
    (fun s vs => { s with vars := (x, vs) :: s.vars.filter (·.1 != x) }) v
  return if x == "_" then s!"_{k + 1}" else if k == 0 then x else s!"{x}_{k}"

private partial def lifetime : Lifetime → Show String
  | .extern => return "extern"
  | .place v => var v
  | .mvar i => do
    if let some l := (← read).lifetimes.find? i then return ← lifetime l
    return s!"'{← number (·.lifetimes) ({ · with lifetimes := · }) i}"

mutual

partial def expr : Pure → Show String
  | .unit => return "()"
  | .var v => var v
  | .const x => return x
  | .bool b => return toString b
  | .int n => return toString n
  | .unop (.as t) e => return s!"\{{← expr e} as {t}}"
  | .unop op e => return s!"({op} {← expr e})"
  | .binop op a b => return s!"\{{← expr a} {op} {← expr b}}"
  | .list es | .array es => app "list" [] es
  | .index a i => app "index" [] [a, i]
  | .slice a i n => app "slice" [] [a, i, n]
  | .proj e i => return s!"({← expr e} . {i})"
  | .updateIndex a i v => app "update-index" [] [a, i, v]
  | .updateSlice a i n v => app "update-slice" [] [a, i, n, v]
  | .updateProj e i v => return s!"(update-proj {← expr e} {i} {← expr v})"
  | .addr p => return s!"(& {← expr p.toPure})"
  | .sizeof t => app "sizeof" [t] []
  | .mm0 _ e vars => template vars e
  | .call f ts es => app f ts es
  | .ite c t e => app "if" [] [c, t, e]
  | .mvar i => do
    if let some e := (← read).exprs.find? i then return ← expr e
    return s!"?{alphanumber (← number (·.exprs) ({ · with exprs := · }) i)}"
  | .error => return "??"

private partial def app (f : String) (ts : List Ty) (es : List Pure) : Show String :=
  return s!"({" ".intercalate (f :: (← ts.mapM ty) ++ (← es.mapM expr))})"

private partial def template (vars : List Pure) : Template → Show String
  | .const s => return s
  | .var i => (vars[i]?).elim (return "??") expr
  | .app t es => return s!"({" ".intercalate (t :: (← es.mapM (template vars)))})"

partial def ty : Ty → Show String
  | .param i => return toString i
  | .unit => return "()"
  | .true => return "true"
  | .false => return "false"
  | .bool => return "bool"
  | .input => return "Input"
  | .output => return "Output"
  | .int t => return toString t
  | .array t n => return s!"(array {← ty t} {← expr n})"
  | .own t => app "own" [t] []
  | .shr l t => return s!"(& {← lifetime l} {← ty t})"
  | .ref l t => return s!"(ref {← lifetime l} {← ty t})"
  | .addr p => app "&sn" [] [p.toPure]
  | .sn e t => return s!"(sn \{{← expr e}: {← ty t}})"
  | .list [] => return "(list )"
  | .list ts => app "list" ts []
  | .struct fields => return s!"(struct{String.join (← fields.mapM fun a => return s!" \{{← arg a}}")})"
  | .all p t => return s!"A. {← pat p} {← ty t}"
  | .imp s t => return s!"({← ty s} -> {← ty t})"
  | .wand s t => return s!"({← ty s} -* {← ty t})"
  | .and ts => return s!"({" /\\ ".intercalate (← ts.mapM ty)})"
  | .or ts => return s!"({" \\/ ".intercalate (← ts.mapM ty)})"
  | .ite c s t => return s!"(if {← expr c} {← ty s} {← ty t})"
  | .ghost t => app "ghost" [t] []
  | .uninit t => app "?" [t] []
  | .moved t => return s!"|{← ty t}|"
  | .pure e => expr e
  | .hasTy e t => return s!"[{← expr e}: {← ty t}]"
  | .user x ts es => app x ts es
  | .mvar i => do
    if let some t := (← read).tys.find? i then return ← ty t
    return s!"?{(alphanumber (← number (·.tys) ({ · with tys := · }) i)).toUpper}"
  | .error => return "??"

private partial def pat : Pat → Show String
  | .mk v _ (.name _) => var v
  | .mk _ _ (.error p) => return s!"??{← pat p}"
  | .mk _ _ (.tuple _ ps) => return s!"({" ".intercalate (← ps.mapM pat)})"

private partial def arg (a : Arg) : Show String := do
  let decl := s!"{← pat a.pat}: {← ty a.ty}"
  return ← a.val.elim (return decl) fun e => return s!"{decl} := {← expr e}"

end

/-- The variables in scope and their values. -/
def flow (f : Flow) : Show String :=
  String.join <$> f.locals.reverse.mapM fun l => do
    let decl := s!"{← var l.var}: {← ty l.ty}"
    if l.val == .var l.var then return s!"{decl}\n"
    return s!"{decl} := {← expr l.val}\n"

end Show

/-! ### Basic operations -/

namespace Infer

def errorAt (span : Span) (message : Show String) (related : List (FileSpan × String) := []) : Infer Unit :=
  modify fun s => { s with errors := s.errors.push { span, message, related } }

/-- The value of an expression, or the position of the part that is not pure. -/
abbrev Value := Except Span Pure

def impure (sp blame : Span) : Infer Unit := do
  errorAt sp (return "Expected a pure expression") [(← fileSpan blame, "Needed for this operation")]

def expectPure (sp : Span) : Value → Infer Pure
  | .ok e => return e
  | .error blame => do impure sp blame; return .error

def cannotCompile (reason : String) : Infer Unit :=
  modify fun s => { s with uncompiled := s.uncompiled <|> some reason }

def modifySolution (f : Solution → Solution) : Infer Unit := modify fun s => { s with solution := f s.solution }
def modifyFlow (f : Flow → Flow) : Infer Unit := modify fun s => { s with flow := f s.flow }
def getFlow : Infer Flow := return (← get).flow
def setFlow (f : Flow) : Infer Unit := modify ({ · with flow := f })
def setLocals (ls : List Local) : Infer Unit := modifyFlow ({ · with locals := ls })
def diverge : Infer Unit := modifyFlow ({ · with diverged := true })

/-- Give a name to a variable. -/
def nameVar (v : VarId) (x : Atom) : Infer VarId := do
  modifySolution fun s => { s with names := s.names.insert v x }
  return v

def fresh (x : Atom) : Infer VarId := do nameVar (← newId) x

def freshLike (v : VarId) : Infer VarId := do fresh ((← get).solution.names[v]?.getD "_")

def newTy (span : Span) (required : Bool := false) : Infer Ty :=
  modifyGet fun s => (.mvar s.solution.tys.size, { s with solution.tys := s.solution.tys.push { span, required } })

def newExpr (span : Span) : Infer Pure :=
  modifyGet fun s => (.mvar s.solution.exprs.size, { s with solution.exprs := s.solution.exprs.push { span } })

def newLifetime (span : Span) : Infer Lifetime :=
  modifyGet fun s =>
    (.mvar s.solution.lifetimes.size, { s with solution.lifetimes := s.solution.lifetimes.push { span } })

def newGeneration : Infer Nat := modifyGet fun s => (s.generation, { s with generation := s.generation + 1 })

/-- Add a variable to the context. -/
def addLocal (var : VarId) (val : Option Pure) (ty : Ty) : Infer Local := do
  let l := { var, ty, val := val.getD (.var var) }
  modifyFlow fun f => { f with locals := l :: f.locals }
  return l

def getVar (v : VarId) : Infer Local :=
  return ((← getFlow).locals.find? (·.var == v)).getD ⟨v, .error, .error⟩

/-! ### Substitution -/

/-- Values for variables, and the variables that would be captured by a binder with the same name. -/
structure Subst where
  values : List (VarId × Value) := []
  free : List VarId := []

namespace Subst

def insert (s : Subst) (v : VarId) (e : Value) : Subst := { s with values := (v, e) :: s.values.filter (·.1 != v) }

def addFree (s : Subst) (e : Value) : Subst := { s with free := (e.toOption.elim [] Pure.vars) ++ s.free }

end Subst

/-- The variable that a place is a part of. -/
private def origin? : Pure → Option VarId
  | .var v => some v
  | .index a _ | .slice a _ _ | .proj a _ => origin? a
  | _ => none

private def substVar (sp : Span) (v : VarId) : StateT Subst Infer (Option Pure) := do
  match (← get).values.lookup v with
  | some (.ok e) => return some e
  | some (.error blame) =>
    impure blame sp
    modify (·.insert v (.ok .error))
    return some .error
  | none => return none

private def uninferred (sp : Span) : Infer Unit :=
  errorAt sp (return "Can't infer type, try inserting a type ascription")

/-- Apply a substitution. All metavariables must have a value at this point. -/
private partial def substVisitor (sp : Span) : Unit → Visitor (StateT Subst Infer) := fun _ => {
  var := fun v => return (← substVar sp v).getD (.var v)
  place := fun v => return match ← substVar sp v with
    | some (.addr p) => p
    | _ => .error
  lifetime := fun
    | .extern => return some .extern
    | .place v => do
      let some e ← substVar sp v | return some (.place v)
      if let some v := origin? e then return some (.place v)
      match e with
      | .error => pure ()
      | .mvar _ => uninferred sp
      | _ => errorAt sp (return "Expected a place expression")
      return none
    | .mvar i => do
      let ms := (← getThe InferState).solution.lifetimes
      if let some l := ms.find? i then return ← (substVisitor sp ()).lifetime l
      return some (← newLifetime ((ms[i]?.map (·.span)).getD sp))
  mvar := fun i => do
    let ms := (← getThe InferState).solution.exprs
    if let some e := ms.find? i then return ← (substVisitor sp ()).expr e
    uninferred ((ms[i]?.map (·.span)).getD sp)
    modifySolution fun s => { s with exprs := s.exprs.assign i .error }
    return .error
  tyMVar := fun i => do
    let ms := (← getThe InferState).solution.tys
    if let some t := ms.find? i then return ← (substVisitor sp ()).ty t
    uninferred ((ms[i]?.map (·.span)).getD sp)
    modifySolution fun s => { s with tys := s.tys.assign i .error }
    return .error
  bind := fun v _ => do
    let w ← if (← get).free.contains v then
        let w ← freshLike v
        modify (·.insert v (.ok (.var w)))
        pure w
      else pure v
    modify fun s => { s with free := w :: s.free }
    return w
  inScope := fun x => do
    let s ← get
    let r ← x
    set s
    return r }

def Subst.expr (sp : Span) (e : Pure) : StateT Subst Infer Pure := (substVisitor sp ()).expr e
def Subst.ty (sp : Span) (t : Ty) : StateT Subst Infer Ty := (substVisitor sp ()).ty t
def Subst.arg (sp : Span) (a : Arg) : StateT Subst Infer Arg := (substVisitor sp ()).arg a

/-- The part of a value that a part of a pattern refers to. -/
private def TupleKind.proj (sp : Span) (k : TupleKind) (e : Pure) (size i : Nat) : Infer Pure := do
  match k, e with
  | .unit, _ => return .unit
  | .sn, _ => return if i == 0 then e else .unit
  | .own, _ => if i == 0 then expectPure sp (.error sp) else return e
  | .and, _ => return e
  | .list, .list es | .struct, .list es | .array, .array es =>
    return if es.length == size then es[i]?.getD .error else .proj e i
  | _, _ => return .proj e i

/-- Replace the variables of a pattern. -/
private partial def Subst.pushRaw (sp : Span) (p : Pat) (e : Value) : StateT Subst Infer Unit := do
  match p.kind with
  | .name _ => pure ()
  | .error p => pushRaw sp p e
  | .tuple k ps =>
    for (p, i) in ps.iter.zip (0...*).iter do
      let e ← match e with
        | .ok e => .ok <$> (TupleKind.proj sp k e ps.length i : Infer Pure)
        | e => pure e
      pushRaw sp p e
  modify (·.insert p.var e)

def Subst.push (sp : Span) (p : Pat) (e : Value) : StateT Subst Infer Unit := do
  modify (·.addFree e)
  pushRaw sp p e

/-- Use the definition of a name between arguments. -/
def Subst.define (sp : Span) (p : Pat) (e : Pure) : StateT Subst Infer Unit := do
  pushRaw sp p (.ok (← expr sp e))

/-! ### Declarations -/

/-- Give new names to the variables that are bound in a declaration. The type parameters are replaced. -/
def importing (tys : List Ty) (f : Visitor (StateT (List (VarId × VarId)) Infer) →
    StateT (List (VarId × VarId)) Infer α) : Infer α :=
  (·.1) <$> StateT.run (s := []) (f {
    var := fun v => return ((← get).lookup v).elim .error .var
    /- `mm0-rs` does not rename places, so they do not refer to anything -/
    place := fun _ => return .error
    param := fun i => return tys[i]?.getD .error
    bind := fun v x => do
      let w ← fresh x
      modify ((v, w) :: ·)
      return w })

def importTy (t : Ty) : Infer Ty := importing [] (·.ty t)
def importExpr (e : Pure) : Infer Pure := importing [] (·.expr e)

/-- Remove metavariables. It is an error if they do not have a value. -/
partial def exporting : Unit → Visitor Infer := fun _ => {
  lifetime := fun
    | .mvar i => do
      if let some l := (← get).solution.lifetimes.find? i then return some l
      modifySolution fun s => { s with lifetimes := s.lifetimes.assign i .extern }
      return some .extern
    | l => return some l
  mvar := fun i => do
    let ms := (← get).solution.exprs
    if let some e := ms.find? i then return ← (exporting ()).expr e
    errorAt ((ms[i]?.map (·.span)).getD default) (return "Can't infer expression")
    modifySolution fun s => { s with exprs := s.exprs.assign i .error }
    return .error
  tyMVar := fun i => do
    let ms := (← get).solution.tys
    if let some t := ms.find? i then return ← (exporting ()).ty t
    errorAt ((ms[i]?.map (·.span)).getD default) (return "Can't infer type")
    modifySolution fun s => { s with tys := s.tys.assign i .error }
    return .error }

/-! ### Evaluation -/

/-- A type without the modifiers around it. -/
structure Stripped where
  uninit : Bool := false
  ghost : Bool := false
  moved : Bool := false
  ty : Ty

namespace Stripped

partial def of (t : Ty) : Stripped := go { ty := t }
where
  go (s : Stripped) : Stripped := match s.ty with
    | .ghost t => go { s with ghost := true, ty := t }
    | .uninit t => go { s with uninit := true, ty := t }
    | .moved t => go { s with moved := true, ty := t }
    | _ => s

def toTy (s : Stripped) : Ty :=
  let t := if s.moved then .moved s.ty else s.ty
  let t := if s.ghost then .ghost t else t
  if s.uninit then .uninit t else t

def map (s : Stripped) (t : Ty) : Stripped := { s with ty := t }

def isPlain (s : Stripped) : Bool := !s.uninit && !s.ghost && !s.moved

def sameModifiers (s t : Stripped) : Bool := s.uninit == t.uninit && s.ghost == t.ghost && s.moved == t.moved

end Stripped

mutual

/-- Evaluate an expression until its outermost operation is known. -/
partial def eval (e : Pure) : Infer Pure := do
  let nat? (e : Pure) : Infer (Option Nat) := return match ← eval e with
    | .int n => n.toNat?
    | _ => none
  match e with
  | .var v =>
    let e' := (← getVar v).val
    if e' == e then return e else eval e'
  | .mvar i => ((← get).solution.exprs.find? i).elim (return e) eval
  | .unop op a => match op, ← eval a with
    | .not, .bool b => return .bool !b
    | _, .int n => return ((op.apply? n).map .int).getD e
    | _, _ => return e
  | .binop op a b => evalBinop op a b
  | .index a i => match ← eval a, ← nat? i with
    | .array es, some i => (es[i]?).elim (return e) eval
    | _, _ => return e
  | .slice a i n => match ← eval a, ← nat? i, ← nat? n with
    | .array es, some i, some n => return if i + n < es.length then .array ((es.drop i).take n) else e
    | _, _, _ => return e
  | .proj a i => match ← eval a with
    | .list es => (es[i]?).elim (return e) eval
    | _ => return e
  | .updateIndex a i v => match ← eval a, ← nat? i with
    | .array es, some i => return if i < es.length then .array (es.set i v) else e
    | _, _ => return e
  | .updateSlice a i n v => match ← eval a, ← nat? i, ← nat? n, ← eval v with
    | .array es, some i, some n, .array vs =>
      return if i + n < es.length && n == vs.length then .array (es.take i ++ vs ++ es.drop (i + n)) else e
    | _, _, _, _ => return e
  | .updateProj a i v => match ← eval a with
    | .list es => return if i < es.length then .list (es.set i v) else e
    | _ => return e
  | .sizeof t => sizeof [] t
  | .ite c t e' => match ← eval c with
    | .bool b => eval (if b then t else e')
    | _ => return e
  | _ => return e

partial def evalBinop (op : Binop) (a b : Pure) : Infer Pure := do
  let e := .binop op a b
  match ← eval a, ← eval b with
  | .int m, .int n => return ((op.applyInt? m n).map Pure.int <|> (op.compare? m n).map Pure.bool).getD e
  | .bool m, .bool n => return match op with
    | .and => .bool (m && n)
    | .or => .bool (m || n)
    | _ => e
  | _, _ => return e

/-- Evaluate a type until its outermost constructor is known. -/
partial def evalTy (t : Ty) : Infer Stripped := go (.of t)
where
  go (s : Stripped) : Infer Stripped := do
    match s.ty with
    | .list [] | .struct [] => return s.map .unit
    | .and [] => return s.map .true
    | .or [] => return s.map .false
    | .ref _ t => return s.map t
    | .user x tys es =>
      let some d := (← read).type? x | return .of .error
      let (params, val) ← importing tys fun v => return (← d.params.mapM v.arg, ← v.ty d.value)
      let substitute : StateT Subst Infer Ty := do
        let mut es := es
        for a in params do
          match a.val, es with
          | some e, _ => Subst.define default a.pat e
          | none, e :: rest => Subst.push default a.pat (.ok e); es := rest
          | none, [] => pure ()
        Subst.ty default val
      go (s.map (← substitute.run' {}))
    | .ite c t e => match ← eval c with
      | .bool b => go (s.map (if b then t else e))
      | c => return s.map (.ite c t e)
    | .hasTy e t =>
      let t := Stripped.of t
      if t.uninit then return t
      let distribute (ts : List Ty) := ts.map (.hasTy e)
      let t' ← go t
      match t' with
      | { ty := .list ts, .. } => return s.map (.list (distribute ts))
      | { ty := .and ts, .. } => return s.map (.and (distribute ts))
      | { ty := .or ts, .. } => return s.map (.or (distribute ts))
      | { ty := .error, .. } => return s.map .error
      /- Like in `mm0-rs`, only the type remains if there is nothing to evaluate -/
      | _ => return if t'.toTy == t.toTy then t else s.map (.hasTy e t'.toTy)
    | .pure e => return s.map (.pure (← eval e))
    | .mvar i => ((← get).solution.tys.find? i).elim (return s) fun t => go (.of t)
    | _ => return s

/-- The size of a type in bytes. The variables are bound around the type. -/
partial def sizeof (bound : List VarId) (t : Ty) : Infer Pure := do
  let s ← evalTy t
  let unknown := .sizeof s.toTy
  let combine (op : Binop) (sizes : List Pure) : Infer Pure := match sizes with
    | [] => return .int 0
    | n :: ns => ns.foldlM (evalBinop op) n
  match s.ty with
  | .bool => return .int 1
  | .own _ | .shr .. | .addr _ => return .int 8
  | .user .. | .mvar _ | .param _ => return unknown
  | .sn _ t => sizeof bound t
  | .int t => return t.size.elim unknown fun k => .int (k / 8)
  | .array t n =>
    let size ← sizeof bound t
    if n.vars.any bound.contains then return if size == .int 0 then size else unknown
    evalBinop .mul size n
  | .list ts => combine .add (← ts.mapM (sizeof bound))
  | .struct fields =>
    let mut bound := bound
    let mut sizes := []
    for a in fields do
      if a.val.isNone then sizes := sizes ++ [← sizeof bound a.ty]
      bound := a.pat.vars ++ bound
    combine .add sizes
  | .all p t => sizeof (p.vars ++ bound) t
  | .and ts | .or ts => combine .max (← ts.mapM (sizeof bound))
  | .ite _ s t => combine .max [← sizeof bound s, ← sizeof bound t]
  | .error => return .error
  | _ => return .int 0

end

/-! ### Unification -/

/-- Does a metavariable occur in an expression or type? -/
private def occurs (root : Nat → Infer Nat) (i : Nat) (visit : (Nat → Infer Unit) → Infer Unit) : Infer Bool := do
  let found ← IO.mkRef false
  visit fun j => do if (← root j) == (← root i) then found.set true
  found.get

private def assignExpr (i : Nat) (e : Pure) : Infer Bool := do
  if let .mvar j := e then
    modifySolution fun s => { s with exprs := s.exprs.link i j }
    return true
  if ← occurs (fun j => return (← get).solution.exprs.root j) i fun found =>
    discard <| Visitor.expr { mvar := fun j => do found j; return .mvar j } e then return false
  modifySolution fun s => { s with exprs := s.exprs.assign i e }
  return true

private def assignTy (i : Nat) (t : Ty) : Infer Bool := do
  if let .mvar j := t then
    modifySolution fun s => { s with tys := s.tys.link i j }
    return true
  if ← occurs (fun j => return (← get).solution.tys.root j) i fun found =>
    discard <| Visitor.ty { tyMVar := fun j => do found j; return .mvar j } t then return false
  modifySolution fun s => { s with tys := s.tys.assign i t }
  return true

/-- Does something hold for the elements of two lists of the same length? -/
private def allPairs (f : α → α → Infer Bool) (as bs : List α) : Infer Bool := do
  if as.length != bs.length then return false
  for (a, b) in as.iter.zip bs.iter do
    unless ← f a b do return false
  return true

/-- Are two expressions equal? This can assign metavariables. -/
partial def unify (a b : Pure) : Infer Bool := do
  if a == b then return true
  match a, b with
  | .error, _ | _, .error => return true
  | .mvar i, _ => match (← get).solution.exprs.find? i with
    | some a => unify a b
    | none => assignExpr i b
  | _, .mvar i => match (← get).solution.exprs.find? i with
    | some b => unify a b
    | none => assignExpr i a
  | .var v, _ =>
    let a' := (← getVar v).val
    if a' != a then return ← unify a' b
    let .var w := b | return false
    let b' := (← getVar w).val
    if b' != b then unify a b' else return false
  | _, .var w =>
    let b' := (← getVar w).val
    if b' != b then unify a b' else return false
  | .const x, _ =>
    let some c := (← read).const? x | return true
    unify (← importExpr c.value) b
  | _, .const _ => unify b a
  | .unop op a, .unop op' b => return op == op' && (← unify a b)
  | .binop op a b, .binop op' a' b' => return op == op' && (← unify a a') && (← unify b b')
  | .index a i, .index b j => return (← unify a b) && (← unify i j)
  | .slice a i n, .slice a' i' n' => return (← unify a a') && (← unify i i') && (← unify n n')
  | .ite a i n, .ite a' i' n' => return (← unify a a') && (← unify i i') && (← unify n n')
  | .proj a i, .proj b j => return i == j && (← unify a b)
  | .list as, .list bs => allPairs unify as bs
  | .mm0 i _ as, .mm0 j _ bs => return i == j && (← allPairs unify as bs)
  | .call f ts as, .call g ts' bs => return f == g && ts == ts' && (← allPairs unify as bs)
  | _, _ => return false

private partial def unifyPlace (p q : Place) : Infer Bool := do
  if p == q then return true
  match p, q with
  | .error, _ | _, .error => return true
  | .index p t i, .index q t' j => return t == t' && (← unifyPlace p q) && (← unify i j)
  | .slice p t i n, .slice q t' j m => return t == t' && (← unifyPlace p q) && (← unify i j) && (← unify n m)
  | .proj p t i, .proj q t' j => return i == j && t == t' && (← unifyPlace p q)
  | _, _ => return false

private partial def unifyLifetime (a b : Lifetime) : Infer Bool := do
  if a == b then return true
  let ms := (← get).solution.lifetimes
  match a, b with
  | .mvar i, l | l, .mvar i => match ms.find? i with
    | some l' => unifyLifetime l l'
    | none =>
      let value := match l with
        | .mvar j => ms.link i j
        | l => ms.assign i l
      modifySolution ({ · with lifetimes := value })
      return true
  | _, _ => return false

inductive Relation where
  /-- Values of the first type can be converted to the second one. -/
  | coerce
  | subtype
  /-- A subtype with the same representation. -/
  | sameSize
  | equal
  deriving BEq

def Relation.describe : Relation → String
  | coerce => "is not coercible to"
  | subtype => "is not a subtype of"
  | sameSize => "is not a binary compatible subtype of"
  | equal => "is not equal to type"

/-- What has to be done to use a value at another type. -/
inductive Coercion where
  /-- The value itself has the other type. -/
  | typed (t : Ty)
  /-- A pointer to a place becomes a reference. -/
  | borrow (p : Place) (t : Ty)
  /-- There was an error. -/
  | error

/-- Compare two types. The result is `none` if they are not related. -/
private partial def relateTypes (rel : Relation) (s t : Stripped) : Infer (Option (Option Coercion)) := do
  let done (b : Bool) : Infer (Option (Option Coercion)) := return if b then some none else none
  let related (rel : Relation) (s t : Stripped) : Infer Bool :=
    return (← relateTypes rel s t) matches some none
  /- For types that contain another type -/
  let inner := if rel == .equal then .equal else .sameSize
  let below (s' t' : Ty) : Infer Bool := related rel (s.map s') (t.map t')
  let same := s.sameModifiers t
  if s.ty == t.ty then return ← done same
  let function (a b a' b' : Ty) : Infer Bool := do
    unless s.uninit == t.uninit && (← related rel (.of a') (.of a)) do return false
    if a.isCopy && a'.isCopy then below b b' else return s.moved == t.moved && (← related rel (.of b) (.of b'))
  match s.ty, t.ty with
  | .error, _ | _, .error => done true
  | .mvar i, _ => match (← get).solution.tys.find? i with
    | some s => relateTypes rel (.of s) t
    | none => done (← assignTy i t.toTy)
  | _, .mvar i => match (← get).solution.tys.find? i with
    | some t => relateTypes rel s (.of t)
    | none => done (← assignTy i s.toTy)
  | .int a, .int b => done ((rel == .subtype || rel == .coerce) && a.le b)
  | .addr p, .shr _ u => return if rel == .coerce && s.isPlain && t.isPlain then some (some (.borrow p u)) else none
  | .array a m, .array b n =>
    let rel := if rel == .subtype then .sameSize else rel
    done ((← related rel (s.map a) (t.map b)) && (← unify m n))
  | .own a, .own b => done (same && (← related inner (.of a) (.of b)))
  | .shr l a, .shr k b | .ref l a, .ref k b =>
    done (s.uninit == t.uninit && s.ghost == t.ghost && (← unifyLifetime l k) && (← related inner (.of a) (.of b)))
  | .addr p, .addr q => done (s.uninit == t.uninit && s.ghost == t.ghost && (← unifyPlace p q))
  | .list as, .list bs | .and as, .and bs | .or as, .or bs => done (← allPairs below as bs)
  | .sn a s, .sn b t => done ((← unify a b) && (← below s t))
  | .struct as, .struct bs => done (same && as == bs)
  | .all p a, .all q b => done (← function p.ty a q.ty b)
  | .imp a b, .imp a' b' | .wand a b, .wand a' b' => done (← function a b a' b')
  | .ite c a b, .ite c' a' b' =>
    done (s.uninit == t.uninit && (← unify c c') && (← below a a') && (← below b b'))
  | .pure a, .pure b => done (s.uninit == t.uninit && (← unify a b))
  | .user x as es, .user y bs es' =>
    done (x == y && same && (← allPairs (fun a b => related .equal (.of a) (.of b)) as bs) &&
      (← allPairs unify es es'))
  | .hasTy a s', .hasTy b t' =>
    let keep (outer : Stripped) (t : Ty) : Stripped :=
      let t := Stripped.of t
      { t with moved := t.moved || outer.moved }
    done (s.uninit == t.uninit && (← unify a b) && (← related rel (keep s s') (keep t t')))
  | _, _ => done false

/-! ### The types of values -/

/-- Give values to the names of the fields before a field, and find its type. -/
def fieldTy? (sp : Span) (fields : List Arg) (free : List VarId) (e : Value) (i : Nat) : Infer (Option Ty) := do
  let some a := fields[i]? | return none
  let before := (fields.take i).iter.zip (0...*).iter
  let values := (before.map fun (b, j) => (b.pat.var, e.map (Pure.proj · j))).toList
  some <$> (Subst.ty sp a.ty).run' { values, free }

/-- A plausible type for a value. This is only used for messages and if there would be an error. -/
partial def valueTy? (e : Pure) : Infer (Option Ty) := do
  match e with
  | .var v => return some (← getVar v).ty
  | .index a _ => return match ← valueTy? a with
    | some (.array t _) => some t
    | _ => none
  | .slice a _ n => return match ← valueTy? a with
    | some (.array t _) => some (.array t n)
    | _ => none
  | .proj a i => match ← valueTy? a with
    | some (.list ts) => return ts[i]?
    | some (.struct fields) => fieldTy? default fields a.vars (.ok a) i
    | _ => return none
  | .unit | .array [] => return some .unit
  | .const x => ((← read).const? x).mapM (importTy ·.ty)
  | .bool _ | .unop .not _ => return some .bool
  | .int n => return some (if n < 0 then .signed else .nat)
  | .unop .neg _ => return some .signed
  | .unop (.as t) _ => return some (.int t)
  | .binop op a b =>
    unless op.isArith do return some .bool
    let some s ← valueTy? a | return none
    let some t ← valueTy? b | return none
    return some (if (op.operandTy s.int? t.int?).signed then .signed else .nat)
  | .list es => return (← es.mapM valueTy?).mapM id |>.map .list
  | .array es@(e :: _) => return (← valueTy? e).map (.array · (.int es.length))
  | .sizeof _ => return some .nat
  | .error => return some .error
  | _ => return none

/-- The type of a place. -/
def placeTy? (p : Place) : Infer (Option Ty) := valueTy? p.toPure

/-- Is a value in a type? This does not know everything, and is only used if there would be an error. -/
private partial def hasType (e : Pure) (t : Ty) : Infer Bool := do
  match ← eval e, (← evalTy t).ty with
  | .int n, .int t => return t.contains n
  | .list es, .list ts =>
    if es.length != ts.length then return false
    for (e, t) in es.iter.zip ts.iter do
      unless ← hasType e t do return false
    return true
  | .ite _ a b, _ => return (← hasType a t) && (← hasType b t)
  | e, _ =>
    let some s ← valueTy? e | return false
    return (← relateTypes .subtype (.of s) (.of t)) matches some none

/-- Report that two types are not related. -/
def mismatch (sp : Span) (s t : Ty) (rel : Relation) : Infer Unit :=
  errorAt sp do return s!"Type mismatch: type\n  {← Show.ty s}\n{rel.describe}\n  {← Show.ty t}"

/-- Relate the type of a value to another type, where the value can be unknown. -/
def relate (sp : Span) (e : Option Pure) (s t : Ty) (rel : Relation) : Infer (Option Coercion) := do
  if s == t then return none
  if let some coe ← relateTypes rel (.of s) (.of t) then return coe
  if let some e := e then
    if ← hasType e t then return some (.typed t)
  mismatch sp s t rel
  return some .error

end Infer

end MM0.Mmc
