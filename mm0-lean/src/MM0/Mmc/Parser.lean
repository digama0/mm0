import MM0.Elab.Monad
import MM0.Mmc.Syntax

/-! Parsing MMC programs, which are written as lisp values. This also resolves names. -/

namespace MM0.Mmc

/-! ### Names -/

/-- The variables in scope, with the most recent one first. A variable can have several names. -/
structure Scope (n : Nat) where
  vars : List (Atom × Fin n) := []
  /-- The type parameters of the item. -/
  tyParams : List Atom := []
  /-- If this is in a loop: is there a `break`? -/
  loop : Option (IO.Ref Bool) := none

namespace Scope

def find? (s : Scope n) (x : Atom) : Option (Fin n) := s.vars.lookup x

def push (s : Scope n) (x : Atom) : Scope (n + 1) :=
  { s with vars := (x, Fin.last n) :: s.vars.map fun (x, i) => (x, i.castSucc) }

def alias (s : Scope n) (x : Atom) (i : Fin n) : Scope n := { s with vars := (x, i) :: s.vars }

/-- Give names to the old values of variables. -/
def pushOld (s : Scope n) (old : List (Atom × α)) : Scope (n + old.length) :=
  let h := Nat.le_add_right n old.length
  { s with vars :=
    ((List.finRange old.length).map fun i => (old[i].1, i.natAdd n)) ++
      s.vars.map fun (x, i) => (x, i.castLE h) }

end Scope

/-- Something after which there are more variables in scope. -/
structure Binding (α : Nat → Type) where
  {n : Nat}
  scope : Scope n
  val : α n

instance [∀ n, Inhabited (α n)] : Inhabited (Binding α) := ⟨⟨({} : Scope 0), default⟩⟩

/-- Primitive operations. -/
private def ops : List Atom := Binop.all.map (·.1) ++ [
  "as", "assert", "bnot", "ghost", "break", "continue", "index", "not", "pure", "pun", "ref", "return",
  "sizeof", "slice", "typeof!", "typeof", "uninit", "unreachable", "list", "cast", "sn", "&", ":"]

private def types : List Atom := IntTy.all.map (·.1) ++ [
  "bool", "al", "and", "ex", "ghost", ":>", "->", "Input", "moved", "or", "Output", "own", "&", "*",
  "struct", "?", "-*", "array", "ref", "&sn", "sn", "list"]

def isPrimitive (x : Atom) : Bool := ops.contains x || types.contains x

/-! ### Values -/

namespace Parser

private def spanOf (base : FileSpan) (v : Val) : Elab FileSpan := return ⟨base.file, base.within (← v.pos?)⟩

def fail (sp : FileSpan) (msg : String) : Elab α := throwAt sp.span msg

def unsupported (sp : FileSpan) (what : String) : Elab α := fail sp s!"MMC: {what} is not supported by mm0-lean"

private def failOn (base : FileSpan) (v : Val) (msg : String) : Elab α := do fail (← spanOf base v) msg

/-- An atom, which can also be a keyword. -/
private def name? (v : Val) : BaseIO (Option Atom) := do
  match ← v.unwrap with
  | .atom x => return some x
  | .syntax s => return some s.name
  | _ => return none

/-- The first element of a list, if it is a name or keyword. -/
private def head? (v : Val) : BaseIO (Option (Atom × List Val)) := do
  let (hd :: args, _) ← v.elements | return none
  return (← name? hd).map (·, args)

/-- Split `{h : c}` into a name for the proof and a condition, given how to report a bad name and other errors. -/
private def condition (c : Val) (badName : Val → Elab Atom) (bad : Elab (Option Atom × Val)) :
    Elab (Option Atom × Val) := do
  match ← head? c with
  | some (":", [h, c]) => return (some (← (← h.atom?).elim (badName h) pure), c)
  | some (":", _) => bad
  | _ => return (none, c)

/-- The renamed variables in a `with` clause, where the new name comes first. -/
private structure Renames where
  /-- New names for the old values: `old -> new`. -/
  old : List (Atom × Atom × FileSpan) := []
  /-- Names for the new values: `new <- old`. -/
  new : List (Atom × Atom × FileSpan) := []

private def rename? (base : FileSpan) (v : Val) (rs : Renames) : Elab (Option Renames) := do
  if let some x ← v.atom? then
    return some { rs with new := rs.new ++ [(x, x, ← spanOf base v)] }
  let isArrow (op : Atom) := op == "<-" || op == "->"
  let some (op, args) := (← head? v).filter (isArrow ·.1) | return none
  let [a, b] := args | bad
  let some x ← a.atom? | bad
  let some y ← b.atom? | bad
  if op == "<-" then return some { rs with new := rs.new ++ [(x, y, ← spanOf base b)] }
  return some { rs with old := rs.old ++ [(y, x, ← spanOf base a)] }
where
  bad {α} : Elab α := failOn base v "with: expected {old -> old'} or {new' <- new}"

private def renames (sp : FileSpan) (vs : List Val) : Elab Renames := do
  let mut rs := {}
  for v in vs do
    if let some rs' ← rename? sp v rs then rs := rs'; continue
    for v in (← v.elements).1 do
      let some rs' ← rename? sp v rs | fail sp "with: expected {old -> old'} or {new' <- new}"
      rs := rs'
  return rs

private def Scope.rename (s : Scope n) (rs : List (Atom × Atom × FileSpan)) : Elab (Scope n) := do
  let vars ← rs.filterMapM fun (new, old, sp) => do
    if old == "_" then fail sp "can't rename variable '_'"
    if new == old then return none
    let some i := s.find? old | fail sp s!"unknown variable '{old}'"
    return some (new, i)
  return vars.foldl (fun s (x, i) => s.alias x i) s

/-- The parts of a `:=` or `<-` statement. -/
private inductive Assignment where
  | define (lhs rhs : Val)
  | assign (lhs rhs : Val)

private def assignment (sp : FileSpan) (v : Val) : Elab Assignment := do
  match ← head? v with
  | some (":=", [lhs, rhs]) => return .define lhs rhs
  | some ("<-", [lhs, rhs]) => return .assign lhs rhs
  | _ => fail sp "decl: syntax error"

/-- Annotations that are written around parameters. -/
private structure Annotations where
  isMut : Bool := false
  isGlobal : Bool := false
  out : Option Atom := none

private partial def annotated (base : FileSpan) (a : Annotations) (v : Val) : Elab (List (Annotations × Val)) := do
  let inside (a : Annotations) (vs : List Val) := return (← vs.mapM (annotated base a)).flatten
  match ← head? v with
  | some ("mut", vs) => inside { a with isMut := true } vs
  | some ("global", vs) => inside { a with isGlobal := true } vs
  | some ("implicit", vs) | some ("ghost", vs) => inside a vs
  | some ("out", [v]) => annotated base { a with out := some "_" } v
  | some ("out", [x, v]) =>
    let some x ← x.atom? | failOn base x "'out' syntax error"
    annotated base { a with out := some x } v
  | some ("out", _) => failOn base v "'out' syntax error"
  | _ => return [(a, v)]

/-- The name in a pattern without tuples. -/
private partial def singleName? (v : Val) : BaseIO (Option Atom) := do
  if let some x ← v.atom? then return some x
  match ← head? v with
  | some (":", p :: _) | some ("ghost", [p]) => singleName? p
  | _ => return none

/-- The names that are defined by a pattern. -/
partial def patternNames (base : FileSpan) (v : Val) : Elab (List (Atom × FileSpan)) := do
  if let some x ← v.atom? then 
    if x == "_" then return []
    return [(x, ← spanOf base v)]
  let names (vs : List Val) := return (← vs.mapM (patternNames base)).flatten
  match ← head? v with
  | some (":", vs) => names (vs.take 1)
  | some ("ghost", vs) => names vs
  | _ => names (← v.elements).1

/-- Parse an MM0 expression, in which the variables of the program can be used. The state contains the
values of the variables that have been used. -/
private partial def template (s : Scope n) (base : FileSpan) (bound : List Atom) (v : Val) :
    StateT (Array (Atom × Exp procs n)) Elab Template := do
  let term (sp : FileSpan) (x : Atom) (args : Option (List Val)) : StateT _ Elab Template := do
    let some t := (← getEnv).term? x | fail sp s!"term '{x}' not declared"
    if (args.getD []).length != t.arity then fail sp s!"expected {t.arity} arguments"
    let some args := args | return .const (← display v)
    let mut bound := bound
    let mut es := #[]
    for (arg, ty) in args.iter.zip t.args.toList.iter do
      if ty.type matches .bound _ then
        let some x ← arg.atom? | failOn base arg "expected an atom"
        bound := x :: bound
        es := es.push (.const x)
      else es := es.push (← template s base bound arg)
    if es.all (· matches .const _) then return .const (← display v)
    return .app x es.toList
  let sp ← spanOf base v
  if let some x ← v.atom? then
    if bound.contains x then return .const x
    if let some i := (← get).findIdx? (·.1 == x) then return .var i
    let some i := s.find? x | term sp x none
    modifyGet fun vars => (.var vars.size, vars.push (x, .mk sp.span (.var i)))
  else
    let (hd :: args, _) ← v.elements | fail sp s!"bad expression {← display v}"
    let some x ← hd.atom? | failOn base hd "expected an atom"
    term (← spanOf base hd) x (some args)

/-- A nested application of an operator. -/
private def mkBinop (sp : Span) (op : Binop) (a b : Exp procs n) : Exp procs n :=
  .mk sp <| match op with
    | .and => .lazy .and a b
    | .or => .lazy .or a b
    | _ => .binop op a b

private def nary (sp : Span) (op : Binop) (zero : ExpKind procs n) : List (Exp procs n) → Exp procs n
  | [] => .mk sp zero
  | e :: es => es.foldl (mkBinop sp op) e

/-- A chain of comparisons, where every operand is evaluated once. -/
private def chain (sp : Span) (op : Binop) : List (Exp procs n) → Exp procs n
  | [] => .mk sp (.bool true)
  | [a] => .mk sp (.block (.effect a (.done (.some (Exp.mk sp (.bool true))))))
  | [a, b] => mkBinop sp op a b
  | a :: b :: c :: es =>
    let compare : Exp procs (n + 2) := rest (Nat.le_add_right n 2) ⟨n, by omega⟩ (Fin.last _) c es
    .mk sp (.block (.let (.name sp "_" none) a (.let (.name sp "_" none) (outer (Nat.le_succ n) b) (.done (.some compare)))))
where
  outer {m k} (h : m ≤ k) (e : Exp procs m) : Exp procs k := .mk e.span (.outer h e)
  /-- Compare two variables, and the second one with the rest. -/
  rest {k} (h : n ≤ k) (v w : Fin k) (c : Exp procs n) (es : List (Exp procs n)) : Exp procs k :=
    let var (v : Fin k) : Exp procs k := .mk sp (.var v)
    mkBinop sp .and (mkBinop sp op (var v) (var w)) <| match es with
      | [] => mkBinop sp op (var w) (outer h c)
      | d :: es => .mk sp <| .block <| .let (.name sp "_" none) (outer h c) <| .done <| .some <|
        rest (Nat.le_succ_of_le h) w.castSucc (Fin.last k) d es

variable (program : Program procs)

private def isConst (x : Atom) : Bool :=
  match program.find? x with
  | some (_, .const _) | some (_, .failed true) => true
  | _ => false

/-- What a branch of a `match` does. -/
private inductive Branches (α : Nat → Type) (n : Nat) where
  /-- The last branch, which always matches. -/
  | last (e : α n)
  | cond (c : Exp procs n) (e : α n) (rest : Branches α n)

mutual

partial def expr (s : Scope n) (base : FileSpan) (v : Val) : Elab (Exp procs n) := do
  let sp ← spanOf base v
  let mk (k : ExpKind procs n) : Elab (Exp procs n) := return .mk sp.span k
  match ← v.unwrap with
  | .atom "_" => mk .hole
  | .atom x => match s.find? x with
    | some i => mk (.var i)
    | none => tryCatch (call s sp sp x []) fun _ => fail sp s!"unknown variable '{x}'"
  | .bool b => mk (.bool b)
  | .number k => mk (.int k)
  | v => do
  match ← v.elements with
  | ([], tl) => if ← tl.isNil then mk .unit else fail sp "unknown expression"
  | (hd :: args, tl) =>
  if args.isEmpty && !(← tl.isNil) then
    let e ← expr s sp hd
    let field ← match ← tl.unwrap with
      | .atom x => pure (.name x)
      | .number k => if k < 0 then fail sp "field access: index out of range" else pure (.number k.toNat)
      | _ => fail sp "field access syntax error"
    mk (.proj e (← spanOf sp tl).span field)
  else
  let some x ← name? hd
    | match ← head? hd with
      | some ("begin", [_]) => return .mk sp.span (.block (← block s sp args))
      | some ("begin", _ :: _) => fail sp "a labeled block is a statement, not an expression"
      | _ => failOn sp hd "only variables can be called like functions"
  match x, args with
  | ":=", _ | "<-", _ => match ← assignment sp v with
    | .define .. => fail sp "a let statement is not an expression"
    | .assign lhs rhs => return (← assign s sp lhs rhs {}).toExp sp.span
  | "with", hd :: rs => match ← assignment sp hd with
    | .define .. => fail (← spanOf base hd) "a let statement is not an expression"
    | .assign lhs rhs => let sp ← spanOf base hd; return (← assign s sp lhs rhs (← renames sp rs)).toExp sp.span
  | "with", [] => fail sp "'with' syntax error"
  | "if", c :: t :: rest => cond s sp c t rest
  | "if", _ => fail sp "if: syntax error"
  | "match", _ => matchExpr s sp args
  | "while", c :: rest => mk (← whileLoop s sp c rest)
  | "while", [] => fail sp "while: syntax error"
  | "begin", _ => mk (.block (← block s sp args))
  | "entail", [] => fail sp "entail: expected proof"
  | "entail", _ => mk (.entail (← args.dropLast.mapM (expr s sp)))
  | _, _ => call s sp (← spanOf sp hd) x args

/-- Parse conditions of the form `(if c1 t1 [else] if c2 t2 … [else] e)`. -/
private partial def cond (s : Scope n) (sp : FileSpan) (c t : Val) (rest : List Val) : Elab (Exp procs n) := do
  let (h, c) ← condition c (failOn sp · "expecting hypothesis name") (failOn sp c "':' syntax error")
  let h := h.filter (· != "_")
  let c ← expr s sp c
  let otherwise {m} (s : Scope m) : Elab (Exp procs m) := do
    let rest ← match rest with
      | e :: es => if (← name? e) == some "else" then pure es else pure rest
      | [] => pure []
    let e :: es := rest | return .mk sp.span .unit
    if (← name? e) == some "if" then
      let c :: t :: es := es | fail sp "if: syntax error"
      cond s sp c t es
    else
      /- Like in `mm0-rs`, this branch has the position of the whole expression -/
      let .mk _ e ← expr s sp e
      return .mk sp.span e
  match h with
  | none => return .mk sp.span (.ite c (← expr s sp t) (← otherwise s))
  | some h => return .mk sp.span (.dite h c (← expr (s.push h) sp t) (← otherwise (s.push h)))

/-- An assignment, together with the names of the old values. -/
private partial def assign (s : Scope n) (sp : FileSpan) (lhs rhs : Val) (rs : Renames) :
    Elab (AssignExp procs n) := do
  let lhs ← expr s sp lhs
  let rhs ← expr s sp rhs
  let resolve (rs : List (Atom × Atom × FileSpan)) := rs.mapM fun (new, old, sp) => do
    if old == "_" then fail sp "can't rename variable '_'"
    let some i := s.find? old | fail sp s!"unknown variable '{old}'"
    return (new, old, i)
  let old ← resolve rs.old
  let new ← resolve rs.new
  let vars := (old ++ new).map (fun (_, x, i) => (x, i)) ++
    lhs.origins.filterMap fun i => (s.vars.find? (·.2 == i)).map fun (x, _) => (x, i)
  let vars := vars.foldl (fun vs (x, i) => if vs.any (·.2 == i) then vs else vs ++ [(x, i)]) []
  let name (rs : List (Atom × Atom × Fin n)) (x : Atom) (i : Fin n) := ((rs.find? (·.2.2 == i)).map (·.1)).getD x
  return { lhs, rhs, old := vars.map fun (x, i) => (name old x i, i), new := vars.map fun (x, i) => (name new x i, i) }

private partial def variant? (s : Scope n) (base : FileSpan) (v : Val) : Elab (Option (Variant (Exp procs n))) := do
  let some ("variant", args) ← head? v | return none
  let sp ← spanOf base v
  let e :: rest := args | fail sp "variant: parse error"
  let e ← expr s sp e
  let op :: rest := rest | return some (.down e)
  let op? ← name? op
  if op? != some "<" && op? != some "<=" then failOn sp op "variant: expecting < or <="
  let bound :: _ := rest | fail sp "variant: parse error"
  return some (.upTo e (op? == some "<=") (← expr s sp bound))

private partial def whileLoop (s : Scope n) (sp : FileSpan) (c : Val) (rest : List Val) :
    Elab (ExpKind procs n) := do
  let bad {α} : Elab α := fail sp "while: bad pattern"
  let (h, c) ← condition c (fun _ => bad) bad
  let mut variant := none
  let mut muts := []
  let mut todo := rest
  repeat
    let v :: vs := todo | break
    if let some e ← variant? s sp v then
      if variant.isSome then fail sp "while: two variants"
      variant := some e
    else if let some ("mut", xs) ← head? v then
      for x in xs do
        let sp ← spanOf sp x
        let some x ← x.atom? | fail sp "mut: expected an atom"
        let some i := s.find? x | fail sp s!"unknown variable '{x}'"
        if muts.contains i then fail sp "duplicate mut"
        muts := muts ++ [i]
    else break
    todo := vs
  let hasBreak ← IO.mkRef false
  let s := { s with loop := some hasBreak }
  let c ← expr s sp c
  let body ← match h with
    | none => .plain <$> block s sp todo
    | some h => .hyp h <$> block (s.push h) sp todo
  return .while muts variant c body (← hasBreak.get)

/-- Parse a pattern of a `match`. The result is the condition that has to be checked. -/
private partial def matchPattern (s : Scope n) (base : FileSpan) (scrut : Exp procs n) (var : Option (Fin n))
    (v : Val) : Elab (Scope n × Option (Exp procs n)) := do
  let sp ← spanOf base v
  let equals (k : ExpKind procs n) : Option (Exp procs n) := some (mkBinop sp.span .eq scrut (.mk sp.span k))
  match ← v.unwrap with
  | .atom "_" => return (s, none)
  | .atom x =>
    if let some (_, .const c) := program.find? x then return (s, equals (.const x c))
    if isConst program x then return (s, equals .failed)
    let some i := var | fail sp "can't bind variables in this context"
    return (s.alias x i, none)
  | .number k => return (s, equals (.int k))
  | v => match ← head? v with
    | some (":", [h, _]) =>
      if var.isNone then failOn base h "can't bind variables in this context"
      unsupported sp "a pattern with a hypothesis"
    | some (":", _) => fail sp "':' syntax error"
    | some ("or", ps) =>
      let mut s := s
      let mut conds : Option (List (Exp procs n)) := some []
      for p in ps do
        let (s', c) ← matchPattern s sp scrut var p
        s := s'
        conds := do return (← c) :: (← conds)
      return (s, conds.map (·.foldl (fun e c => mkBinop sp.span .or c e) (.mk sp.span (.bool false))))
    | some ("with", [p, g]) =>
      let (s, c) ← matchPattern s sp scrut var p
      let g ← expr s sp g
      return (s, some (c.elim g (mkBinop sp.span .and · g)))
    | some ("with", _) => fail sp "'with' syntax error"
    | _ => fail sp "pattern syntax error"

/-- Parse the branches of a `match`, given how to parse a branch and how to combine them. -/
private partial def branches {α : Nat → Type} [Inhabited (α n)] (s : Scope n) (sp : FileSpan) (scrut : Exp procs n)
    (var : Option (Fin n)) (branch : Scope n → Val → Elab (α n)) (ite : Exp procs n → α n → α n → α n)
    (vs : List Val) : Elab (α n) := do
  let mut s := s
  let mut conds := []
  let mut always := none
  for v in vs do
    let some ("=>", [lhs, rhs]) ← head? v | fail sp "match: syntax error"
    let lhsSpan ← spanOf sp lhs
    if always.isSome then fail lhsSpan "unreachable pattern"
    let (s', c) ← matchPattern s sp scrut var lhs
    s := s'
    let e ← branch s rhs
    match c with
    | some c => conds := (c, e) :: conds
    | none => always := some e
  let some last := always | throwAt scrut.span "unreachable pattern"
  return conds.foldl (fun rest (c, e) => ite c e rest) last

private partial def matchExpr (s : Scope n) (sp : FileSpan) (args : List Val) : Elab (Exp procs n) := do
  let c :: bs := args | fail sp "match: syntax error"
  let c ← expr s sp c
  let scrut : Exp procs (n + 1) := .mk c.span (.outer (Nat.le_succ n) c)
  let body ← branches (s.push "_") sp scrut (some (Fin.last n)) (fun s v => expr s sp v)
    (fun c t e => .mk sp.span (.ite c t e)) bs
  return .mk sp.span (.block (.let (.name sp.span "_" none) c (.done (.some body))))

/-- Parse something that looks like a function call. -/
private partial def call (s : Scope n) (sp hdSpan : FileSpan) (x : Atom) (args : List Val) : Elab (Exp procs n) := do
  let mut variant := none
  let mut args' := []
  for v in args do
    match ← head? v with
    | some ("variant", [e]) =>
      if variant.isSome then fail sp "call: two variants"
      variant := some e
    | some ("variant", _) => fail sp "variant: expected 1 argument"
    | _ => args' := v :: args'
  let args := args'.reverse
  let expr := expr s sp
  let type := type s sp
  let mk (k : ExpKind procs n) : Elab (Exp procs n) := return .mk sp.span k
  let not (e : Exp procs n) : Exp procs n := if args.isEmpty then .mk sp.span (.bool true) else .mk sp.span (.unop .not e)
  let withProof (k : Exp procs n → OptExp procs n → ExpKind procs n) : Elab (Exp procs n) := do
    match args with
    | [e] => mk (k (← expr e) .none)
    | [e, pf] => mk (k (← expr e) (.some (← expr pf)))
    | _ => fail sp "expected 1 or 2 arguments"
  let unary (k : Exp procs n → ExpKind procs n) : Elab (Exp procs n) := do
    let [e] := args | fail sp "expected 1 argument"
    mk (k (← expr e))
  let tuple (es : List (Exp procs n)) : Exp procs n := match es with
    | [] => .mk sp.span .unit
    | [e] => e
    | es => .mk sp.span (.list es)
  let inLoop : Elab (IO.Ref Bool) := do
    let some hasBreak := s.loop | fail sp "can't break, not in a loop"
    return hasBreak
  match x with
  | "+" => return nary sp.span .add (.int 0) (← args.mapM expr)
  | "and" => return nary sp.span .and (.bool true) (← args.mapM expr)
  | "or" => return nary sp.span .or (.bool false) (← args.mapM expr)
  | "band" => return nary sp.span .band (.int (-1)) (← args.mapM expr)
  | "bor" => return nary sp.span .bor (.int 0) (← args.mapM expr)
  | "bxor" => return nary sp.span .bxor (.int 0) (← args.mapM expr)
  /- `mm0-rs` parses this as a boolean operation -/
  | "bnot" => if args.isEmpty then mk (.int (-1)) else return not (nary sp.span .bor .unit (← args.mapM expr))
  | "not" => return not (nary sp.span .or .unit (← args.mapM expr))
  | "max" | "min" =>
    if args.isEmpty then fail sp "expected 2 arguments"
    return nary sp.span (if x == "max" then .max else .min) .unit (← args.mapM expr)
  | "<=" | "<" | "=" | "!=" =>
    if args.isEmpty then fail sp "expected 2 arguments"
    return chain sp.span ((Binop.all.lookup x).getD .eq) (← args.mapM expr)
  | "*" => match args with
    | [e] => mk (.deref (← expr e))
    | _ => return nary sp.span .mul (.int 1) (← args.mapM expr)
  | "-" => match args with
    | [] => fail sp "expected 1 or more arguments"
    | [e] => mk (.unop .neg (← expr e))
    | _ => return nary sp.span .sub .unit (← args.mapM expr)
  | "shl" | "shr" =>
    let [a, b] := args | fail sp "expected 2 arguments"
    mk (.binop (if x == "shl" then .shl else .shr) (← expr a) (← expr b))
  | ":" | "as" =>
    let [e, t] := args | fail sp "expected 2 arguments"
    let e ← expr e
    let t ← type t
    mk (if x == ":" then .typed e t else .as e t)
  | "list" => mk (.list (← args.mapM expr))
  | "assert" => mk (.assert (nary sp.span .and (.bool true) (← args.mapM expr)))
  | "index" => match args with
    | [a, i] => mk (.index (← expr a) (← expr i) .none)
    | [a, i, pf] => mk (.index (← expr a) (← expr i) (.some (← expr pf)))
    | _ => fail sp "expected 2 or 3 arguments"
  | "slice" => match args with
    | [a, i, n] => mk (.slice (← expr a) (← expr i) (← expr n) .none)
    | [a, i, n, pf] => mk (.slice (← expr a) (← expr i) (← expr n) (.some (← expr pf)))
    | _ => fail sp "expected 3 or 4 arguments"
  | "ghost" => mk (.ghost (tuple (← args.mapM expr)))
  | "return" => mk (.return (← args.mapM expr))
  | "cast" => withProof .cast
  | "pun" => withProof .pun
  | "sn" => withProof .sn
  | "uninit" => if args.isEmpty then mk .uninit else fail sp "expected 0 arguments"
  | "pure" => mm0 s sp args
  | "ref" => unary .ref
  | "&" => unary .borrow
  | "typeof!" => unary .typeof
  | "typeof" => unary fun e => .typeof (.mk sp.span (.ref e))
  | "sizeof" =>
    let [t] := args | fail sp "expected 1 argument"
    mk (.sizeof (← type t))
  | "unreachable" => match args with
    | [] => mk (.unreachable (.mk sp.span .hole))
    | _ => unary .unreachable
  | "break" =>
    (← inLoop).set true
    mk (.break (tuple (← args.mapM expr)))
  | "continue" =>
    discard inLoop
    mk (.continue (← args.mapM expr) (← variant.mapM expr))
  | _ =>
  if isPrimitive x then fail sp "parse_expr unimplemented entity type"
  let some (_, item) := program.find? x | fail sp s!"unknown function '{x}'"
  let applied (f : Callee procs) (sig : Signature) : Elab (Exp procs n) := do
    let expected := sig.tyParams + sig.params.length
    if args.length != expected then fail sp s!"{x}: expected {expected} arguments"
    let (tys, args) := args.splitAt sig.tyParams
    mk (.call hdSpan.span x f sig (← tys.mapM type) (← args.mapM expr) (← variant.mapM expr))
  match item with
  | .failed _ => mk .failed
  | .const c => mk (.const x c)
  | .global _ => fail sp s!"variable '{x}' not found. A global with this name exists but must be imported into \
      scope with\n  (global {x})\nin the function signature."
  | .type _ => fail sp "parse_expr unimplemented entity type"
  | .syscall i sig => applied (.syscall i) sig
  | .proc i sig => applied (.proc i) sig

private partial def mm0 (s : Scope n) (sp : FileSpan) (args : List Val) : Elab (Exp procs n) := do
  let some last := args.getLast? | fail sp "expected 1 argument"
  let defs ← args.dropLast.mapM fun v => do
    let sp ← spanOf sp v
    let some (":=", [lhs, rhs]) ← head? v | fail sp "'pure' syntax error"
    let some x ← lhs.atom? | failOn sp lhs "pure: expected an atom"
    return (x, ← expr s sp rhs)
  let (e, vars) ← (template s sp [] last).run defs.toArray
  return .mk sp.span (.mm0 (← newId) e (vars.toList.map (·.2)))

partial def type (s : Scope n) (base : FileSpan) (v : Val) : Elab (TyExp procs n) := do
  let sp ← spanOf base v
  /- Like in `mm0-rs`, some errors about a name without arguments are at the expression around it -/
  let (hd, args, hdSpan) ← match ← v.elements with
    | (hd :: args, _) => pure (hd, args, ← spanOf base hd)
    | ([], tl) => if ← tl.isNil then return .const .unit else pure (v, [], base)
  let expr := expr s sp
  let type := type s sp
  let badArgs {α} : Elab α := fail sp "unexpected number of arguments"
  let value : Elab (TyExp procs n) := return .pure (← expr v)
  let some x ← hd.atom?
    | match ← name? hd, args with
      | some "if", [c, t, e] => return .ite (← expr c) (← type t) (← type e)
      | some "if", _ => fail hdSpan "unexpected number of arguments"
      | some "match", c :: bs =>
        let c ← expr c
        branches s sp c none (fun s v => MM0.Mmc.Parser.type s sp v) .ite bs
      | some "match", [] => fail sp "match: syntax error"
      | _, _ => value
  if x == "_" then return .infer sp.span
  if let some t := IntTy.all.lookup x then
    if args.isEmpty then return .const (.int t) else badArgs
  match x, args with
  | "if", [c, t, e] => return .ite (← expr c) (← type t) (← type e)
  | "bool", [] => return .const .bool
  | "Input", [] => return .const .input
  | "Output", [] => return .const .output
  | "array", [t, k] => return .array (← type t) (← expr k)
  | "own", [t] => return .unary .own (← type t)
  | "ref", [t] => return .reference .ref (← type t)
  | "&", [t] => return .reference .shr (← type t)
  | "&sn", [e] => return .addr (← expr e)
  | "sn", [e] => return .sn (← expr e)
  | "list", ts | "*", ts => return .nary .list (← ts.mapM type)
  | "and", ts => return .nary .and (← ts.mapM type)
  | "or", ts => return .nary .or (← ts.mapM type)
  | "moved", [t] => return .unary .moved (← type t)
  | "ghost", [t] => return .unary .ghost (← type t)
  | "?", [t] => return .unary .uninit (← type t)
  | "->", [a, b] => return .binary .imp (← type a) (← type b)
  | "-*", [a, b] => return .binary .wand (← type a) (← type b)
  | ":>", [e, t] => return .hasTy (← expr e) (← type t)
  | "struct", _ => return .struct (← fields s base args).val
  | "al", _ :: _ =>
    let ⟨s, ps⟩ ← patterns s base args.dropLast
    return .all ps (← MM0.Mmc.Parser.type s sp (args.getLast?.getD v))
  | "ex", _ :: _ => unsupported sp "the type 'ex'"
  | _, _ =>
  if types.contains x then badArgs
  if ops.contains x then return ← value
  match program.find? x with
  | some (_, .type d) =>
    if args.length != d.tyParams + Arg.count d.params then fail hdSpan "unexpected number of arguments"
    let (tys, args) := args.splitAt d.tyParams
    return .user sp.span x d (← tys.mapM type) (← args.mapM expr)
  | some _ => fail hdSpan "expected a type"
  | none =>
    if !args.isEmpty then fail hdSpan s!"unknown type constructor '{x}'"
    /- The last parameter with this name -/
    let some i := s.tyParams.reverse.idxOf? x | fail sp s!"unknown type variable '{x}'"
    return .const (.param (s.tyParams.length - 1 - i))

partial def pattern (s : Scope n) (base : FileSpan) (v : Val) : Elab (Binding (PatExp procs n)) := do
  let sp ← spanOf base v
  if let some x ← v.atom? then return ⟨s.push x, .name sp.span x (← newId)⟩
  match ← head? v with
  | some (":", [p, t]) =>
    let t ← type s sp t
    let ⟨s, p⟩ ← pattern s sp p
    return ⟨s, .typed p t⟩
  | some (":", _) => fail sp "':' syntax error"
  | some ("ghost", [p]) => pattern s sp p
  | some ("ghost", ps) => tuple sp ps
  | _ =>
    let some ps ← v.list? | fail sp s!"tuple pattern syntax error: {← display v}"
    tuple sp ps
where
  tuple (sp : FileSpan) (ps : List Val) : Elab (Binding (PatExp procs n)) := do
    let ⟨s, ps⟩ ← patterns s sp ps
    return ⟨s.push "_", .tuple sp.span ps⟩

private partial def patterns (s : Scope n) (base : FileSpan) : List Val → Elab (Binding (PatExps procs n))
  | [] => return ⟨s, .nil⟩
  | v :: vs => do
    let ⟨s, p⟩ ← pattern s base v
    let ⟨s, ps⟩ ← patterns s base vs
    return ⟨s, .cons p ps⟩

/-- Parse a parameter or a field, followed by something else. -/
private partial def param (s : Scope n) (base : FileSpan) (a : Annotations) (v : Val) :
    Elab (Binding fun m => {k : Nat} → Params procs m k → Params procs n k) := do
  let sp ← spanOf base v
  let attr (x : Option Atom) : ArgAttr := {
    isMut := a.isMut
    global? := do match program.find? (← x.filter fun _ => a.isGlobal) with
      | some (_, .global t) => some t
      | _ => none }
  match ← head? v with
  | some (":", _) =>
    let ⟨s, p⟩ ← pattern s base v
    return ⟨s, .arg sp.span (attr none) p⟩
  | some (":=", [lhs, rhs]) =>
    let rhs ← expr s sp rhs
    let ⟨s, p⟩ ← pattern s sp lhs
    return ⟨s, (.let sp.span (attr none) p rhs ·)⟩
  | some (":=", _) => fail sp "':=' argument syntax error"
  | _ =>
    /- The name of a global variable is not brought into scope, like in `mm0-rs` -/
    let s' := s.push "_"
    if let some x := (← v.atom?).filter fun _ => a.isGlobal then
      return ⟨s', .arg sp.span (attr (some x)) (.name sp.span x (← newId))⟩
    return ⟨s', .arg sp.span (attr none) (.typed (.name sp.span "_" (← newId)) (← type s sp v))⟩

private partial def params (s : Scope n) (base : FileSpan) :
    List (Annotations × Val) → Elab (Binding (Params procs n))
  | [] => return ⟨s, .nil⟩
  | (a, v) :: vs => do
    let ⟨s, mk⟩ ← param s base a v
    let ⟨s, rest⟩ ← params s base vs
    return ⟨s, mk rest⟩

partial def fields (s : Scope n) (base : FileSpan) (vs : List Val) : Elab (Binding (Params procs n)) := do
  let vs := (← vs.mapM (annotated base {})).flatten
  for (a, v) in vs do
    if a.out.isSome then failOn base v "'out' not expected here"
    if a.isMut then failOn base v "'mut' not expected here"
  params s base vs

partial def block (s : Scope n) (sp : FileSpan) : List Val → Elab (Block procs n)
  | [] => return .done .none
  | v :: vs => do
    let here ← spanOf sp v
    let (v, rs) ← match ← head? v with
      | some ("with", v :: rs) => pure (v, ← renames here rs)
      | _ => pure (v, {})
    let isAssign := match ← head? v with
      | some (":=", _) | some ("<-", _) => true
      | _ => false
    if isAssign then
      let here ← spanOf sp v
      match ← assignment here v with
      | .define lhs rhs =>
        let rhs ← expr s sp rhs
        let ⟨s, p⟩ ← pattern (← Scope.rename s rs.old) sp lhs
        return .let p rhs (← block (← Scope.rename s rs.new) sp vs)
      | .assign lhs rhs =>
        let a ← assign s here lhs rhs rs
        if vs.isEmpty then return .done (.some (a.toExp here.span))
        let h := Nat.le_add_right n a.old.length
        let s := a.new.foldl (fun s (x, i) => s.alias x (i.castLE h)) (s.pushOld a.old)
        return .assign here.span a.lhs a.rhs a.old (← block s sp vs)
    if let (hd :: _, _) ← v.elements then
      if let some ("begin", _ :: _) ← head? hd then unsupported here "a labeled block"
    let e ← expr s sp v
    if vs.isEmpty then return .done (.some e)
    return .effect e (← block s sp vs)

end

/-! ### Items -/

/-- An item, where the parts that depend on the other items have not been parsed. -/
inductive RawItem where
  | proc (isFunc : Bool) (syscall : Option Syscall) (name : Atom) (nameSpan : FileSpan) (header : List Val)
    (body : List Val)
  | decl (isConst : Bool) (isIntrinsic : Bool) (lhs rhs : Val)
  | type (isStruct isIntrinsic : Bool) (header : Val) (value : List Val)

/-- Remove the names at the start of a list of parameters. -/
private def tyParams (isParam : Atom → Bool) : List Val → BaseIO (List Atom × List Val)
  | [] => return ([], [])
  | v :: vs => do
    let some x := (← v.atom?).filter isParam | return ([], v :: vs)
    let (xs, vs) ← tyParams isParam vs
    return (x :: xs, vs)

/-- A parameter whose value is changed by a procedure. -/
private structure MutParam where
  name : Atom
  span : FileSpan
  index : Nat

/-- Find the new values among the results of a procedure. -/
private def outNames (muts : List MutParam) (sp : FileSpan) (rets : List (Annotations × Val)) :
    Elab (List MutParam) := do
  let mut outs := []
  for (a, v) in rets do
    let here ← spanOf sp v
    if let some x := a.out then
      let isPattern := (← head? v).isSome
      let name := (← singleName? v).filter fun _ => isPattern
      let x := if x == "_" then name.getD "_" else x
      let some m := muts.find? (·.name == x) | fail here "'out' does not reference a 'mut' in the function arguments"
      if outs.any (·.index == m.index) then fail here "two 'out' arguments to one 'mut'"
      outs := outs ++ [m]
    if a.isMut then fail here "'mut' not permitted on function returns"
    if let some (":=", _) ← head? v then fail here "assignment not permitted here"
  return outs

/-- Parse the results of a procedure. The new values come first. -/
private def results (s : Scope n) (sp : FileSpan) (implicit outs : List MutParam) (rets : List (Annotations × Val)) :
    Elab (Results procs n) :=
  match implicit with
  | m :: implicit => return .out ⟨m.index, m.name, m.span.span, none⟩ (← results (s.push "_") sp implicit outs rets)
  | [] => go s outs rets
where
  go {n} (s : Scope n) : List MutParam → List (Annotations × Val) → Elab (Results procs n)
    | m :: outs, (_, v) :: rets => do
      let (x, ty) ← match ← head? v with
        | some (":", [p, t]) =>
          let t ← type program s sp t
          if let some (":", _) ← head? p then failOn sp v "double type ascription not permitted here"
          let some x ← singleName? p | failOn sp p "tuple pattern not permitted in 'out' returns"
          pure (x, t)
        | _ => pure ("_", ← type program s sp v)
      return .out ⟨m.index, x, m.span.span, some ty⟩ (← go (s.push x) outs rets)
    | _, rets => return .rest (← params program s sp rets).val

/-- Parse a procedure. -/
private def procedure (full : FileSpan) (isFunc : Bool) (syscall : Option Syscall) (header body : List Val) :
    Elab (ProcExp procs) := do
  let (tyParams, header) ← tyParams (· != ":") header
  let isColon (v : Val) : BaseIO Bool := return (← v.atom?) == some ":"
  let mut before := []
  let mut rets := []
  let mut afterColon := false
  for v in header do
    if !afterColon && (← isColon v) then afterColon := true
    else if afterColon then rets := rets ++ [v] else before := before ++ [v]
  let params := (← before.mapM (annotated full {})).flatten
  let mut muts : List MutParam := []
  for ((a, v), index) in params.iter.zip (0...*).iter do
    let sp ← spanOf full v
    if a.out.isSome then fail sp "'out' not permitted on function arguments"
    if a.isMut then
      let name ← match ← head? v with
        | some (":", p :: _) | some (":=", p :: _) =>
          let some x ← singleName? p | fail sp "cannot use tuple pattern with 'mut'"
          pure x
        | _ => pure (((← v.atom?).filter fun _ => a.isGlobal).getD "_")
      if muts.any (·.name == name) then fail sp "'mut' variables cannot shadow"
      muts := muts ++ [{ name, index, span := sp }]
  let ⟨s, args⟩ ← Parser.params program { tyParams : Scope 0 } full params
  let results := (← rets.mapM (annotated full {})).flatten
  let outs ← outNames muts full results
  if (results.dropWhile (·.1.out.isSome)).any (·.1.out.isSome) then
    fail full "out parameters must precede regular function returns"
  let implicit := muts.filter fun m => !outs.any (·.index == m.index)
  let results ← Parser.results program s full implicit outs results
  let variant ← match body with
    | [] => pure none
    | v :: _ =>
      if syscall.isSome then fail full "intrinsic: unexpected body"
      variant? program s full v
  return .mk isFunc tyParams.length args results variant (← block program s full body)

/-- The name of a type that is declared. -/
def typeName (full : FileSpan) (header : Val) : Elab (Atom × FileSpan) := do
  if let some x ← header.atom? then return (x, ← spanOf full header)
  let (x :: _, _) ← header.elements | failOn full header "typedef: syntax error"
  let some name ← x.atom? | failOn full x "typedef: expected an atom"
  return (name, ← spanOf full x)

/-- Parse the inside of an item. -/
def item (full : FileSpan) : RawItem → Elab (ItemExp procs)
  | .proc isFunc syscall _ _ header body => return .proc syscall (← procedure program full isFunc syscall header body)
  | .decl isConst isIntrinsic lhs rhs => do
    let rhs ← expr program ({} : Scope 0) full rhs
    let ⟨_, p⟩ ← pattern program {} full lhs
    if isIntrinsic then
      failOn full lhs (if (← singleName? lhs).isSome then "unknown intrinsic" else
        "pattern matching is not allowed in intrinsics")
    return .decl isConst p rhs
  | .type isStruct isIntrinsic header value => do
    let (name, nameSpan) ← typeName full header
    let (tyParams, args) ← tyParams (fun _ => true) ((← header.elements).1.drop 1)
    let ⟨s, args⟩ ← fields program { tyParams : Scope 0 } full args
    if isIntrinsic && !intrinsicTypes.contains name then fail nameSpan "unknown intrinsic"
    let value ← match isStruct, value with
      | true, _ =>
        let ⟨_, fs⟩ ← fields program s full value
        pure (.struct fs)
      | false, [t] => type program s full t
      | false, _ => fail full "typedef: syntax error"
    return .type tyParams.length args value

/-- Parse the outside of items. Several items of the same kind can be in a group. -/
partial def items (base : FileSpan) (isIntrinsic : Bool) (v : Val) : Elab (List (Elab (FileSpan × RawItem))) := do
  let sp ← spanOf base v
  match ← head? v with
  | some ("intrinsic", vs) => return (← vs.mapM (items base true)).flatten
  | some ("proc", vs) => return [proc sp false vs]
  | some ("func", vs) => return [proc sp true vs]
  | some ("const", vs) => return vs.map (decl true)
  | some ("global", vs) => return vs.map (decl false)
  | some ("typedef", vs) => return [do
    let [header, value] := vs | fail sp "typedef: syntax error"
    return (sp, .type false isIntrinsic header [value])]
  | some ("struct", vs) => return [do
    let header :: fields := vs | fail sp "struct: expecting name"
    return (sp, .type true isIntrinsic header fields)]
  | _ => return [do fail sp s!"MMC: unknown top level item: {← display v}"]
where
  proc (full : FileSpan) (isFunc : Bool) : List Val → Elab (FileSpan × RawItem)
    | [] => fail full "func/proc: syntax error"
    | hd :: body => do
      let raw (v : Val) (name : Atom) (header : List Val) : Elab (FileSpan × RawItem) := do
        let sp ← spanOf full v
        let syscall ← if isIntrinsic then
          let some i := Syscall.all.lookup name | fail sp "unknown intrinsic"
          pure (some i) else pure none
        return (full, .proc isFunc syscall name sp header body)
      match ← hd.unwrap with
      | .atom x => raw hd x []
      | .list (x :: header) | .dotted (x :: header) _ =>
        let some name ← x.atom? | failOn full x "func/proc syntax error: expecting an atom"
        raw x name header
      | .list [] => fail full "func/proc syntax error: expecting function name"
      | _ => fail full "func/proc: syntax error"
  decl (isConst : Bool) (v : Val) : Elab (FileSpan × RawItem) := do
    let sp ← spanOf base v
    match ← assignment sp v with
    | .define lhs rhs => return (sp, .decl isConst isIntrinsic lhs rhs)
    | .assign .. => fail sp "decl: assignment not allowed here"

end Parser

end MM0.Mmc
