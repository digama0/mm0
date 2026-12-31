import MM0.Elab.Monad
import MM0.Env.MathParser

/-! Compiling s-expressions to code. -/

namespace MM0

/-- The names of the local variables in scope, with the most recent one first. -/
inductive Scope : Nat → Type where
  | nil : Scope 0
  | cons {n : Nat} (x : Atom) (sc : Scope n) : Scope (n + 1)

namespace Scope

def find? (x : Atom) : Scope n → Option (Fin n)
  | nil => none
  | cons y sc => if x == y then some 0 else (sc.find? x).map .succ

/-- Add some variables, where the last one is the most recent. -/
def push (sc : Scope n) : (xs : List Atom) → Scope (n + xs.length)
  | [] => sc
  | x :: xs => Nat.succ_add_eq_add_succ n xs.length ▸ (cons x sc).push xs

def append (sc : Scope n) : Scope m → Scope (n + m)
  | nil => sc
  | cons x xs => cons x (sc.append xs)

end Scope

/-- How an expression is used. -/
structure Use where
  /-- Is the value of the expression used? If not then parts of it are not compiled. -/
  keep : Bool := true
  /-- Is this the last thing evaluated in a function? -/
  isTail : Bool := false

namespace Use

def value : Use := {}
def effect : Use := { keep := false }
def tail : Use := { isTail := true }
def nonTail (u : Use) : Use := { u with isTail := false }

end Use

/-- A sequence of items, with the scope after it. -/
structure Sequence (n : Nat) where
  {size : Nat}
  scope : Scope size
  items : Items n size

/-- The parameters of a function. -/
structure Params where
  names : List Atom
  rest : Option Atom := none

/-- The name in a definition such as `(def ((f x) y) ...)`, and the parameters. -/
structure DefHead where
  span : Span
  name : Atom
  params : List (List SExpr × Option SExpr) := []

/-- A pattern that comes after `a` variables, and the names of all variables up to the end of it. -/
structure ScopedPattern (n a : Nat) where
  {vars : Nat}
  pat : Pattern n a vars
  names : Scope (a + vars)

structure ScopedPatterns (n a : Nat) where
  {len vars : Nat}
  pats : Patterns n a len vars
  names : Scope (a + vars)

namespace LispParser

def constant (sp : Span) (v : Val) : Elab (Ir n) := return .const (.annot (← fileSpan sp) v)

/-- An atom that is not a keyword. -/
def atom (sp : Span) (x : Atom) : Elab Atom := do
  if (Syntax.ofName? x).isSome then throwAt sp "keyword in invalid position"
  return x

def ident (e : SExpr) : Elab Atom :=
  match e.kind with
  | .atom x => atom e.span x
  | _ => throwAt e.span "expected an identifier"

def formula (f : Formula) : Elab QExpr := do
  let ctx ← read
  let cfg := { mm0Mode := ctx.mm0Mode, checkParens := (← getOptions).checkParens, env := (← getEnv).parser }
  let (e, warnings) := QExpr.parse cfg ctx.source f
  let e ← liftExcept e
  warnings.forM report
  return e

private def constants (es : List (Ir n)) : Option (List Val) :=
  es.mapM fun | .const v => some v | _ => none

/-- Make a list. Lists of constants are evaluated at compile time. -/
def list (sp : Span) (es : List (Ir n)) : Elab (Ir n) :=
  match constants es with
  | some vs => constant sp (.list vs)
  | none => return .list sp (.ofList es)

/-- Make a list with a given tail. -/
def dotted (sp : Span) (es : List (Ir n)) (r : Ir n) : Ir n :=
  match es, r with
  | [], r => r
  | es, .const (.list vs) => .list sp (.ofList (es ++ vs.map .const))
  | es, r => match constants es, r with
    | some vs, .const v => .const (.dottedList vs v)
    | _, r => .dotted (.ofList es) r

/-- Evaluate some items before an expression. -/
def sequence (is : Items n m) (e : Ir m) : Ir n :=
  match is, e with
  | is, .seq is' e => .seq (is.append is') e
  | .nil, e => e
  | is, e => .seq is e

/-- Ignore the value of an item. -/
def discardValue : Item n m → Item n m
  | .eval e => .effect e
  | i => i

partial def isDefine (e : SExpr) : Bool :=
  match e.kind with
  | .doc _ e => isDefine e
  | .list (⟨_, .atom "def"⟩ :: _ :: _) => true
  | _ => false

partial def defHead (e : SExpr) (params : List (List SExpr × Option SExpr) := []) : Elab DefHead := do
  match e.kind with
  | .atom x => return { span := e.span, name := ← atom e.span x, params }
  | .list (hd :: xs) => defHead hd ((xs, none) :: params)
  | .dottedList (hd :: xs) y => defHead hd ((xs, some y) :: params)
  | _ => throwAt e.span "def: invalid spec"

def parameters (xs : List SExpr) (rest : Option SExpr) : Elab Params :=
  return { names := ← xs.mapM ident, rest := ← rest.mapM ident }

def mkLambda (sp : Span) (arity : Arity) (body : Ir (n + arity.vars)) : Elab (Ir n) := do
  return .lambda { pos := ← fileSpan sp, arity } body

def lambda (sc : Scope n) (sp : Span) (ps : Params) (body : {m : Nat} → Scope m → Elab (Ir m)) :
    Elab (Ir n) := do
  let sc := sc.push ps.names
  match ps.rest with
  | none => mkLambda sp (.exactly ps.names.length) (← body sc)
  | some y => mkLambda sp (.atLeast ps.names.length) (← body (.cons y sc))

/-- Find a variable. If it is a global that is already defined, then its value is used directly. -/
def resolve (sc : Scope n) (sp : Span) (x : Atom) : Elab (Ir n) := do
  if let some i := sc.find? x then return .var i
  if let some v ← getGlobal x then return .const v
  if let some b := Builtin.ofName? x then return .const (.proc (.builtin b))
  return .global sp x

/-- The bindings of a let expression, and the rest of the arguments. -/
def bindings : List SExpr → Elab (List (DefHead × List SExpr) × List SExpr)
  | [] => return ([], [])
  | ⟨sp, k⟩ :: es => do
    let .list ls := k | throwAt sp "let: invalid spec"
    let ls ← ls.mapM fun e => match e.kind with
      | .list (hd :: vs) => return (← defHead hd, vs)
      | _ => throwAt e.span "let: invalid spec"
    return (ls, es)

/-- Prepend some patterns to a pattern that matches the rest of the list. -/
def prefixed (ps : ScopedPatterns n a) (tail : {b : Nat} → Scope b → Elab (ScopedPattern n b)) :
    Elab (ScopedPattern n a) := do
  match ps with
  | ⟨.nil, names⟩ => tail names
  | ⟨ps, names⟩ =>
    let q ← tail names
    return { pat := .dotted ps q.pat, names := Nat.add_assoc .. ▸ q.names }

mutual

partial def expr (sc : Scope n) (u : Use) (e : SExpr) : Elab (Ir n) := do
  let sp := e.span
  match e.kind with
  | .atom "_" => constant sp (.atom "_")
  | .atom x =>
    discard <| atom sp x
    if u.keep then resolve sc sp x else return .const .undef
  | .dottedList _ r => throwAt r.span "cannot evaluate an improper list"
  | .number n => constant sp (.number n)
  | .string s => constant sp (.string s)
  | .bool b => constant sp (.bool b)
  | .undef => constant sp .undef
  | .doc _ e => expr sc u e
  | .formula f => qexpr sc u (← formula f)
  | .list [] => constant sp (.list [])
  | .list (hd :: es) =>
    let app (f : Ir n) : Elab (Ir n) := return .app u.isTail sp hd.span f (← items sc .value es).items
    match hd.kind with
    | .atom x =>
      if let some s := Syntax.ofName? x then special sc u s hd.span es
      else if x == "_" then throwAt hd.span "'_' is not a function"
      else app (← resolve sc hd.span x)
    | _ => app (← expr sc .value hd)

partial def qexpr (sc : Scope n) (u : Use) : QExpr → Elab (Ir n)
  | .ident _ x [] => constant x.span (.atom x.text)
  | .ident sp x es => app sp x es
  | .app sp tk t es => app sp ⟨tk, t⟩ es
  | .unquote _ e => do
    warnMM0 e.span "unquotation not allowed"
    expr sc u.nonTail e
where
  app (sp : Span) (x : Name) (es : List QExpr) : Elab (Ir n) := do
    let hd ← constant x.span (.atom x.text)
    list sp (hd :: (← es.mapM (qexpr sc u)))

/-- A sequence of expressions. Definitions are in scope for the following expressions. -/
partial def items (sc : Scope n) (u : Use) : List SExpr → Elab (Sequence n)
  | [] => return ⟨sc, .nil⟩
  | e :: es => do
    let ⟨sc, i⟩ ← item sc u e
    let ⟨sc, is⟩ ← items sc u es
    return ⟨sc, i.append is⟩

partial def item (sc : Scope n) (u : Use) (e : SExpr) : Elab (Sequence n) := do
  match e.kind with
  | .doc _ e => item sc u e
  | .list (⟨_, .atom "def"⟩ :: hd :: es) =>
    let hd ← defHead hd
    let v ← definition sc hd es
    return if hd.name == "_" then ⟨sc, .cons (.effect v) .nil⟩
      else ⟨.cons hd.name sc, .cons (.def v) .nil⟩
  | _ => return ⟨sc, .cons (.eval (← expr sc u e)) .nil⟩

/-- Evaluate some expressions, and return the last one. -/
partial def body (sc : Scope n) (u : Use) : List SExpr → Elab (Ir n)
  | [] => return .const .undef
  | [e] => do
    if isDefine e then return sequence (← item sc u e).items (.const .undef) else expr sc u e
  | e :: es => do
    let ⟨sc, is⟩ ← item sc .effect e
    let is := match is with
      | .cons i .nil => .cons (discardValue i) .nil
      | is => is
    return sequence is (← body sc u es)

/-- The value of a definition. Definitions of `_` are only evaluated for their effects. -/
partial def definition (sc : Scope n) (hd : DefHead) (es : List SExpr) : Elab (Ir n) := do
  match hd.params with
  | [] => body sc { keep := hd.name != "_" } es
  | params =>
    if hd.name == "_" then return .const .undef
    function sc hd.span (← params.mapM fun (xs, y) => parameters xs y) es

/-- A function that returns a function for each list of parameters after the first. -/
partial def function (sc : Scope n) (sp : Span) (params : List Params) (es : List SExpr) : Elab (Ir n) :=
  match params with
  | [] => body sc .tail es
  | ps :: rest => lambda sc sp ps fun sc => function sc sp rest es

partial def special (sc : Scope n) (u : Use) (s : Syntax) (sp : Span) (es : List SExpr) : Elab (Ir n) := do
  let atLeast1 (f : SExpr → List SExpr → Elab (Ir n)) : Elab (Ir n) :=
    match es with
    | e :: es => f e es
    | [] => throwAt sp "expected at least one argument"
  let matchArg {m} (sc : Scope (m + 1)) : Elab (Ir (m + 1)) :=
    return .match true sp (.var 0) (← branches sc .tail es)
  match s with
  | .begin => body sc u es
  | .define => atLeast1 fun hd es => do
    return .seq (.cons (.effect (← definition sc (← defHead hd) es)) .nil) (.const .undef)
  | .lambda => atLeast1 fun xs es => do
    unless u.keep do return .const .undef
    let ps ← match xs.kind with
      | .list xs => parameters xs none
      | .dottedList xs y => parameters xs (some y)
      | _ => pure { names := [], rest := ← ident xs }
    lambda sc sp ps fun sc => body sc .tail es
  | .quote => atLeast1 fun e _ => quote sc u e
  | .unquote => atLeast1 fun e _ => expr sc u e
  | .if => match es with
    | [c, t] => return .ite (← expr sc .value c) (← expr sc u.nonTail t) (.const .undef)
    | [c, t, f] => return .ite (← expr sc .value c) (← expr sc u.nonTail t) (← expr sc u.nonTail f)
    | _ => throwAt sp "expected two or three arguments"
  | .focus => return .focus sp (← items sc .value es).items
  | .let => do
    let (ls, es) ← bindings es
    letIn sc u ls es
  | .letrec => do
    let (ls, es) ← bindings es
    letrec sc u ls es
  | .setMergeStrategy => match es with
    | [x] => return .setMergeStrategy sp (← ident x) (.const .undef)
    | [x, f] => return .setMergeStrategy sp (← ident x) (← expr sc .value f)
    | _ => throwAt sp "expected one or two arguments"
  | .match => atLeast1 fun e brs => do
    return .match u.isTail sp (← expr sc .value e) (← branches sc u brs)
  | .matchFn => do mkLambda sp (.exactly 1) (← matchArg (.cons "_" sc))
  | .matchFns => do mkLambda sp (.atLeast 0) (← matchArg (.cons "_" sc))

partial def letIn (sc : Scope n) (u : Use) (ls : List (DefHead × List SExpr)) (es : List SExpr) :
    Elab (Ir n) := do
  match ls with
  | [] => body sc u es
  | (hd, vs) :: ls =>
    let v ← definition sc hd vs
    if hd.name == "_" then return sequence (.cons (.effect v) .nil) (← letIn sc u ls es)
    else return sequence (.cons (.def v) .nil) (← letIn (.cons hd.name sc) u ls es)

partial def letrec (sc : Scope n) (u : Use) (ls : List (DefHead × List SExpr)) (es : List SExpr) :
    Elab (Ir n) := do
  match ls with
  | [] => body sc u es
  | ls => refs sc ls
where
  /-- First define a reference for each binding. -/
  refs {m} (sc : Scope m) : List (DefHead × List SExpr) → Elab (Ir m)
    | [] => values sc ls
    | (hd, _) :: rest => return sequence (.cons .defRef .nil) (← refs (.cons hd.name sc) rest)
  /-- Then define the values. The reference is always at the same distance, because the number of
  values that were defined is the number of references that were already used. -/
  values {m} (sc : Scope m) : List (DefHead × List SExpr) → Elab (Ir m)
    | [] => body sc u.nonTail es
    | (hd, vs) :: rest => do
      let v ← definition sc { hd with name := "" } vs
      let e ← values (.cons hd.name sc) rest
      if h : ls.length - 1 < m then return sequence (.cons (.defRec ⟨ls.length - 1, h⟩ v) .nil) e
      else return sequence (.cons (.def v) .nil) e

partial def quote (sc : Scope n) (u : Use) (e : SExpr) : Elab (Ir n) := do
  let sp := e.span
  match e.kind with
  | .atom x => constant sp ((Syntax.ofName? x).elim (.atom x) .syntax)
  | .dottedList es r =>
    if let ⟨_, .atom "unquote"⟩ :: _ := es then throwAt sp "cannot evaluate an improper list"
    return dotted sp (← es.mapM (quote sc .value)) (← quote sc .value r)
  | .doc _ e => quote sc u e
  | .list [] => constant sp (.list [])
  | .list es => elements sp #[] es
  | _ => expr sc u e
where
  elements (sp : Span) (acc : Array (Ir n)) : List SExpr → Elab (Ir n)
    | [] => list sp acc.toList
    | ⟨sp', .atom "unquote"⟩ :: es => do
      let e :: _ := es | throwAt sp' "expected at least one argument"
      return dotted sp acc.toList (← expr sc u.nonTail e)
    | e :: es => do elements sp (acc.push (← quote sc u e)) es

partial def branches (sc : Scope n) (u : Use) : List SExpr → Elab (Branches n)
  | [] => return .nil
  | e :: es => return .cons (← branch sc u e) (← branches sc u es)

partial def branch (sc : Scope n) (u : Use) (e : SExpr) : Elab (Branch n) := do
  let .list (p :: es) := e.kind | throwAt e.span "match: improper syntax"
  let (cont, es) ← match es with
    | ⟨_, .list [⟨_, .atom "=>"⟩, x]⟩ :: es => pure (← ident x, es)
    | es => pure ("_", es)
  let { vars, pat, names } ← pattern sc .nil p
  let sc : Scope (n + vars) := sc.append (Nat.zero_add vars ▸ names)
  if cont == "_" then return .plain pat (← body sc u es)
  else return .withCont pat (← body (.cons cont sc) u.nonTail es)

partial def pattern (sc : Scope n) (vs : Scope a) (e : SExpr) : Elab (ScopedPattern n a) := do
  match e.kind with
  | .atom "_" => return ⟨.skip, vs⟩
  | .atom x =>
    discard <| atom e.span x
    if let some i := vs.find? x then return ⟨.eqVar i, vs⟩
    return ⟨.var, .cons x vs⟩
  | .list es => listPattern sc vs [] es
  | .dottedList es r => dottedPattern (pattern sc) (pattern sc) vs es r
  | _ => literalPattern sc vs (pattern sc) e

partial def literalPattern (sc : Scope n) (vs : Scope a) (nested : Scope a → SExpr → Elab (ScopedPattern n a))
    (e : SExpr) : Elab (ScopedPattern n a) := do
  match e.kind with
  | .number n => return ⟨.number n, vs⟩
  | .string s => return ⟨.string s, vs⟩
  | .bool b => return ⟨.bool b, vs⟩
  | .undef => return ⟨.undef, vs⟩
  | .doc _ e => nested vs e
  | .formula f => qexprPattern sc vs (← formula f)
  | _ => return ⟨.fail, vs⟩

partial def quotePattern (sc : Scope n) (vs : Scope a) (e : SExpr) : Elab (ScopedPattern n a) := do
  match e.kind with
  | .atom x => return ⟨.atom x, vs⟩
  | .dottedList es r => dottedPattern (quotePattern sc) (quotePattern sc) vs es r
  | .list es => match unquoted es with
    | some (es, e) => prefixed (← patterns (quotePattern sc) vs es) fun vs => pattern sc vs e
    | none => let ps ← patterns (quotePattern sc) vs es; return ⟨.list ps.pats, ps.names⟩
  | _ => literalPattern sc vs (quotePattern sc) e
where
  /-- Split a list that ends with `unquote e`. -/
  unquoted (acc : List SExpr) : Option (List SExpr × SExpr) :=
    match acc.reverse with
    | e :: ⟨_, .atom "unquote"⟩ :: es => some (es.reverse, e)
    | _ => none

/-- Parse patterns in order, where each one is in the scope of the variables of the earlier ones. -/
partial def patterns {α : Type} (f : {b : Nat} → Scope b → α → Elab (ScopedPattern n b)) (vs : Scope a) :
    List α → Elab (ScopedPatterns n a)
  | [] => return ⟨.nil, vs⟩
  | e :: es => do
    let p ← f vs e
    let ps ← patterns f p.names es
    return { pats := .cons p.pat ps.pats, names := Nat.add_assoc .. ▸ ps.names }

partial def dottedPattern (f g : {b : Nat} → Scope b → SExpr → Elab (ScopedPattern n b)) (vs : Scope a)
    (es : List SExpr) (r : SExpr) : Elab (ScopedPattern n a) := do
  let ps ← patterns f vs es
  let q ← g ps.names r
  return { pat := .dotted ps.pats q.pat, names := Nat.add_assoc .. ▸ q.names }

/-- A list pattern. Pattern keywords can appear anywhere in the list, where they match the tail. -/
partial def listPattern (sc : Scope n) (vs : Scope a) (before : List SExpr) :
    List SExpr → Elab (ScopedPattern n a)
  | [] => do let ps ← start; return ⟨.list ps.pats, ps.names⟩
  | hd :: args => do
    let sp := hd.span
    let bad (msg : String) : Elab (ScopedPattern n a) := throwAt sp msg
    let next := listPattern sc vs (hd :: before) args
    let .atom x := hd.kind | next
    match x, args with
    | "quote", [e] => prefixed (← start) fun vs => quotePattern sc vs e
    | "quote", _ => bad "expected one argument"
    | "mvar", [] => prefixed (← start) fun vs => return ⟨.mvarUnknown, vs⟩
    | "mvar", [⟨_, .atom "___"⟩] | "mvar", [⟨_, .atom "..."⟩] =>
      prefixed (← start) fun vs => return ⟨.mvarAny, vs⟩
    | "mvar", [b, s] => prefixed (← start) fun vs => do
      let p ← pattern sc vs b
      let q ← pattern sc p.names s
      return { pat := .mvar (.cons p.pat (.cons q.pat .nil)), names := Nat.add_assoc .. ▸ q.names }
    | "mvar", _ => bad "expected zero or two arguments"
    | "goal", [e] => prefixed (← start) fun vs => do
      let p ← pattern sc vs e
      return ⟨.goal p.pat, p.names⟩
    | "goal", _ => bad "expected one argument"
    | "and", _ => prefixed (← start) fun vs => do
      let ps ← patterns (pattern sc) vs args
      return ⟨.and ps.pats, ps.names⟩
    | "or", _ => prefixed (← start) fun vs => do
      let ps ← patterns (pattern sc) vs args
      return ⟨.or ps.pats, ps.names⟩
    | "not", _ => prefixed (← start) fun vs => do
      let ps ← patterns (pattern sc) vs args
      return ⟨.not (.and ps.pats), ps.names⟩
    | "?", f :: es => prefixed (← start) fun vs => do
      let f' ← expr sc .value f
      let ps ← patterns (pattern sc) vs es
      return { pat := .and (.cons (.test f.span f') ps.pats), names := Nat.zero_add _ ▸ ps.names }
    | "?", [] => bad "expected at least one argument"
    | "cons", [] => bad "expected at least one argument"
    | "cons", e :: es =>
      let last := (e :: es).getLast (by simp)
      prefixed (← patterns (pattern sc) vs (before.reverse ++ (e :: es).dropLast)) fun vs => pattern sc vs last
    | "__", [⟨_, .number n⟩] => let ps ← start; return ⟨.listAtLeast ps.pats n.toNat, ps.names⟩
    | "__", _ => bad "expected number after '__'"
    | x, args =>
      if x == "___" || x == "..." then
        unless args.isEmpty do throwAt sp "expected nothing after '...'"
        let ps ← start
        return ⟨.listAtLeast ps.pats 0, ps.names⟩
      else next
where
  /-- The patterns for the elements before the current one. -/
  start : Elab (ScopedPatterns n a) := patterns (pattern sc) vs before.reverse

partial def qexprPattern (sc : Scope n) (vs : Scope a) : QExpr → Elab (ScopedPattern n a)
  | .ident _ ⟨_, "_"⟩ [] => return ⟨.skip, vs⟩
  | .ident _ x [] => return ⟨.exprAtom x.text, vs⟩
  | .ident _ x es => app (if x.text == "_" then .skip else .atom x.text) es
  | .app _ _ x [] => return ⟨.exprAtom x, vs⟩
  | .app _ _ x es => app (.exprAtom x) es
  | .unquote _ e => pattern sc vs e
where
  app (hd : Pattern n a 0) (es : List QExpr) : Elab (ScopedPattern n a) := do
    let ps ← patterns (qexprPattern sc) vs es
    return { pat := .list (.cons hd ps.pats), names := Nat.zero_add _ ▸ ps.names }

end

/-- Compile a top level expression, with the doc comment for the definition it may contain. -/
partial def topLevel (isGlobal : Bool) (doc : String) (e : SExpr) : Elab (Ir 0) := do
  match isGlobal, e.kind with
  | _, .doc doc' e => topLevel isGlobal (if doc.isEmpty then doc' else s!"{doc}\n{doc'}") e
  | true, .list (⟨_, .atom "def"⟩ :: hd :: es) =>
    let hd ← defHead hd
    let v ← definition .nil hd es
    if hd.name == "_" then return .seq (.cons (.effect v) .nil) (.const .undef)
    -- A function that is the value of a global definition is displayed with its name
    let pos ← fileSpan hd.span
    let v := match v with
      | .lambda info b => .lambda { info with name := hd.name, pos } b
      | v => v
    return .globalDef e.span hd.span hd.name (if doc.isEmpty then none else some doc) v
  | _, _ => expr .nil .value e

/-- Compile an expression whose value closes the current goals. -/
def refine (e : SExpr) : Elab (Ir 0) := return .refine (← expr .nil .value e)

end LispParser

end MM0
