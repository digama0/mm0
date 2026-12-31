import MM0.Elab.Monad

/-! Elaborating delimiters, notations and coercions. -/

namespace MM0

private def getTerm (x : Name) : Elab Term := do
  let some t := (← getEnv).term? x.text | throwAt x.span "term not declared"
  return t

private def checkArity (x : Name) (n : Nat) : Elab Unit := do
  liftExcept ((← getEnv).checkArity x.span x.text n)

/-- Change the notations, where the error has the position of the old definition. -/
private def updateParser (sp : Span) (msg : String) (f : ParserEnv → Except FileSpan ParserEnv) : Elab Unit := do
  match f (← getEnv).parser with
  | .ok pe => modifyParser fun _ => pe
  | .error old => throwE (.error sp msg [(old, "declared here")])

private def addConst (c : ConstExpr) (p : Prec) : Elab Unit := do
  let tk := c.token.toString
  if tk == "(" || tk == ")" then throwAt c.span "parentheses are not allowed in notations"
  let pos ← fileSpan c.span
  updateParser c.span "constant already declared with a different precedence" (·.addConst tk pos p)

/-- Add a notation for a term, which starts with a constant or has it as its first infix constant. -/
private def addNota (x : Name) (c : ConstExpr) (isInfix : Bool) (right : Option Bool) (args : Nat)
    (lits : List Literal) : Elab Unit := do
  let tk := c.token.toString
  let info := { span := ← fileSpan x.span, term := x.text, args, right, lits }
  updateParser x.span s!"constant '{tk}' already declared" (·.addNota isInfix tk info)

/-- The next higher precedence. -/
private def bump (sp : Span) : Prec → Elab Prec
  | .max => throwAt sp "infix constants cannot have prec max"
  | .num n => if n == 0xffffffff then throwAt sp "precedence out of range" else return .num (n + 1)

private def bumpIf (b : Bool) (sp : Span) (p : Prec) : Elab Prec := if b then bump sp p else return p

def elabSimpleNota (n : SimpleNota) : Elab Unit := do
  let { kind, name, const, prec } := n
  let args := (← getTerm name).arity
  match kind with
  | .prefix =>
    addConst const prec
    addNota name const false true args <| (List.range args).map fun i =>
      .var i (if i + 1 == args then prec else .max)
  | .infix right =>
    if prec == .max then throwAt name.span "max prec not allowed for infix"
    let next ← bump name.span prec
    checkArity name 2
    let (l, r) := if right then (next, prec) else (prec, next)
    addConst const prec
    addNota name const true right 2 [.var 0 l, .const const.token.toString, .var 1 r]

def elabCoercion (x source target : Name) : Elab Unit := do
  discard <| getTerm x
  for s in [source, target] do
    unless (← getEnv).sorts.contains s.text do throwAt s.span "sort not declared"
  checkArity x 1
  let pos ← fileSpan x.span
  let env ← liftExcept ((← getEnv).addCoe x.span source.text target.text pos x.text)
  modifyEnv fun _ => env

/-! ### General notations -/

/-- The state is the list of variables that have been used. -/
private abbrev NotaM := StateRefT (List Nat) Elab

private def notaVar (n : GenNota) (x : Name) : NotaM Nat := do
  let some i := n.binders.findIdx? (·.name.any (·.text == x.text)) | throwAt x.span "variable not found"
  if (← get).contains i then throwAt x.span "variable used twice in notation"
  modify (i :: ·)
  return i

/-- Elaborate the literals after the first constant, which has a precedence. The result also has the
associativity, which can depend on the last literal. -/
private def notaLiterals (n : GenNota) (c : ConstExpr) (p : Prec) (right : Option Bool) :
    List LiteralExpr → NotaM (Option Bool × List Literal)
  | [] => return (right, [])
  | .const c' q :: lits => do
    addConst c' q
    let (right, lits) ← notaLiterals n c p right lits
    return (right, .const c'.token.toString :: lits)
  | .var x :: lits => do
    let (right, q) ← match lits with
      | [] =>
        let some r := right <|> n.prec.map (·.2)
          | throwAt n.name.span "general infix notation requires explicit associativity"
        pure (some r, ← bumpIf (!r) c.formula p)
      | .const c' q :: _ => pure (right, ← bump c'.formula q)
      | .var _ :: _ => pure (right, .max)
    let i ← notaVar n x
    let (right, lits) ← notaLiterals n c p right lits
    return (right, .var i q :: lits)

def elabGenNota (n : GenNota) : Elab Unit := do
  let sp := n.name.span
  let args := (n.binders.filter (·.kind != .dummy)).length
  discard <| getTerm n.name
  checkArity n.name args
  for bi in n.binders do
    match bi.kind with
    | .dummy => throwAt bi.nameSpan "dummies not permitted in notation declarations"
    | .anon => throwAt bi.nameSpan "all variables must be used in notation declaration"
    | _ => pure ()
  let mm0Mode := (← read).mm0Mode
  if mm0Mode && n.prec.isSome then
    throwAt sp "(MM0 mode) generalized infix precedence specifier not allowed"
  let ((isInfix, c, right, lits), used) ← StateRefT'.run (s := []) do
    match n.lits with
    | [] => throwAt sp "notation requires at least one literal"
    | .const c p :: lits =>
      addConst c p
      let (right, lits) ← notaLiterals n c p true lits
      pure (false, c, right, lits)
    | .var x :: rest =>
      if mm0Mode then throwAt x.span "(MM0 mode) generalized infix notations not allowed"
      match rest with
      | [] => throwAt x.span "notation requires at least one constant"
      | .var y :: _ => throwAt y.span "notation cannot start with two variables"
      | .const c p :: lits =>
        let right ← n.prec.mapM fun (q, r) => do
          if p != q then throwAt c.formula "notation precedence must match first constant"
          return r
        let i ← notaVar n x
        let q ← bumpIf (right.getD false) c.formula p
        addConst c p
        let (r, lits) ← notaLiterals n c p right lits
        pure (true, c, some (r.getD false), .var i q :: .const c.token.toString :: lits)
  for (bi, i) in n.binders.iter.zip (0...*).iter do
    unless used.contains i do throwAt bi.nameSpan "variable not used in notation"
  addNota n.name c isInfix right args lits

end MM0
