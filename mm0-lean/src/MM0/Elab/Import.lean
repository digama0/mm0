import MM0.Lisp.Eval

/-! Importing the definitions of other files. -/

namespace MM0

open Std (HashMap)

/-! ### Copying values

Files do not share mutable references with the files that import them, so all values have to be copied,
including the constants in the code of functions. -/

/-- Code with some number of variables. -/
private structure SomeCode where
  {scope : Nat}
  code : Ir scope

/-- The copies of everything that was already copied. References are identified by their numbers, and
the rest by address. The originals do not change, because they are in the environment of a file that
is finished. -/
private structure Copier where
  unique : IO.Ref Nat
  refs : IO.Ref (HashMap Nat LispRef)
  closures : IO.Ref (HashMap Nat Proc)
  vals : IO.Ref (HashMap USize Val)
  codes : IO.Ref (HashMap USize SomeCode)

namespace Copier

private abbrev CopyM := ReaderT Copier BaseIO

private def newId : CopyM Nat := do (← read).unique.modifyGet fun n => (n, n + 1)

/-- Copy something once. -/
private def memo [BEq κ] [Hashable κ] (table : Copier → IO.Ref (HashMap κ α)) (key : κ) (copy : CopyM α) :
    CopyM α := do
  let table := table (← read)
  if let some a := (← table.get)[key]? then return a
  let a ← copy
  table.modify (·.insert key a)
  return a

mutual

private partial def val (v : Val) : CopyM Val := do
  match v with
  | .list [] | .atom _ | .number _ | .string _ | .bool _ | .syntax _ | .undef | .mvar .. => return v
  | .annot pos v => return .annot pos (← val v)
  | .goal e => return .goal (← val e)
  | .proc p => return .proc (← proc p)
  | .list es => memo vals v.address do return .list (← es.mapM val)
  | .dotted es r => memo vals v.address do return .dotted (← es.mapM val) (← val r)
  | .atomMap m => memo vals v.address do
    return .atomMap (← m.toList.foldlM (init := ∅) fun m (k, v) => return m.insert k (← val v))
  | .ref id cell =>
    if let some r := (← (← read).refs.get)[id]? then return r.val
    -- The new reference has to exist before the value is copied, because there can be cycles
    let r : LispRef := ⟨← newId, ← Cell.new .undef⟩
    (← read).refs.modify (·.insert id r)
    r.set (← val (← cell.get))
    return r.val

private partial def proc : Proc → CopyM Proc
  | .closure id info env body => memo closures id do
    return .closure (← newId) info (← locals env) (← code body)
  | .cont k => return .cont { k with valid := ← IO.mkRef false }
  | .mergeMap s => return .mergeMap (← strategy s)
  | .mmcCompiler state => return .mmcCompiler (← IO.mkRef (← state.get))
  | p => return p

private partial def strategy : MergeStrategy → CopyM MergeStrategy
  | .replace => return .replace
  | .atomMap s => return .atomMap (← strategy s)
  | .custom f => return .custom (← val f)

private partial def locals : Locals n → CopyM (Locals n)
  | .nil => return .nil
  | .cons v env => return .cons (← val v) (← locals env)

/-- Copy the body of a function, which is shared by all closures for it. -/
private partial def code (e : Ir n) : CopyM (Ir n) := do
  let c ← memo codes e.address do return ⟨← ir e⟩
  if h : c.scope = n then return h ▸ c.code else ir e

private partial def ir (e : Ir n) : CopyM (Ir n) := do
  match e with
  | .const v => return .const (← val v)
  | .var _ | .global .. => return e
  | .list sp is => return .list sp (← items is)
  | .dotted is r => return .dotted (← items is) (← ir r)
  | .app isTail sp fnSpan f is => return .app isTail sp fnSpan (← ir f) (← items is)
  | .ite c t f => return .ite (← ir c) (← ir t) (← ir f)
  | .lambda info body => return .lambda info (← code body)
  | .match isTail sp e bs => return .match isTail sp (← ir e) (← branches bs)
  | .seq is e => return .seq (← items is) (← ir e)
  | .focus sp is => return .focus sp (← items is)
  | .setMergeStrategy sp x e => return .setMergeStrategy sp x (← ir e)
  | .globalDef full sp x doc e => return .globalDef full sp x doc (← ir e)
  | .refine e => return .refine (← ir e)

private partial def items : Items n m → CopyM (Items n m)
  | .nil => return .nil
  | .cons i is => return .cons (← item i) (← items is)

private partial def item : Item n m → CopyM (Item n m)
  | .eval e => return .eval (← ir e)
  | .effect e => return .effect (← ir e)
  | .def e => return .def (← ir e)
  | .defRef => return .defRef
  | .defRec i e => return .defRec i (← ir e)

private partial def branches : Branches n → CopyM (Branches n)
  | .nil => return .nil
  | .cons b bs => return .cons (← branch b) (← branches bs)

private partial def branch : Branch n → CopyM (Branch n)
  | .plain p e => return .plain (← pattern p) (← ir e)
  | .withCont p e => return .withCont (← pattern p) (← ir e)

private partial def pattern : Pattern n a k → CopyM (Pattern n a k)
  | .mvar ps => return .mvar (← patterns ps)
  | .goal p => return .goal (← pattern p)
  | .dotted ps p => return .dotted (← patterns ps) (← pattern p)
  | .list ps => return .list (← patterns ps)
  | .listAtLeast ps more => return .listAtLeast (← patterns ps) more
  | .and ps => return .and (← patterns ps)
  | .or ps => return .or (← patterns ps)
  | .not p => return .not (← pattern p)
  | .test sp f => return .test sp (← ir f)
  | p => return p

private partial def patterns : Patterns n a len k → CopyM (Patterns n a len k)
  | .nil => return .nil
  | .cons p ps => return .cons (← pattern p) (← patterns ps)

end

private def new (unique : IO.Ref Nat) : BaseIO Copier :=
  return { unique, refs := ← IO.mkRef ∅, closures := ← IO.mkRef ∅, vals := ← IO.mkRef ∅, codes := ← IO.mkRef ∅ }

end Copier

/-! ### Importing -/

private def importGlobal (sp : Span) (copier : Copier) (x : Atom) (d : LispData) : Elab Unit := do
  let d := { d with
    val := ← (Copier.val d.val).run copier
    merge := ← (Copier.strategy d.merge).run copier }
  let old := (← getEnv).lisp[x]?
  modifyEnv fun env => { env with stmts := env.stmts.push (.global x) }
  let set (d : LispData) := modifyEnv fun env => { env with lisp := env.lisp.insert x d }
  match old with
  | none | some { merge := .replace, .. } => set d
  | some old =>
    let val ← reporting d.val (applyMerge sp old.merge old.val d.val)
    if val.isDefStrict then set { old with val }
    else modifyEnv fun env => { env with lisp := env.lisp.erase x }

private def conflict (sp : Span) (new : FileSpan) (r : Redeclaration) : Diagnostic :=
  .error sp r.message [(new, "previously declared here"), (r.other, "previously declared here")]

/-- Add a sort, declaration or global from another environment. Conflicts are reported, or thrown if
the rest of the other environment cannot be used either. -/
private def importStmt (sp : Span) (other : Env) (copier : Copier) (s : StmtTrace) : Elab Unit := do
  match s with
  | .sort x =>
    let some s := other.sorts[x]? | return
    if let some r := (← getEnv).sortConflict? s then report (conflict sp s.span r)
    else modifyEnv (·.insertSort s)
  | .decl x =>
    let some d := other.decls[x]? | return
    if let some r := (← getEnv).declConflict? d then
      let e := conflict sp d.span r
      if (← getEnv).decls[x]?.any (·.kind == d.kind) then report e else throwE e
    else modifyEnv (·.insertDecl d)
  | .global x => other.lisp[x]?.forM (importGlobal sp copier x)
  | .output _ => modifyEnv fun env => { env with stmts := env.stmts.push s }

/-- Add everything in another environment to the current one. -/
def importEnv (sp : Span) (other : Env) : Elab Unit := reporting () do
  let copier ← Copier.new (← read).unique
  let result ← tryE (other.stmts.forM (importStmt sp other copier))
  modifyEnv fun env => { env with core := env.core.merge other.core fun
    | .sort s => env.sorts.contains s.name
    | d => env.decls.contains d.name }
  if let .error e := result then throwE e
  let (env, conflicts) := (← getEnv).mergeParser sp other.parser
  modifyEnv fun _ => env
  conflicts.forM report

end MM0
