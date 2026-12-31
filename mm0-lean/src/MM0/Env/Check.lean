import MM0.Env.Compare
import MM0.Print.Pretty

/-! Checking the statements of declarations, and the values of definitions.

The result is a declaration of the core language in `MM0.Core`. Its types say that it is correct, so it
is not possible to forget a check here. The checks are done in the same order as in `mm0-rs`, because
the first one that fails decides what the error is. -/

namespace MM0

open Std (HashMap HashSet)
open Core (VarSet BoundSort DummySort TermSort Ctx BVar RVar)

inductive VerifyError where
  /-- This is accepted without an error, but it is not proved. This happens if it uses something that has
  an error itself, and in one case where `mm0-rs` is not as strict as MM0 (see `Verify.unfold`). -/
  | unproved
  | tooManyVars
  | other (msg : String)

instance : ToString VerifyError where
  toString
    | .unproved => "Declaration is not proved"
    | .tooManyVars => s!"Maximum number of bound variables exceeded (max {maxBoundVars})"
    | .other msg => msg

namespace Verify

structure State where
  /-- The number of bound variables. -/
  bound : Nat := 0
  /-- The maximum number of bound variables. -/
  limit : Nat := maxBoundVars
  /-- The names of the dummy variables. -/
  dummies : HashSet Atom := ∅

abbrev M := StateRefT State (EIO VerifyError)

instance : Inhabited (M α) := ⟨throw .unproved⟩
instance : MonadLift (Except VerifyError) M := ⟨MonadExcept.ofExcept⟩

def check (b : Bool) (msg : String) : M Unit := unless b do throw (.other msg)

def badStructure : String := "Expression or proof store has structural issues"

/-- Add a bound variable. -/
def newBound : M Unit := do
  let st ← get
  if st.bound ≥ st.limit then throw .tooManyVars
  set { st with bound := st.bound + 1 }

/-! ### Sorts -/

section

variable (env : Env)

def sort (s : Atom) : Except VerifyError SortDecl := do
  let some s := env.sortDecl? s | throw (.other s!"sort {s} is not in the environment")
  return s

def boundSort (s : Atom) : Except VerifyError (BoundSort sorts) := do
  let s ← sort env s
  if h : s.info.strict = false then return ⟨s, h⟩
  else throw (.other "Bound variable declared in a `strict` sort")

def dummySort (s : Atom) : Except VerifyError (DummySort sorts) := do
  let s ← boundSort env s
  if h : s.sort.info.free = false then return ⟨s, h⟩
  else throw (.other "Dummy variable declared in a `free` sort")

private def termSort (s : Atom) : Except VerifyError (TermSort sorts) := do
  let s ← sort env s
  if h : s.info.pure = false then return ⟨s, h⟩
  else throw (.other "Term declared in a `pure` sort")

end

/-! ### Expressions -/

/-- Expressions, arguments and formulas of the core language. -/
abbrev CExpr (Γ : Ctx sorts b) (s : SortDecl) := Core.Expr signature Γ s
abbrev CArgs (Γ : Ctx sorts b) (Δ : Ctx sorts k) := Core.Args signature Γ Δ
abbrev CFormula (Γ : Ctx sorts b) := Core.Formula signature Γ

/-- An expression with its sort and variables, which are only computed once. -/
structure TypedExpr (Γ : Ctx sorts b) where
  sort : SortDecl
  expr : CExpr Γ sort
  free : VarSet Γ
  free_eq : free = expr.free
  vars : VarSet Γ
  vars_eq : vars = expr.vars

/-- The values of some arguments, with their variables. -/
structure TypedArgs (Γ : Ctx sorts b) (Δ : Ctx sorts k) where
  args : CArgs Γ Δ
  free : VarSet Γ
  free_eq : free = args.free
  vars : VarSet Γ
  vars_eq : vars = args.vars

/-- What can be wrong with an argument. -/
inductive ArgError where
  | sort (expected got : SortDecl)
  | notBound

def ArgError.toVerifyError (context : String) : ArgError → VerifyError
  | .sort s t =>
    -- These are different if the sort was declared again with different modifiers
    if s.name == t.name then .unproved else .other s!"{context}Expected sort {s.name}, got {t.name}"
  | .notBound => .other s!"{context}Expected bound variable, got expression"

namespace TypedExpr

variable {Γ : Ctx sorts b}

def bvar (x : BVar Γ s) : TypedExpr Γ :=
  ⟨s, .bvar x, x.vars, by simp [Core.Expr.free], x.vars, by simp [Core.Expr.vars]⟩

def rvar (x : RVar Γ s) : TypedExpr Γ :=
  ⟨s, .rvar x, x.vars, by simp [Core.Expr.free], x.vars, by simp [Core.Expr.vars]⟩

def app (t : TermDecl) (es : TypedArgs Γ t.type.args) : TypedExpr Γ where
  sort := t.type.ret.sort
  expr := .app (T := signature) t es.args
  free := es.free ∪ es.args.select t.type.deps
  free_eq := by simp [Core.Expr.free, es.free_eq]
  vars := es.vars
  vars_eq := by simp [Core.Expr.vars, es.vars_eq]

/-- Use an expression as the value of a bound variable. -/
def asBound (e : TypedExpr Γ) (s : BoundSort sorts) : Except ArgError (BVar Γ s.sort) := do
  let .isTrue h := decEq e.sort s.sort | throw (.sort s.sort e.sort)
  let .bvar x := e.expr | throw .notBound
  return h ▸ x

def hasSort (e : TypedExpr Γ) (s : SortDecl) : Except ArgError (PLift (e.sort = s)) :=
  if h : e.sort = s then .ok ⟨h⟩ else .error (.sort s e.sort)

theorem free_cast (e : TypedExpr Γ) (h : e.sort = s) : e.free = (h ▸ e.expr : CExpr Γ s).free := by
  subst h; exact e.free_eq

end TypedExpr

namespace TypedArgs

variable {Γ : Ctx sorts b} {Δ : Ctx sorts k}

def nil : TypedArgs Γ .nil := ⟨.nil, ∅, by simp [Core.Args.free], ∅, by simp [Core.Args.vars]⟩

def bound (es : TypedArgs Γ Δ) (x : BVar Γ s.sort) : TypedArgs Γ (.bound Δ s) :=
  ⟨.bound es.args x, es.free, by simp [Core.Args.free, es.free_eq],
    es.vars ∪ x.vars, by simp [Core.Args.vars, es.vars_eq]⟩

def reg (es : TypedArgs Γ Δ) (e : TypedExpr Γ) (h : e.sort = s) : TypedArgs Γ (.reg Δ s ds) :=
  ⟨.reg es.args (h ▸ e.expr),
    es.free ∪ (e.free \ es.args.select ⟨ds⟩), by subst h; simp [Core.Args.free, es.free_eq, e.free_eq],
    es.vars ∪ e.vars, by subst h; simp [Core.Args.vars, es.vars_eq, e.vars_eq]⟩

/-- Check a list of arguments, from the first one to the last one. The list is in reverse order, like the
types in a context. Errors have the number of the argument. -/
def build [Monad m] (child : α → m (TypedExpr Γ)) (fail : {β : Type} → Nat → Option ArgError → m β) :
    {k : Nat} → (Δ : Ctx sorts k) → List α → m (TypedArgs Γ Δ)
  | _, .nil, _ => return .nil
  | _, .bound Δ s, e :: es => do
    let as ← build child fail Δ es
    match (← child e).asBound s with
    | .ok x => return as.bound x
    | .error err => fail es.length err
  | _, .reg Δ s _, e :: es => do
    let as ← build child fail Δ es
    let e ← child e
    match e.hasSort s with
    | .ok ⟨h⟩ => return as.reg e h
    | .error err => fail es.length err
  | _, .bound .., [] | _, .reg .., [] => fail 0 none

end TypedArgs

/-- The arguments `Δ` as expressions in a larger context, given how to use their variables there. -/
def argVars {Γ : Ctx sorts b} {k : Nat} : (Δ : Ctx sorts k) →
    (∀ {s}, BVar Δ s → BVar Γ s) → (∀ {s}, RVar Δ s → RVar Γ s) → Vector (TypedExpr Γ) Δ.size
  | .nil, _, _ => #v[]
  | .bound Δ _, f, g => (argVars Δ (f ·.bound) (g ·.bound)).push (.bvar (f .last))
  | .reg Δ _ _, f, g => (argVars Δ (f ·.reg) (g ·.reg)).push (.rvar (g .last))

/-- Look up a term, and check the number of arguments. -/
def getTerm (env : Env) (t : Atom) (args : Nat) : M TermDecl := do
  let some td := env.term? t | throw (.other s!"term {t} is not in the environment")
  check (args == td.arity) badStructure
  let some t := env.core.term? t | throw .unproved
  return t.1

/-- Check an expression, given the values of the variables and shared subexpressions that it can use, and
what to do with dummy variables. -/
private def checkExpr (env : Env) {Γ : Ctx sorts b} (heap : Vector (TypedExpr Γ) n) (dummy : Atom → Atom → M (TypedExpr Γ)) :
    ExprNode n → M (TypedExpr Γ)
  | .ref i => return heap[i]
  | .dummy x s => dummy x s
  | .app t es => do
    let td ← getTerm env t es.length
    let fail {β : Type} (_ : Nat) (err : Option ArgError) : M β :=
      throw (err.elim (.other badStructure) (·.toVerifyError s!"at {t}: "))
    return .app td (← TypedArgs.build (m := M) (fun ⟨e, _⟩ => checkExpr env heap dummy e) fail _ es.attach.reverse)

/-! ### Dummy variables -/

/-- The dummy variables that are used in a list, with the last one first. The ones that are not allowed
are left out: there is an error for them when they are used. -/
def dummySorts (env : Env) (ds : List (Atom × Atom)) : List (Atom × DummySort sorts) :=
  (ds.take (2 * maxBoundVars)).reverse.filterMap fun (x, s) => (dummySort env s).toOption.map (x, ·)

/-- The dummy variables after `Γ`, by name. -/
structure Dummies (Γ : Ctx sorts b) where
  list : List (DummySort sorts)
  names : List Atom
  vars : HashMap Atom (TypedExpr (Γ.dummies list))

private def dummyVars (Γ : Ctx sorts b) : (ds : List (Atom × DummySort sorts)) →
    List (Atom × (s : SortDecl) × BVar (Γ.dummies (ds.map (·.2))) s)
  | [] => []
  | (x, s) :: ds => (x, ⟨s.sort, .last⟩) :: (dummyVars Γ ds).map fun (y, ⟨t, v⟩) => (y, ⟨t, .bound v⟩)

def Dummies.new (Γ : Ctx sorts b) (named : List (Atom × DummySort sorts)) : Dummies Γ where
  list := named.map (·.2)
  names := named.map (·.1)
  vars := .ofList ((dummyVars Γ named).map fun (x, ⟨_, v⟩) => (x, .bvar v))

/-- The arguments of a declaration, as expressions that can be used together with dummy variables. -/
def Dummies.args {Γ : Ctx sorts b} (ds : Dummies Γ) (h : Γ.size = n) : Vector (TypedExpr (Γ.dummies ds.list)) n :=
  h ▸ argVars Γ (·.dummies ds.list) (·.dummies ds.list)

/-- Declare a dummy variable, which can only be done once. -/
def Dummies.declare {Γ : Ctx sorts b} (ds : Dummies Γ) (env : Env) (x s : Atom) : M (TypedExpr (Γ.dummies ds.list)) := do
  discard <| dummySort env s
  check (!(← get).dummies.contains x) s!"Dummy {x} declared more than once"
  newBound
  modify fun st => { st with dummies := st.dummies.insert x }
  let some v := ds.vars[x]? | throw .unproved
  return v

/-! ### Declarations -/

section

variable (env : Env)

/-- The arguments of a declaration that was checked. -/
private abbrev CheckedArgs (n b : Nat) := { Γ : Ctx sorts b // Γ.size = n }

private def checkCtx : Telescope n b → M (CheckedArgs n b)
  | .nil => return ⟨.nil, rfl⟩
  | .bound ctx _ s => do
    let ⟨Γ, h⟩ ← checkCtx ctx
    let s ← boundSort env s
    newBound
    return ⟨.bound Γ s, by simp [Ctx.size, h]⟩
  | .reg ctx _ s ds => do
    let ⟨Γ, h⟩ ← checkCtx ctx
    return ⟨.reg Γ (← sort env s) ds, by simp [Ctx.size, h]⟩

/-- Check the value of a definition, given the rest of the declaration. -/
private def checkDef (args : CheckedArgs n b) (ret : TermSort sorts) (deps : VarSet args.1) (e : Expr n) :
    M (Core.Def signature { args := args.1, ret, deps }) := do
  let ds := Dummies.new args.1 (dummySorts env e.dummies)
  let heap ← e.heap.evalM (ds.args args.2) fun _ _ heap => checkExpr env heap (ds.declare env)
  let e ← checkExpr env heap (ds.declare env) e.head
  let .isTrue h := decEq e.sort ret.sort | throw ((ArgError.sort e.sort ret.sort).toVerifyError "")
  let .isTrue closed := (inferInstance : Decidable (e.free ⊆ deps.dummies ds.list)) | throw (.other "Unaccounted dependencies")
  return { dummies := ds.list, value := h ▸ e.expr, closed := by rw [← e.free_cast h]; exact closed }

/-- Check a term. It does not need a proof, since it is not a theorem. -/
def checkTerm (t : Term) : M { d : CoreDecl // ∀ E, d.Proved E } := do
  let args ← checkCtx env t.args
  let ret ← termSort env t.ret
  let decl : TermDecl := { name := t.name, type := { args := args.1, ret, deps := ⟨t.deps⟩ } }
  match t.kind with
  | .def access (some e) => return ⟨.def decl (← checkDef env args ret ⟨t.deps⟩ e) access, fun _ => trivial⟩
  | _ => return ⟨.term decl, fun _ => trivial⟩

/-- The statement of a theorem that was checked. -/
structure CheckedThm (t : Thm) where
  type : Core.ThmType signature
  size_eq : type.args.size = t.arity

/-- Check the statement of a theorem. The proof is not checked here. -/
def checkThm (t : Thm) : M (CheckedThm t) := do
  let ⟨Γ, h⟩ ← checkCtx env t.args
  let args : Vector (TypedExpr Γ) t.arity := h ▸ argVars Γ (fun x => x) (fun x => x)
  let dummy _ _ := throw (.other "Dummy variable in a theorem declaration")
  let heap ← t.heap.evalM args fun _ _ heap => checkExpr env heap dummy
  let formula (e : ExprNode t.heap.size) : M (CFormula Γ) := do
    let e ← checkExpr env heap dummy e
    if h : e.sort.info.provable = true then return ⟨⟨e.sort, h⟩, e.expr⟩
    else throw (.other "Theorem hypothesis or conclusion not in a `provable` sort")
  let hyps ← t.hyps.mapM fun (_, e) => formula e
  return { type := { args := Γ, hyps, concl := ← formula t.ret }, size_eq := h }

end

end Verify
end MM0
