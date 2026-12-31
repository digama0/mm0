import MM0.Env.Basic

/-! Writing an environment as a binary proof file. -/

namespace MM0

open Std (HashMap)

namespace ExportMMB

/-! ### Binary data -/

/-- Write a number with the given number of bytes, starting with the least significant one. -/
private def _root_.ByteArray.pushLE (out : ByteArray) : (bytes : Nat) → Nat → ByteArray
  | 0, _ => out
  | k + 1, n => (out.push n.toUInt8).pushLE k (n >>> 8)

private def u8 (n : Nat) : ByteArray := ByteArray.empty.pushLE 1 n
private def u16 (n : Nat) : ByteArray := ByteArray.empty.pushLE 2 n
private def u32 (n : Nat) : ByteArray := ByteArray.empty.pushLE 4 n
private def u64 (n : Nat) : ByteArray := ByteArray.empty.pushLE 8 n

private def concat (bs : List ByteArray) : ByteArray := bs.foldl (· ++ ·) .empty

/-- A string that ends with a zero byte. -/
private def cstring (s : String) : ByteArray := s.toUTF8.push 0

/-- The next multiple of eight. -/
private def aligned (pos : Nat) : Nat := (pos + 7) / 8 * 8

/-- The bytes to add at a position to align it. -/
private def padding (pos : Nat) : ByteArray := ByteArray.empty.pushLE (aligned pos - pos) 0

/-! ### Commands -/

/-- The commands in proofs, and the ones for matching the statement of a definition or theorem. -/
private inductive Command where
  | term | termSave | ref | dummy | thm | thmSave | hyp | conv | refl | symm | cong | unfold
  | convCut | convSave | save | «sorry»
  | uTerm | uTermSave | uRef | uDummy | uHyp

private def Command.code : Command → UInt8
  | term => 0x10 | termSave => 0x11 | ref => 0x12 | dummy => 0x13 | thm => 0x14 | thmSave => 0x15
  | hyp => 0x16 | conv => 0x17 | refl => 0x18 | symm => 0x19 | cong => 0x1A | unfold => 0x1B
  | convCut => 0x1C | convSave => 0x1E | save => 0x1F | «sorry» => 0x20
  | uTerm => 0x30 | uTermSave => 0x31 | uRef => 0x32 | uDummy => 0x33 | uHyp => 0x36

/-- Write a command with an argument, which uses as few bytes as possible. -/
private def pushCommand (out : ByteArray) (code : UInt8) (n : Nat) : ByteArray :=
  if n == 0 then out.push code
  else if n < 0x100 then (out.push (code ||| 0x40)).pushLE 1 n
  else if n < 0x10000 then (out.push (code ||| 0x80)).pushLE 2 n
  else (out.push (code ||| 0xC0)).pushLE 4 n

/-- A statement, where the argument of the command is the length of the whole statement. -/
private def statement (code : UInt8) (body : ByteArray := .empty) : ByteArray :=
  let head := ByteArray.empty
  let n := body.size
  (if n + 2 < 0x100 then (head.push (code ||| 0x40)).pushLE 1 (n + 2)
    else if n + 3 < 0x10000 then (head.push (code ||| 0x80)).pushLE 2 (n + 3)
    else (head.push (code ||| 0xC0)).pushLE 4 (n + 5)) ++ body

/-! ### Writing expressions and proofs -/

/-- The numbers of the sorts, terms and theorems, in the order that they are declared. -/
private structure Numbers where
  sorts : HashMap Atom Nat := ∅
  terms : HashMap Atom Nat := ∅
  /-- The number of each theorem, and how many arguments it has. -/
  thms : HashMap Atom (Nat × Nat) := ∅

private def Numbers.sort (ns : Numbers) (s : Atom) : Nat := ns.sorts.getD s 0
private def Numbers.term (ns : Numbers) (t : Atom) : Nat := ns.terms.getD t 0

/-- The state while writing something that has a heap with `size` elements. -/
private structure State (size : Nat) where
  /-- The positions of the elements in the heap of the verifier, if they are already there. -/
  positions : Vector (Option Nat) size
  /-- The size of the heap of the verifier. -/
  next : Nat
  out : ByteArray := .empty
  /-- The dummy variables that were created. -/
  dummies : Array Atom := #[]

private abbrev Write (size : Nat) := StateT (State size) (Except String)

private instance : Inhabited (Write size α) := ⟨throw ""⟩

/-- Get what was written, and the names of the dummy variables. -/
private def runWrite (h : Heap α args) (m : Write h.size Unit) : Except String (ByteArray × List Atom) := do
  let ((), st) ← m.run {
    positions := .ofFn fun i => if i < args then some i else none
    next := args }
  return (st.out.push 0, st.dummies.toList)

namespace Write

private def cmd (c : Command) (n : Nat := 0) : Write size Unit :=
  modify fun st => { st with out := pushCommand st.out c.code n }

/-- The verifier adds an element to its heap. -/
private def push : Write size Nat := modifyGet fun st => (st.next, { st with next := st.next + 1 })

private def getPos (i : Fin size) : Write size (Option Nat) := return (← get).positions[i]

private def setPos (i : Fin size) (n : Nat) : Write size Unit :=
  modify fun st => { st with positions := st.positions.set i n }

private def dummy (ns : Numbers) (x s : Atom) : Write size Nat := do
  cmd .dummy (ns.sort s)
  modify fun st => { st with dummies := st.dummies.push x }
  push

/-- Apply a command to elements of the stack, and save the result if it is a heap element. -/
private def apply (c cSave : Command) (n : Nat) (save : Bool) : Write size Nat := do
  if save then cmd cSave n; push else cmd c n; return 0

/-- Construct a heap element the first time that it is used, and refer to it after that. -/
@[specialize] private def heapRef (h : Heap α args) (i : Fin h.size) (construct : α i → Write h.size Nat) :
    Write h.size Nat := do
  if let some n ← getPos i then
    cmd .ref n
    return n
  match h.get i i.isLt with
  | .inl i => return i  -- the arguments always have positions
  | .inr a =>
    let n ← construct a
    setPos i n
    return n

end Write

open Write

variable (ns : Numbers)

private partial def writeExpr (h : Heap ExprNode args) (e : ExprNode h.size) : Write h.size Unit := do
  discard <| go (Nat.le_refl _) false e
where
  go {k} (hk : k ≤ h.size) (save : Bool) : ExprNode k → Write h.size Nat
    | .ref i => heapRef h (i.castLE hk) (go (Nat.le_of_lt (i.castLE hk).isLt) true)
    | .dummy x s => dummy ns x s
    | .app t es => do
      for e in es do discard <| go hk false e
      apply .term .termSave (ns.term t) save

/-- Write a proof, given the positions of the hypotheses. -/
private partial def writeProof (h : Heap (ProofNode hyps) args) (hypPos : Array Nat) (p : ProofNode hyps h.size) :
    Write h.size Unit := do
  discard <| go (Nat.le_refl _) false p
where
  go {k} (hk : k ≤ h.size) (save : Bool) (p : ProofNode hyps k) : Write h.size Nat := do
    let all (ps : List (ProofNode hyps k)) := ps.forM fun p => discard (go hk false p)
    match p with
    | .ref i => heapRef h (i.castLE hk) (go (Nat.le_of_lt (i.castLE hk).isLt) true)
    | .dummy x s => dummy ns x s
    | .term t es => all es; apply .term .termSave (ns.term t) save
    | .hyp i _ =>
      let some n := hypPos[i.val]? | throw "a hypothesis is used before it is defined"
      cmd .ref n
      return n
    | .thm t ret es =>
      let some (n, arity) := ns.thms[t]? | throw s!"theorem {t} is not in the environment"
      let (es, ps) := es.splitAt arity
      all (ps ++ es ++ [ret])
      apply .thm .thmSave n save
    | .conv target c p =>
      all [target, p]
      cmd .conv
      conv hk c
      if save then cmd .save; push else return 0
    | .refl _ | .symm _ | .cong .. | .unfold .. => throw "unexpected conversion"
  conv {k} (hk : k ≤ h.size) : ProofNode hyps k → Write h.size Unit
    | .ref i => do
      let i := i.castLE hk
      if let some n ← getPos i then return ← cmd .ref n
      let .inr c := h.get i i.isLt | throw "expected a conversion"
      let hi := Nat.le_of_lt i.isLt
      if c matches .refl _ | .ref _ then return ← conv hi c
      cmd .convCut
      conv hi c
      cmd .convSave
      setPos i (← push)
    | .refl _ => cmd .refl
    | .symm c => do cmd .symm; conv hk c
    | .cong _ cs => do cmd .cong; cs.forM (conv hk)
    | .unfold _ _ e c => do
      discard <| go hk false e
      cmd .unfold
      conv hk c
    | _ => throw "expected a conversion"

/-- Write the commands that match an expression. -/
private partial def writeUnify (h : Heap ExprNode args) (e : ExprNode h.size) : Write h.size Unit :=
  go (Nat.le_refl _) [] e
where
  /-- The first argument has the heap elements that are equal to the expression. -/
  go {k} (hk : k ≤ h.size) (saves : List (Fin h.size)) : ExprNode k → Write h.size Unit
    | .ref i => do
      let i := i.castLE hk
      if let some n ← getPos i then
        cmd .uRef n
        saves.forM (setPos · n)
      else if let .inr e := h.get i i.isLt then go (Nat.le_of_lt i.isLt) (i :: saves) e
    | .dummy _ s => do
      let n ← push
      saves.forM (setPos · n)
      cmd .uDummy (ns.sort s)
    | .app t es => do
      if saves.isEmpty then cmd .uTerm (ns.term t) else
        let n ← push
        saves.forM (setPos · n)
        cmd .uTermSave (ns.term t)
      es.forM (go hk [])

/-! ### Tables -/

/-- A table with fixed size headers, which have the positions of the bodies that follow it. The table
starts at an aligned position. -/
private def table (start : Nat) (entries : List ((Nat → ByteArray) × ByteArray)) : ByteArray :=
  let bodies := start + 8 * entries.length
  let (headers, out) := entries.foldl (init := (ByteArray.empty, ByteArray.empty)) fun (headers, out) (header, body) =>
    let out := out ++ padding (bodies + out.size)
    (headers ++ header (bodies + out.size), out ++ body)
  headers ++ out

private def varType (isBound : Bool) (s : Atom) (ds : Deps) : ByteArray :=
  u64 ((if isBound then 1 <<< 63 else 0) ||| ns.sort s <<< 56 ||| ds)

private def binders : Telescope n b → ByteArray
  | .nil => .empty
  | .bound (b := b) ctx _ s => binders ctx ++ varType ns true s (1 <<< b)
  | .reg ctx _ s ds => binders ctx ++ varType ns false s ds.toNat

/-- The value of a definition. -/
private def definition (t : Term) : Option (Expr t.arity) → Except String (Expr t.arity)
  | some e => return e
  | none => throw s!"def {t.name} missing value"

private def termEntry (t : Term) : Except String ((Nat → ByteArray) × ByteArray) := do
  let header (pos : Nat) := concat
    [u16 t.arity, u8 (ns.sort t.ret ||| if t.isDef then 0x80 else 0), u8 0, u32 pos]
  let value ← match t.kind with
    | .term => pure .empty
    | .def _ v =>
      let v ← definition t v
      (·.1) <$> runWrite v.heap (writeUnify ns v.heap v.head)
  return (header, binders ns t.args ++ varType ns false t.ret t.deps.toNat ++ value)

private def thmEntry (t : Thm) : Except String ((Nat → ByteArray) × ByteArray) := do
  let header (pos : Nat) := concat [u16 t.arity, u16 0, u32 pos]
  let (statement, _) ← runWrite t.heap do
    writeUnify ns t.heap t.ret
    for (_, h) in t.hyps.reverse do
      cmd .uHyp
      writeUnify ns t.heap h
  return (header, binders ns t.args ++ statement)

/-! ### Statements -/

private inductive NameKind where
  | sort | term | thm
  deriving BEq

/-- The names in a statement, which are only used for debugging. -/
private structure Names where
  kind : NameKind
  name : Atom
  /-- The position of the statement. -/
  pos : Nat := 0
  vars : List Atom := []
  hyps : List Atom := []

private def varNames (args : Telescope n b) : List Atom := args.toList.map (·.name.getD "_")

private def sortStatement (s : Sort') : ByteArray × Names := (statement 0x04, { kind := .sort, name := s.name })

private def termStatement (t : Term) : Except String (ByteArray × Names) := do
  let names := { kind := .term, name := t.name, vars := varNames t.args }
  let .def _ v := t.kind | return (statement 0x05, names)
  let v ← definition t v
  let (body, ds) ← runWrite v.heap (writeExpr ns v.heap v.head)
  return (statement (if t.isLocal then 0x0D else 0x05) body, { names with vars := names.vars ++ ds })

private def thmStatement (t : Thm) : Except String (ByteArray × Names) := do
  let (body, ds) ← match t.kind with
    | .theorem _ (some p) => runWrite p.heap do
      let hyps ← p.hypNodes.foldlM (init := #[]) fun hyps h => do
        let .hyp _ e := h.deref p.heap | throw "expected a hypothesis"
        writeProof ns p.heap hyps e
        cmd .hyp
        return hyps.push (← push)
      writeProof ns p.heap hyps p.head
    | _ => runWrite t.heap do
      for (_, h) in t.hyps do
        writeExpr ns t.heap h
        cmd .hyp
        discard push
      writeExpr ns t.heap t.ret
      unless t.isAxiom do cmd .sorry
  let code := match t.kind with
    | .axiom => 0x02
    | .theorem true _ => 0x06
    | .theorem false _ => 0x0E
  return (statement code body, {
    kind := .thm, name := t.name, vars := varNames t.args ++ ds, hyps := t.hypNames.map (·.getD "_") })

/-! ### Debugging tables -/

private def precedence? : Prec → Option Nat
  | .max => some 0xFFFF
  | .num n => if n < 0xFFFF then some n.toNat else none

/-- A literal, and the token if it is too long to be stored in place. -/
private def literal? : Literal → Option (ByteArray × Option String)
  | .var i p => do
    guard (i < 0x100)
    return (concat [u8 0, u8 i, u16 (← precedence? p)], none)
  | .const tk =>
    let bytes := tk.toUTF8
    if bytes.size ≤ 4 then some (bytes.pushLE (4 - bytes.size) 0, none) else some (u32 0xFF, some tk)

/-- The notations of each term, with the long tokens at the end, and warnings. -/
private def notationTable (pe : ParserEnv) (pos : Nat) (terms : List Atom) : ByteArray × List String := Id.run do
  let mut out := ByteArray.empty
  let mut long := ByteArray.empty
  let mut warnings := #[]
  for (t, n) in terms.iter.zip (0...*).iter do
    let some nota := pe.declNota[t]? | continue
    if nota.coe then out := out ++ concat [u32 n, u16 0xFFFF, u16 0]
    for (tk, isInfix) in nota.tokens do
      let entry : Option _ := do
        let p ← precedence? (← pe.consts[tk]?).2
        let info ← (if isInfix then pe.infixes else pe.prefixes)[tk]?
        let lits ← ((if isInfix then [] else [Literal.const tk]) ++ info.lits).mapM literal?
        guard (lits.length < 0x100)
        return (concat [u32 n, u16 p, u8 lits.length, u8 0], lits)
      match entry with
      | none => warnings := warnings.push s!"notation for '{tk}' does not fit the mmb index and was omitted"
      | some (header, lits) =>
        out := out ++ header ++ concat (lits.map (·.1))
        long := long ++ concat (lits.filterMap fun (_, tk) => tk.map cstring)
  return (u64 (pos + 8 + out.size) ++ out ++ long ++ u8 0, warnings.toList)

/-- Write the names, notations and other information that is not needed to verify the file. The result
also has the position of the index, and warnings. -/
private def debugTables (pe : ParserEnv) (start : Nat) (names : List Names) : Nat × ByteArray × List String := Id.run do
  let ofKind (k : NameKind) := names.filter (·.kind == k)
  let thms := ofKind .thm
  let decls := ofKind .term ++ thms
  let mut out := ByteArray.empty
  -- Every name is stored once
  let mut strings : HashMap Atom Nat := ∅
  for x in names.map (·.name) ++ decls.flatMap (·.vars) ++ thms.flatMap (·.hyps) do
    unless strings.contains x do
      strings := strings.insert x (start + out.size)
      out := out ++ cstring x
  out := out ++ padding (start + out.size)
  let string (x : Atom) := u64 (strings.getD x 0)
  -- The variables and hypotheses of each declaration, and the tables with their positions
  let mut varTable := ByteArray.empty
  let mut hypTable := ByteArray.empty
  for d in decls do
    varTable := varTable ++ u64 (start + out.size)
    out := out ++ u64 d.vars.length ++ concat (d.vars.map string)
    if d.kind == .thm then
      hypTable := hypTable ++ u64 (start + out.size)
      out := out ++ u64 d.hyps.length ++ concat (d.hyps.map string)
  let namePos := start + out.size
  out := out ++ concat ((ofKind .sort ++ decls).map fun d => u64 d.pos ++ string d.name)
  let varPos := start + out.size
  out := out ++ varTable
  let hypPos := start + out.size
  out := out ++ hypTable
  let delimPos := start + out.size
  let delimiters (cs : Std.HashSet Char) := ⟨((cs.toList.map Char.toUInt8).mergeSort).toArray⟩
  out := out ++ delimiters pe.left ++ u8 0 ++ delimiters pe.right ++ u8 0
  out := out ++ padding (start + out.size)
  let notaPos := start + out.size
  let (notations, warnings) := notationTable pe notaPos ((ofKind .term).map (·.name))
  out := out ++ notations
  out := out ++ padding (start + out.size)
  let entry (name : String) (pos : Nat) := name.toUTF8 ++ u32 0 ++ u64 pos
  let index := concat [u64 5, entry "Name" namePos, entry "VarN" varPos, entry "HypN" hypPos,
    entry "Delm" delimPos, entry "Nota" notaPos]
  return (start + out.size, out ++ index, warnings)

end ExportMMB

open ExportMMB

/-- Encode an environment, unless a definition is missing. The debugging tables are left out if `strip`
is set. The result includes some warnings. -/
def exportMMB (env : Env) (strip : Bool) : Except String (ByteArray × List String) := do
  let sorts := (env.stmts.iter.filterMap fun | .sort x => env.sorts[x]? | _ => none).toList
  let decls := (env.stmts.iter.filterMap fun | .decl x => env.decls[x]? | _ => none).toList
  let terms := decls.filterMap fun | .term t => some t | _ => none
  let thms := decls.filterMap fun | .thm t => some t | _ => none
  let ns : Numbers := {
    sorts := .ofList (sorts.zipIdx.map fun (s, i) => (s.name, i))
    terms := .ofList (terms.zipIdx.map fun (t, i) => (t.name, i))
    thms := .ofList (thms.zipIdx.map fun (t, i) => (t.name, i, t.arity)) }
  let headerSize := 40
  let sortTable := concat <| sorts.map fun s =>
    u8 (Modifier.ofSort.zipIdx.foldl (fun n (m, i) => if s.mods.has m then n ||| 1 <<< i else n) 0)
  let mut body := sortTable ++ padding (headerSize + sortTable.size)
  let termPos := headerSize + body.size
  body := body ++ table termPos (← terms.mapM (termEntry ns))
  body := body ++ padding (headerSize + body.size)
  let thmPos := headerSize + body.size
  body := body ++ table thmPos (← thms.mapM (thmEntry ns))
  let proofPos := headerSize + body.size
  let mut names := #[]
  for s in env.stmts do
    let (statement, name) ← match s with
      | .sort x => match env.sorts[x]? with
        | some s => pure (sortStatement s)
        | none => continue
      | .decl x => match env.decls[x]? with
        | some (.term t) => termStatement ns t
        | some (.thm t) => thmStatement ns t
        | none => continue
      | _ => continue
    names := names.push { name with pos := headerSize + body.size }
    body := body ++ statement
  body := body.push 0
  let sorries := thms.filterMap fun t =>
    if t.kind matches .theorem _ none then some s!"theorem {t.name} contains sorry" else none
  let (indexPos, debug, warnings) :=
    if strip then (0, u32 0, []) else debugTables env.parser (headerSize + body.size) names.toList
  let header := concat ["MM0B".toUTF8, u8 1, u8 sorts.length, u16 0, u32 terms.length, u32 thms.length,
    u32 termPos, u32 thmPos, u32 proofPos, u32 0, u64 indexPos]
  return (header ++ body ++ debug, sorries ++ warnings)

end MM0
