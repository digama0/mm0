import MM0.Mmc.X86

/-! Declaring an executable, and the theorems that say that it is correct. -/

namespace MM0.Mmc

/-- The terms and theorems that are declared for a program. -/
inductive Part where
  | procContent (proc : Option Atom)
  | procAsm (proc : Option Atom)
  | procAsmThm (proc : Option Atom)
  | content
  | gctx
  | asmdThm
  | asmdLemma (i : Nat)
  | procAsmdThm (proc : Option Atom)
  | procOkThm (proc : Atom)
  | startOkThm
  | elf
  | okThm

namespace Part

private def suffix : Part → String
  | procContent p => s!"{proc p}_content"
  | procAsm p => s!"{proc p}_asm"
  | procAsmThm p => s!"{proc p}_asms"
  | content => "content"
  | gctx => "gctx"
  | asmdThm => "asmd"
  | asmdLemma i => s!"asmd_lem{i}"
  | procAsmdThm p => s!"{proc p}_asmd"
  | procOkThm p => s!"{p}_ok"
  | startOkThm => "_start_ok"
  | elf | okThm => ""
where
  proc (p : Option Atom) := p.getD "_start"

/-- The name of the declaration in the program with the given name. -/
def name (program : Atom) : Part → Atom
  | elf => program
  | okThm => s!"{program}_ok"
  | part => s!"_mmc_{program}_{part.suffix}"

/-- The documentation of the declaration. -/
def doc (program : Atom) (part : Part) : String :=
  let gctxDoc := s!"`gctx` is the global context (`{gctx.name program}` in this case)"
  match part with
  | procContent p => s!"The machine code for {proc p}."
  | procAsm p => s!"The assembly listing for {proc p}."
  | procAsmThm p => s!"The incomplete assembly proof for {proc p}. \
      This theorem has the form `assemble content start end (asmProc start asm)`, \
      and it asserts that `content` is a string of length exactly `end - start`, \
      and (assuming `end e. u64`) the string is the result of assembling `asm` at `start..end`. \
      The assumption `end e. u64` will later be discharged in `{(procAsmdThm p).name program}`."
  | content => "The full machine code string for the executable."
  | gctx => "The global context, which contains data used by every procedure. \
      It has the form `mkGCtx content filesz memsz result`, where:\n\n\
      * `content` is the assembled binary\n\
      * `filesz` is the size of `content` on disk\n\
      * `memsz` is the size of `content` in memory (including the zero section)\n\
      * `result` is the exit proposition, \
      i.e. the property that must be true on any successful run."
  | asmdThm => s!"This theorem has the form `assembled gctx asm`, where:\n\n\
      * {gctxDoc}\n\
      * `asm` is the collection of all assembled procedures, connected by `++asm`.\n\n\
      It asserts that all procedures assemble to their final location."
  | asmdLemma _ => "A lemma in the derivation of the assembly theorems for the procedures. \
      It has the same form as asmd but for a subset of the procedures."
  | procAsmdThm p => s!"The completed assembly proof for {proc p}. \
      This theorem has the form `assembled gctx (asmProc start asm)`, where:\n\n\
      * {gctxDoc}\n\
      * `start` is the entry point of the function\n\
      * `asm` is the assembly for this procedure."
  | procOkThm p => s!"The correctness theorem for {proc (some p)}. \
      This theorem has the form `okProc gctx start args ret clob se`, where:\n\n\
      * {gctxDoc}\n\
      * `start` is the entry point of the function\n\
      * `args` is the specification of the function arguments\n\
      * `ret` is the specification of the function returns\n\
      * `clob` is the specification of the function clobbers\n\
      * `se` is `T.` if the function has side effects, else `F.`\n\n\
      It asserts that (in the context of executing the binary specified by `gctx`), \
      if the program jumps to location `start`, and the arguments `args` are loaded \
      according to the specification, then the program will safely execute and return \
      output according to the specification `ret`, \
      possibly also clobbering registers in `clob`. \
      If `se` is false then the function does not perform any side-effects, which means \
      that it can even be executed in a 'ghost' context to derive logical propositions."
  | startOkThm => s!"The correctness theorem for {proc none}. \
      This theorem has the form `okStart gctx start`, where:\n\n\
      * {gctxDoc}\n\
      * `start` is the entry point of the function\n\n\
      It asserts that (in the context of executing the binary specified by `gctx`), \
      if the program jumps to location `start`, then the program will safely execute \
      and satisfy the global exit proposition (or fail)."
  | elf => "The completed ELF binary byte string, ready for output."
  | okThm => s!"The main correctness theorem for `{program}`. \
      This theorem has the form `okProg elf prop`, where:\n\n\
      * `elf` is the program binary\n\
      * `prop` is the type of the `main` function, \
      giving the correctness property deduced from completion.\n\n\
      It asserts the program will safely execute \
      and satisfy the global exit proposition (or fail)."
where
  proc : Option Atom → String
    | none => "the start procedure"
    | some p => s!"the procedure `{p}`"

end Part

/-! ### Adding declarations -/

section

variable (sp : Span) (program : Atom)

/-- Add a definition. The result is the constant. -/
private def addDef (part : Part) (sort : Atom) (value : Tm) : Elab Tm := do
  let b ← Builder.new (← fileSpan sp) {} .nil
  let value ← b.expr (← Emit.expr b value)
  let name := part.name program
  addDecl sp <| .term {
    name, span := ← fileSpan sp, full := sp, vis := {.local}, doc := part.doc program
    args := .nil, ret := sort, deps := 0, kind := .def (some value) }
  return name

/-- Add a theorem. The result is a proof that uses it. -/
private def addTheorem (part : Part) (proof : Search Pf) : Elab Pf := do
  let p ← proof.run rules
  let span ← fileSpan sp
  let ret ← do
    let b ← Builder.new span {} .nil
    b.expr (← Emit.expr b p.concl)
  let b ← Builder.new span {} .nil
  let proof ← b.proof 0 [] (← Emit.proof b p)
  let thm : Thm := {
    name := part.name program, span, full := sp, doc := part.doc program
    args := .nil, heap := ret.heap, hyps := [], ret := ret.head, kind := .theorem (some proof) }
  addDecl sp (.thm thm)
  return .thm thm [] p.concl []

end

/-! ### The proof -/

private def asmProc (start : Nat) (asm : Tm) : Tm := .app "asmProc" [.num start, asm]

/-- The context that is used by the proof about a procedure with a stack frame of the given size. -/
private def procContext (gctx : Tm) (frame : Nat) : Tm :=
  let epilogue : Tm := if frame == 0 then "epiRet" else .app "epiFree" [.num frame, "epiRet"]
  .app "mkPCtx" [gctx, .app "mkPCtx1" ["noRet", epilogue, "tru"]]

/-- A procedure whose declarations have been added. -/
private structure Assembled where
  routine : Routine
  /-- The name of the assembly listing. -/
  asm : Tm
  /-- The proof that this is the listing of the machine code. -/
  proof : Pf

/-- Declare the machine code of a procedure. The result contains the name of the machine code. -/
private def assemble (sp : Span) (program : Atom) (r : Routine) : Elab (Assembled × Tm) := do
  let content ← addDef sp program (.procContent r.name) "string" r.content
  let asm ← addDef sp program (.procAsm r.name) "set" r.asm
  let goal (content asm : Tm) : Tm := .app "assemble" [content, .num r.start, .num r.stop, asmProc r.start asm]
  let proof ← addTheorem sp program (.procAsmThm r.name) do
    return .unfold (goal content asm) (← Search.prove (goal r.content r.asm))
  return ({ routine := r, asm, proof }, content)

/-- Split a proof that everything is assembled to a proof for each procedure. -/
private partial def conjuncts (sp : Span) (program : Atom) (gctx : Tm) (lemmas : Nat) (p : Search Pf) :
    List Assembled → Elab (Nat × List (Assembled))
  | [] => return (lemmas, [])
  | [a] => return (lemmas, [{ a with proof := ← addTheorem sp program (.procAsmdThm a.routine.name) p }])
  | as => do
    let (l, r) := as.splitAt (as.length / 2)
    let half (lemmas : Nat) (thm : Atom) (part : List Assembled) : Elab (Nat × List Assembled) := do
      let goal := .app "assembled" [gctx, balanced ("ASM0" : Tm) (.app "assembleA" [·, ·]) (part.map listing)]
      let p : Search Pf := do Search.apply goal thm [← p]
      if as.length > 16 then
        let p ← addTheorem sp program (.asmdLemma lemmas) p
        conjuncts sp program gctx (lemmas + 1) (pure p) part
      else conjuncts sp program gctx lemmas p part
    let (lemmas, l) ← half lemmas "assembled_l" l
    let (lemmas, r) ← half lemmas "assembled_r" r
    return (lemmas, l ++ r)
where
  listing (a : Assembled) : Tm := asmProc a.routine.start a.asm

/-- A proof that the first block of a procedure is in the program. -/
private def firstBlock (pctx : Tm) (a : Assembled) : Search Pf := do
  let ok (asm : Tm) : Tm := .app "okAssembled" [pctx, asm]
  go ok (.fold (ok a.routine.asm) (← Search.apply (ok a.asm) "okAssembledI" [a.proof])) a.routine.asm
where
  go (ok : Tm → Tm) (p : Pf) : Tm → Search Pf
    | .app "ASM_A" [l, _] => do go ok (← Search.apply (ok l) "okAssembled_l" [p]) l
    | _ => return p

/-- Eight bytes in a file header, where the zeros at the end are one constant. -/
private def headerNumber (n : Nat) : Tm :=
  let bytes := (littleEndian 8 n).reverse.dropWhile (· == 0) |>.reverse
  bytes.foldr (fun b s => .app "scons" [.byte b, s]) (.zeros (8 - bytes.length))

/-- Add the declarations for a linked program. -/
def declare (sp : Span) (program : Atom) (routines : Array Routine) (verified : List Routine) : Elab Unit := do
  let addDef := addDef sp program
  let addTheorem := addTheorem sp program
  let parts ← routines.toList.mapM (assemble sp program)
  let as := parts.map (·.1)
  -- The whole program
  let size := .num (routines.back?.elim 0 (·.stop))
  let contents := balanced ("s0" : Tm) (.app "sadd" [·, ·]) (parts.map (·.2))
  let content ← addDef .content "string" contents
  let context (content : Tm) : Tm := .app "mkGCtx" [content, size, size, "resultUnit"]
  let gctx ← addDef .gctx "set" (context content)
  let assembled (gctx : Tm) : Tm := .app "assembled" [gctx, balanced ("ASM0" : Tm) (.app "assembleA" [·, ·])
    (as.map fun a => asmProc a.routine.start a.asm)]
  let asmd ← addTheorem .asmdThm do
    let assembly ← joinProofs as
    return .unfold (assembled gctx) (← Search.apply (assembled (context contents)) "assembledI" [assembly])
  let (_, as) ← conjuncts sp program gctx 0 (pure asmd) as
  -- The procedures
  for r in verified do
    let some name := r.name | continue
    let some a := as.find? (·.routine.name == r.name) | continue
    let clobbers : Tm := r.clobbers.foldr (fun (r : Reg) s => .app "clobS" [.digit r, s]) "clob0"
    let goal : Tm := .app "okProc"
      [gctx, .num r.start, .app "mkArgs" ["arg0", "mctx0"], "noRet", clobbers, "tru"]
    discard <| addTheorem (.procOkThm name) do
      Search.apply goal "okProcI" [← firstBlock (procContext gctx r.frame) a]
  let some start := as.head? | return
  let startOk ← addTheorem .startOkThm do
    Search.apply (.app "okStart" [gctx]) "okStartI" [← firstBlock (procContext gctx 0) start]
  -- The executable
  let header := headerNumber (routines.back?.elim 0 (·.stop))
  let file : Tm := .app "ELF_lit" [header, header, content]
  let elf ← addDef .elf "string" file
  let goal (file : Tm) : Tm := .app "okProg" [file, "resultUnit"]
  discard <| addTheorem .okThm do
    let startOk := .fold (.app "okStart" [context content]) startOk
    return .unfold (goal elf) (← Search.apply (goal file) "okProgI" [startOk])
where
  /-- A proof that the concatenation of all procedures is assembled. -/
  joinProofs (as : List Assembled) : Search Pf := do
    let leaf (a : Assembled) : Search Pf := return a.proof
    let node (p q : Search Pf) : Search Pf := do
      let (p, q) := (← p, ← q)
      let (.app _ [s, x, _, a], .app _ [t, _, z, b]) := (p.concl, q.concl) | throw p.concl
      Search.apply (.app "assemble" [.app "sadd" [s, t], x, z, .app "assembleA" [a, b]]) "assembleA_I" [p, q]
    balanced (throw (.app "ASM0" [])) node (as.map leaf)

end MM0.Mmc
