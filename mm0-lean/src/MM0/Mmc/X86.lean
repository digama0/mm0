import MM0.Mmc.Program
import MM0.Mmc.Rules

/-! Generating x86-64 machine code, and the assembly listing that describes it. -/

namespace MM0.Mmc

/-! ### Instructions -/

/-- A register, where the numbers are the ones that are used by the instruction encoding. -/
abbrev Reg := Fin 16

namespace Reg

def rax : Reg := 0
def rcx : Reg := 1
def rdx : Reg := 2
def rsp : Reg := 4
def rsi : Reg := 6
def rdi : Reg := 7
def r9 : Reg := 9
def r11 : Reg := 11

/-- The part of the number that is not in the REX prefix. -/
def low (r : Reg) : Nat := r % 8

end Reg

/-- The instructions that are generated, in a program with `procs` procedures. All memory operands are
at some offset from the stack pointer. -/
inductive Inst (procs : Nat) where
  | imm32 (dst : Reg) (n : UInt32)
  /-- Set a 64 bit register to a number with 32 bits. -/
  | imm64 (dst : Reg) (n : UInt32)
  | storeByte (offset : Nat) (src : Reg)
  | lea (dst : Reg) (offset : Nat)
  /-- Allocate memory on the stack. -/
  | alloc (size : Nat)
  | free (size : Nat)
  | call (f : Fin procs)
  /-- Continue with the next block, which does not need any machine code. -/
  | next
  | ret
  | syscall

/-- The lowest bytes of a number, starting with the least significant one. -/
def littleEndian (size n : Nat) : List UInt8 :=
  ((0...size).iter.map fun i => (n >>> (8 * i)).toUInt8).toList

namespace Inst

/-- The prefix that contains the highest bit of the register numbers. -/
private def rex (wide : Bool) (reg rm : Reg) : UInt8 :=
  (0x40 + 8 * wide.toNat + 4 * (reg.val / 8) + rm.val / 8).toUInt8

private def modRM (mod reg rm : Nat) : UInt8 := (64 * mod + 8 * reg + rm).toUInt8

/-- The operands of an instruction with a register and a memory location on the stack. -/
private def stackOperand (reg : Reg) (offset : Nat) : List UInt8 :=
  let sib := modRM 0 4 Reg.rsp.low
  if offset == 0 then [modRM 0 reg.low 4, sib]
  else if offset < 0x80 then [modRM 1 reg.low 4, sib, offset.toUInt8]
  else [modRM 2 reg.low 4, sib] ++ littleEndian 4 offset

/-- Add to or subtract from the stack pointer, where `op` selects the operation. -/
private def adjustStack (op size : Nat) : List UInt8 :=
  let (opcode, arg) := if size < 0x80 then (0x83, [size.toUInt8]) else (0x81, littleEndian 4 size)
  [rex true 0 .rsp, opcode, modRM 3 op Reg.rsp.low] ++ arg

/-- Set a register to 0, by using `xor` with itself. -/
private def clear (r : Reg) : List UInt8 :=
  (if r < 8 then [] else [rex false r r]) ++ [0x33, modRM 3 r.low r.low]

/-- The machine code, given the distance from the end of the instruction to a procedure. -/
def encode (distance : Fin procs → Int) : Inst procs → List UInt8
  | imm32 r 0 => clear r
  | imm32 r n => (if r < 8 then [] else [rex false 0 r]) ++ (0xb8 + r.low.toUInt8) :: littleEndian 4 n.toNat
  | imm64 r 0 => clear r
  | imm64 r n =>
    if n < 0x80000000 then [rex true 0 r, 0xc7, modRM 3 0 r.low] ++ littleEndian 4 n.toNat
    else [rex true 0 r, 0xb8 + r.low.toUInt8] ++ littleEndian 8 n.toNat
  | storeByte offset r => [rex false r .rsp, 0x88] ++ stackOperand r offset
  | lea r offset => [rex true r .rsp, 0x8d] ++ stackOperand r offset
  | alloc n => adjustStack 5 n
  | free n => adjustStack 0 n
  | call f => 0xe8 :: littleEndian 4 (distance f % 2 ^ 32).toNat
  | next => []
  | ret => [0xc3]
  | syscall => [0x0f, 0x05]

/-- The number of bytes, which does not depend on the location of the procedures. -/
def size (i : Inst procs) : Nat := (i.encode fun _ => 0).length

def lift (h : m ≤ n) : Inst m → Inst n
  | imm32 r k => .imm32 r k
  | imm64 r k => .imm64 r k
  | storeByte o r => .storeByte o r
  | lea r o => .lea r o
  | alloc k => .alloc k
  | free k => .free k
  | call f => .call (f.castLE h)
  | next => .next
  | ret => .ret
  | syscall => .syscall

/-- The registers that are changed, apart from the stack pointer. -/
def clobbers (callee : Fin procs → List Reg) : Inst procs → List Reg
  | imm32 r _ | imm64 r _ | lea r _ => [r]
  | syscall => [.rax, .rcx, .r11]
  | call f => callee f
  | storeByte .. | alloc _ | free _ | next | ret => []

private def reg (r : Reg) : Tm := .digit r
private def stackTm (offset : Nat) : List Tm := ["d0", .app "base_reg" [.app "h2n" [reg .rsp]], .nonneg offset]

/-- The representation in `compiler.mm1`, given the position of the next instruction in the procedure
and the addresses of the procedures. -/
def toTm (next : Nat) (address : Fin procs → Nat) : Inst procs → Tm
  | imm32 r n => .app "instImm" ["wSz32", reg r, .nonneg n.toNat]
  | imm64 r n => .app "instImm" ["wSz64", reg r, .nonneg n.toNat]
  | storeByte offset r =>
    .app "instMov" [.app "wSz8" ["tru"], .app "IRM_mem" (stackTm offset), .app "IRM_reg" [reg r]]
  | lea r offset => .app "instLea" ("wSz64" :: reg r :: stackTm offset)
  | alloc n => adjust 5 n
  | free n => adjust 0 n
  | call f => .app "instCall" [.num (address f)]
  | .next => .app "instJump" [.num next]
  | ret => "instRet"
  | syscall => "instSysCall"
where
  adjust (op n : Nat) : Tm := .app "instBinop" [.digit op, "wSz64", reg .rsp, .app "IRM_imm32" [.nonneg n]]

end Inst

/-! ### Assembly listings -/

/-- Combine a list to a balanced tree. -/
partial def balanced (empty : α) (node : α → α → α) : List α → α
  | [] => empty
  | [a] => a
  | as =>
    let (l, r) := as.splitAt (as.length / 2)
    node (balanced empty node l) (balanced empty node r)

/-- A tree of instructions. -/
inductive Asm (procs : Nat) where
  | empty
  | inst (i : Inst procs)
  | seq (a b : Asm procs)
  /-- The start of a procedure. -/
  | entry (a : Asm procs)
  /-- The target of jumps from other blocks. -/
  | block (a : Asm procs)
  deriving Inhabited

/-- Machine code, in the same shape as its listing but without the parts without any code. -/
inductive Content where
  | empty
  | bytes (bs : List UInt8)
  | seq (a b : Content)

namespace Content

def append : Content → Content → Content
  | empty, b => b
  | a, empty => a
  | a, b => seq a b

/-- The representation in `compiler.mm1`. -/
def toTm : Content → Tm
  | empty => "s0"
  | bytes bs => .bytes bs
  | seq a b => .app "sadd" [a.toTm, b.toTm]

def toBytes : Content → List UInt8
  | empty => []
  | bytes bs => bs
  | seq a b => a.toBytes ++ b.toBytes

end Content

namespace Asm

instance : Append (Asm procs) := ⟨seq⟩
instance : _root_.Coe (Inst procs) (Asm procs) := ⟨inst⟩

def size : Asm procs → Nat
  | empty => 0
  | inst i => i.size
  | seq a b => a.size + b.size
  | entry a | block a => a.size

def clobbers (callee : Fin procs → List Reg) : Asm procs → List Reg
  | empty => []
  | inst i => i.clobbers callee
  | seq a b => a.clobbers callee ++ b.clobbers callee
  | entry a | block a => a.clobbers callee

/-- Use the code in a program with more procedures. -/
def lift (h : m ≤ n) : Asm m → Asm n
  | empty => .empty
  | inst i => .inst (i.lift h)
  | seq a b => .seq (a.lift h) (b.lift h)
  | entry a => .entry (a.lift h)
  | block a => .block (a.lift h)

variable (address : Fin procs → Nat) (start : Nat)

/-- The representation in `compiler.mm1` of code at a position in the procedure at `start`. -/
def toTm (pos : Nat) : Asm procs → Tm
  | empty => "ASM0"
  | inst i => i.toTm pos address
  | seq a b => .app "ASM_A" [a.toTm pos, b.toTm (pos + a.size)]
  | entry a => .app "asmEntry" [.num start, a.toTm pos]
  | block a => .app "asmAt" [.num pos, a.toTm pos]

def content (pos : Nat) : Asm procs → Content
  | empty => .empty
  | inst .next => .empty
  | inst i => .bytes (i.encode fun f => (address f : Int) - (start + pos + i.size : Nat))
  | seq a b => (a.content pos).append (b.content (pos + a.size))
  | entry a | block a => a.content pos

end Asm

/-! ### Compiling procedures -/

namespace Code

/-- The sizes of the arrays. -/
private def sizes : Code procs n → List Nat
  | done => []
  | array bytes rest => bytes.length :: rest.sizes
  | write _ _ _ rest | call _ rest => rest.sizes

/-- The number of bytes on the stack, where the last array comes first. -/
def frame (code : Code procs n) : Nat := code.sizes.sum

/-- Registers for values that are stored in memory. -/
private def temporaries : List Reg := [.rax, .rdx, .r9]

private def storeBytes (offset : Nat) (bytes : List UInt8) : Asm procs :=
  balanced .empty .seq <| Std.Iter.toList <| (bytes.iter.zip (0...*).iter).map fun (b, i) =>
    let r := temporaries[i % temporaries.length]!
    .inst (.imm32 r b.toUInt32) ++ .inst (.storeByte (offset + i) r)

/-- Assign the results of some statements that do not have any machine code. -/
private def skip (n : Nat) (a : Asm procs) : Asm procs := n.iterate (.seq .empty) a

/-- Compile code to blocks that end with a jump or return, given the offsets of the arrays and the
statements in the current block. -/
private def blocks (frame free : Nat) (offsets : Vector Nat n) (stmts : Array (Asm procs)) :
    Code procs n → List (Asm procs)
  | done =>
    let epilogue := if frame == 0 then .inst .ret else .inst (.free frame) ++ .inst .ret
    [if stmts.isEmpty then epilogue else finish stmts epilogue]
  | array bytes rest =>
    let offset := free - bytes.length
    rest.blocks frame offset (offsets.push offset) (stmts.push (storeBytes offset bytes))
  | write fd count a rest =>
    let borrow := skip 1 (.inst (.lea .rsi offsets[a]) ++ .empty)
    let call := skip 3 <| .inst (.imm32 .rax 1) ++ (.inst (.imm64 .rdi fd) ++
      skip 1 (.inst (.imm64 .rdx count) ++ (.inst .syscall ++ .inst .next)))
    finish (stmts.push borrow) call :: rest.blocks frame free offsets #[]
  | call f rest => finish stmts (skip 1 (.inst (.call f) ++ .inst .next)) :: rest.blocks frame free offsets #[]
where
  finish (stmts : Array (Asm procs)) (terminator : Asm procs) : Asm procs :=
    balanced .empty .seq stmts.toList ++ terminator

def toAsm (code : Code procs 0) : Asm procs :=
  let prologue := if code.frame == 0 then .empty else .inst (.alloc code.frame)
  match code.blocks code.frame code.frame #v[] #[] with
  | [] => .empty
  | first :: rest => balanced .empty .seq (.entry (prologue ++ first) :: rest.map .block)

end Code

/-- The code that is executed first, which calls `main` if there is one. -/
def startAsm (main : Option (Fin procs)) : Asm procs :=
  let exit := .inst (.imm32 .rax 0x3c) ++ (.inst (.imm64 .rdi 0) ++ .inst .syscall)
  match main with
  | some f => .entry (Code.skip 3 (.inst (.call f) ++ .inst .next)) ++ .block exit
  | none => .entry (.empty ++ exit)

/-! ### Linking -/

/-- A procedure in the executable. -/
structure Routine where
  /-- The name of the procedure, or none for the code that is executed first. -/
  name : Option Atom
  start : Nat
  stop : Nat
  asm : Tm
  content : Tm
  bytes : List UInt8
  /-- The size of the stack frame. -/
  frame : Nat
  clobbers : List Reg

/-- The address of the first procedure in memory. -/
def textStart : Nat := 0x400078

/-- The position of the next procedure, so that all addresses except for the first one are aligned. -/
private def align (pos : Nat) : Nat := (textStart + pos + 15) / 16 * 16 - textStart

/-- Put everything that can be reached from the start in an executable. The second result contains the
procedures in the order in which they should be verified. -/
def link (program : Program n) : Except String (Array Routine × List Routine) := do
  let main := match program.find? "main" with
    | some (_, .proc f _) => some f
    | _ => none
  let (order, verified) := main.elim (#[], #[]) program.reachable
  let mut procs : Vector (Option (Asm n × Nat)) n := .replicate n none
  for f in order do
    let p := program.get f
    match p.code with
    | .error msg => throw s!"MMC: compiling '{p.name}' is not supported by mm0-lean, because {msg}"
    | .ok code =>
      unless code.frame ≤ 0xff8 do throw s!"MMC: the stack frame of '{p.name}' is too large for mm0-lean"
      procs := procs.set f (some (code.toAsm.lift (Nat.le_of_lt f.isLt), code.frame))
  let mut starts : Vector Nat n := .replicate n 0
  let start := startAsm main
  let mut pos := align start.size
  for f in order do
    starts := starts.set f pos
    pos := align (pos + procs[f].elim 0 (·.1.size))
  let mut clobbers : Vector (List Reg) n := .replicate n []
  for f in verified do
    let regs := procs[f].elim [] (·.1.clobbers fun f => clobbers[f])
    clobbers := clobbers.set f ((List.finRange 16).filter regs.contains)
  let routine (name : Option Atom) (start : Nat) (asm : Asm n) (frame : Nat) (clobbers : List Reg) : Routine :=
    let content := asm.content (starts[·]) start 0
    let size := asm.size
    let stop := align (start + size)
    let padding := stop - (start + size)
    { name, start, stop, frame, clobbers
      asm := asm.toTm (starts[·]) start 0
      content := if padding == 0 then content.toTm else .app "sadd" [content.toTm, .zeros padding]
      bytes := content.toBytes ++ List.replicate padding 0 }
  let compile (f : Fin n) : Option Routine := do
    let (asm, frame) ← procs[f]
    return routine (some (program.get f).name) starts[f] asm frame clobbers[f]
  return (#[routine none 0 start 0 []] ++ order.filterMap compile, (verified.iter.filterMap compile).toList)

/-- An executable file with the given machine code. -/
def elf (code : List UInt8) : ByteArray := .mk (header ++ size ++ size ++ littleEndian 8 0x200000 ++ code).toArray
where
  size := littleEndian 8 code.length
  header : List UInt8 := [
    /- Magic number, 64 bit, little endian, version 1, and padding -/
    0x7f, 'E'.toUInt8, 'L'.toUInt8, 'F'.toUInt8, 2, 1, 1, 0] ++ littleEndian 8 0 ++
    /- Executable file, x86-64, version 1 -/
    littleEndian 2 2 ++ littleEndian 2 0x3e ++ littleEndian 4 1 ++
    /- Entry point, program header, no section header, no flags -/
    littleEndian 8 textStart ++ littleEndian 8 0x40 ++ littleEndian 8 0 ++ littleEndian 4 0 ++
    /- The size of this header, and the size and number of the entries in the other headers -/
    [0x40, 0x38, 1, 0x40, 0, 0].flatMap (littleEndian 2) ++
    /- Program header: loadable, all permissions, offset in the file, virtual and physical address -/
    littleEndian 4 1 ++ littleEndian 4 7 ++ [0x78, textStart, 0].flatMap (littleEndian 8)

end MM0.Mmc
