import MM0.Mmc.Logic

/-! Which theorems in `compiler.mm1` can prove a goal about numbers, machine code or contexts. -/

namespace MM0.Mmc

/-- A hexadecimal digit as part of a name. -/
def hexDigit (n : Nat) : String := (Nat.digitChar n).toString

/-! ### Literals -/

namespace Tm

/-- The constant `x0`, ..., `xf`. -/
def digit (n : Nat) : Tm := s!"x{hexDigit n}"

/-- The constant `d0`, ..., `d16`. -/
def dec (n : Nat) : Tm := s!"d{n}"

/-- A hexadecimal number. -/
def num (n : Nat) : Tm :=
  if n < 16 then .app "h2n" [digit n] else .app "hex" [num (n / 16), digit (n % 16)]

def nonneg (n : Nat) : Tm := .app "posZ" [num n]

/-- An integer, where the negative numbers start at `-1`. -/
def int : Int → Tm
  | .ofNat n => nonneg n
  | .negSucc n => .app "negZ" [num n]

def byte (b : UInt8) : Tm := .app "ch" [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- A string that is not empty. -/
def bytes : List UInt8 → Tm
  | [] => "s0"
  | [b] => .app "s1" [byte b]
  | b :: bs => .app "scons" [byte b, bytes bs]

/-- The constant `_x00x1`, ..., `_x00xf`, which are strings of zeros. -/
def zeros (n : Nat) : Tm := s!"_x00x{hexDigit n}"

def digit? : Tm → Option Nat
  | .app x [] => (0...16).iter.find? fun n => x == s!"x{hexDigit n}"
  | _ => none

def dec? : Tm → Option Nat
  | .app x [] => if x.startsWith "d" then (x.drop 1).toNat? else none
  | _ => none

def num? : Tm → Option Nat
  | .app "h2n" [d] => d.digit?
  | .app "hex" [a, d] => return 16 * (← a.num?) + (← d.digit?)
  | _ => none

/-- The number at the end of `_x00x1`, ..., `_x00xf`, which are strings of zeros. -/
def zeros? : Tm → Option String
  | .app x [] => if x.startsWith "_x00x" then some (x.drop 5).toString else none
  | _ => none

/-- The number of characters in a string. -/
def length? : Tm → Option Nat
  | "s0" => some 0
  | .app "s1" _ => some 1
  | .app "scons" [_, s] => return (← s.length?) + 1
  | _ => none

end Tm

namespace Rules

open Tm

/-! ### Arithmetic -/

/-- The theorem for `a + b + carry`. -/
private def addition (carry a b : Nat) : Atom :=
  let op := if carry == 0 then "add" else "adc"
  if a < 16 && b < 16 then s!"dec{op}{hexDigit a}{hexDigit b}" else
    let size (n : Nat) := if n < 16 then "0" else "x"
    s!"{op}_{size a}{size b}{(a % 16 + b % 16 + carry) / 16}"

private def successor (a : Nat) : Atom :=
  if a < 16 then s!"decsuc{hexDigit a}" else if a % 16 == 15 then "decsucxf" else "decsucx"

private def less (a b : Nat) : Atom :=
  if b < 16 then s!"declt{hexDigit a}{hexDigit b}" else if a < 16 then "declt0x"
  else if a / 16 == b / 16 then "decltx2" else "decltx1"

/-- The number of bits in each part of a hexadecimal digit, from the name of the relation. -/
private def partition? (f : Atom) : Option (List Nat) :=
  if f.startsWith "splitBits" then some ((f.drop 9).chars.map (·.toNat - '0'.toNat)).toList else none

private def split (digit : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => digit % 2 ^ k :: split (digit >>> k) ks

private def join : List (Nat × Nat) → Nat
  | [] => 0
  | (k, n) :: rest => n + 2 ^ k * join rest

/-- A digit and its parts determine each other. -/
private def splitBits (f : Atom) (sizes : List Nat) (parts : List Tm) (digit : Tm) : Step :=
  match digit.digit? <|> (parts.mapM dec?).map fun ns => join (sizes.zip ns) with
  | none => .wait
  | some n => .attempt (.app f ((split n sizes).map dec ++ [.digit n])) [s!"{f}_{hexDigit n}"]

/-- An equation where the right hand side can be computed. -/
private def equation (lhs : Tm) : Option (Tm × List Atom) :=
  match lhs with
  | .app "add" [a, b] => return (num ((← a.num?) + (← b.num?)), [addition 0 (← a.num?) (← b.num?)])
  | .app "suc" [.app "add" [a, b]] =>
    return (num ((← a.num?) + (← b.num?) + 1), [addition 1 (← a.num?) (← b.num?)])
  | .app "suc" [a] => return (num ((← a.num?) + 1), [successor (← a.num?)])
  | .app "h2n" [a] => return (dec (← a.digit?), [s!"h2n{hexDigit (← a.digit?)}"])
  | .app "bit" [.app "h2n" [a], i] =>
    return (dec ((← a.digit?) >>> (← i.dec?) % 2), [s!"xbit{hexDigit (← a.digit?)}{← i.dec?}"])
  | .app "znsub" [a, b] => return (int ((← a.num?) - (← b.num?)), ["znsub_posZ", "znsub_negZ"])
  | _ => none

/-- A function of the REX prefix or of the operand size. -/
private def prefixRules : Tm → List Atom
  | .app "opSize" _ => ["opSize_64", "opSize_32", "opSize_8"]
  | .app "opSizeW" _ => ["opSizeW_0", "opSizeW_S"]
  | .app f _ => [s!"{f}_0", s!"{f}_Si"]
  | .mvar _ => []

/-! ### Machine code -/

/-- The theorems for the first byte (after the REX prefix) of an instruction. -/
private def opcodes : List Atom := [
  "parseBinopRAX", "parseBinopImm", "parseBinopImm8", "parseBinopReg", "parseBinopHi",
  "parseBinopHi1", "parseBinopHiReg", "parseMovSLQ", "parseMovSB", "parseMovZB", "parseMovStore",
  "parseMovZLQ", "parseMovLoad", "parseMov32", "parseMov64", "parseMovImm", "parsePushImm8",
  "parsePushImm32", "parsePushReg", "parsePushMem", "parsePopReg", "parseJump8", "parseJump32",
  "parseJCC8", "parseJCCTwo", "parseCall", "parseRet", "parseCDQ", "parseCQO", "parseLea32",
  "parseLea64", "parseTest", "parseTestRAX", "parseTestHi", "parseInc", "parseDec", "parseNot",
  "parseNeg", "parseMul", "parseDiv", "parseSetCC", "parseCMov", "parseSysCall", "parseUD2",
  "parseAssert"]

/-- The listing of a part of a procedure, that corresponds to some machine code. -/
private def listing : Tm → List Atom
  | .app "ASM_A" _ => ["localAssembleA_I", "localAssemble0_l", "localAssemble0_r"]
  | .app "asmAt" _ => ["asmAtI"]
  | .app "asmEntry" _ => ["asmEntryI"]
  | _ => ["parseInstE"]

/-- The listing of a part of a procedure without machine code. -/
private def emptyListing : Tm → List Atom
  | "ASM0" => ["localAssemble0_0"]
  | .app "ASM_A" _ => ["localAssemble0_A"]
  | .app "asmAt" _ => ["asmAt0"]
  | .app "asmEntry" _ => ["asmEntry0"]
  | .app "instJump" _ => ["parseFallthrough"]
  | _ => []

/-! ### Machine contexts -/

/-- The number of levels in the tree of a machine context. -/
private def depth : Tm → Nat
  | .app "mctxA" [a, b] => max (depth a) (depth b) + 1
  | _ => 0

/-- Add an element at the end of a tree, and keep it balanced. -/
private def append (mctx val : Tm) : Tm :=
  match mctx with
  | "mctx0" => val
  | .app "mctxA" [a, b] => match append b val with
    | c@(.app "mctxA" [c₁, c₂]) =>
      if depth c ≥ depth a + 2 then .app "mctxA" [.app "mctxA" [a, c₁], c₂] else .app "mctxA" [a, c]
    | c => .app "mctxA" [a, c]
  | _ => .app "mctxA" [mctx, val]

private def pushMCtx (mctx val target : Tm) : List Atom :=
  match mctx, target with
  | "mctx0", _ => ["pushMCtx_0"]
  | .app "mctxA" [a, _], .app "mctxA" [a', _] => if a == a' then ["pushMCtx_R"] else ["pushMCtx_rotL"]
  | _, _ => if target == .app "mctxA" [mctx, val] then ["pushMCtx_1R"] else []

end Rules

open Rules Tm in
/-- The theorems for each goal, except for the ones that need a proof that is not found by search. -/
def rules (goal : Tm) : Step := Id.run do
  let .app f es := goal | return .wait
  /- Use some theorems when some subexpressions are known. -/
  let when (known : List Tm) (lemmas : List Atom) : Step :=
    if known.all isClosed then .attempt goal lemmas else .wait
  if let some sizes := partition? f then return splitBits f sizes es.dropLast (es.getLastD "x0")
  match f, es with
  -- Arithmetic
  | "eq", [lhs, rhs] =>
    if let some (value, lemmas) := equation lhs then return .attempt (.app "eq" [lhs, value]) lemmas
    /- A digit is also determined by its value. -/
    if let (.app "h2n" [_], some n) := (lhs, rhs.dec?) then return .attempt goal [s!"h2n{hexDigit n}"]
    let .app g _ := lhs | return .wait
    return if ["add", "suc", "h2n", "bit", "znsub"].contains g then .wait else
      when [lhs] (prefixRules lhs)
  | "lt", [a, b] =>
    let (some m, some n) := (a.num?, b.num?) | return .wait
    return .attempt goal (if m < n then [less m n] else [])
  | "le", [a, b] => return when [a, b] ["leid", "ltlei"]
  | "isU64", [n] => return when [n] <| n.num?.elim [] fun n => [s!"isU64_{hexDigit ((Nat.toDigits 16 n).length - 1)}"]
  -- Strings
  | "strlen", [s, _] => return when [s] <| match s.zeros?, s.length? with
      | some n, _ => [s!"strlen_x00x{n}"]
      | none, some n => [s!"strlen{hexDigit n}"]
      | none, none => []
  | "consStr", [_, _, s] => return when [s] ["consStr0", "consStrS"]
  | "parseUBytes", [k, n, _] =>
    return when [k, n] <| (List.range' 1 7).map (s!"parseUBytes_x00x{·}") ++
      ["parseUBytes01", "parseUBytes02", "parseUBytesS1", "parseUBytesS2", "parseUBytesS"]
  | "parseIBytesPos", [k, _, s] =>
    return when [k, s] ["parseIBytesPos01", "parseIBytesPos02", "parseIBytesPosS1", "parseIBytesPosS2",
      "parseIBytesPosS"]
  | "parseIBytesNeg", [k, _, s] =>
    return when [k, s] ["parseIBytesNeg01", "parseIBytesNeg02", "parseIBytesNegS0", "parseIBytesNegS1",
      "parseIBytesNegS2", "parseIBytesNegS"]
  | "parseImmN", [k, _, s] => return when [k, s] ["parseImmN_pos", "parseImmN_neg"]
  | "parseImm8", [_, s] => return when [s] ["parseImm8_I"]
  | "parseImm32", [_, s] => return when [s] ["parseImm32_I"]
  | "parseImm64", [_, s] => return when [s] ["parseImm64_I"]
  | "parseImm8S", [_, s, _] => return when [s] ["parseImm8S_0", "parseImm8S_I"]
  | "parseImm32S", [_, s, _] => return when [s] ["parseImm32S_0", "parseImm32S_I"]
  | "parseImm", [sz, _, s] => return when [sz, s] ["parseImm_8", "parseImm_32", "parseImm_64"]
  -- Operands
  | "parseDisplacement", [mod, _, s, _] =>
    return when [mod, s] ["parseDisplacement_0", "parseDisplacement_8", "parseDisplacement_32"]
  | "parseSI", [_, ix, _] => return when [ix] <| ix.digit?.elim [] fun n => [s!"parseSI_{hexDigit n}"]
  | "sibSideCond", [base, mod] =>
    return when [base, mod] <| match mod.dec?, base.digit? with
      | some 0, some n => if n < 8 then [s!"sibSideCond_B{n}"] else []
      | some n, _ => [s!"sibSideCond_M{n}"]
      | _, _ => []
  | "modrmSideCond", [rm, mod] =>
    return when [rm, mod] <| match rm.dec?, mod.dec? with
      | some 5, some n => if n == 0 then [] else [s!"modrmSideCond_5{n}"]
      | some 4, _ => []
      | some n, _ => [s!"modrmSideCond_{n}"]
      | _, _ => []
  | "parseModRM2", [rex, _, rm, mod, s, _] =>
    return when [rex, rm, mod, s] ["parseModRM2_reg", "parseModRM2_rip", "parseModRM2_sib0",
      "parseModRM2_sibReg", "parseModRM2_disp"]
  | "parseModRM", [rex, _, _, s, _] => return when [rex, s] ["parseModRM_I"]
  | "hasREX", [rex, _] => return when [rex] ["hasREX0", "hasREXS"]
  -- Instructions
  | "parseBinop", _ => return .attempt goal ["parseBinopClear32", "parseBinopClear64", "parseBinopBinop"]
  | "parseOpc", _ => return .attempt goal opcodes
  | "parseInst", [_, y, s, _] =>
    return when [y, s] ["parseInst11", "parseInst10", "parseInst01", "parseInst00"]
  | "localAssemble", [p, s, x, _, asm] => return when [p, s, x, asm] (listing asm)
  | "localAssemble0", [p, x, asm] => return when [p, x, asm] (emptyListing asm)
  | "assemble", [s, x, _, asm] =>
    let padded := match s with | .app "sadd" [_, t] => t.zeros?.isSome | _ => false
    return when [s, x, asm] [if padded then "assemble_pad" else "asmProcI"]
  -- Contexts
  | "pushMCtx", [mctx, val, _] =>
    if !(mctx.isClosed && val.isClosed) then return .wait
    let target := if goal.isClosed then es.getLastD "mctx0" else append mctx val
    return .attempt (.app "pushMCtx" [mctx, val, target]) (pushMCtx mctx val target)
  | "accumClob", [clob, _, _] => return when [clob] ["accumClob_0", "accumClob_S"]
  | "accumArgs", [args, _, _] => return when [args] ["accumArgs0"]
  | "bddMCtx", [mctx, _, _] => return when [mctx] ["bddMCtx_FREE", "bddMCtx_A"]
  | "okMCtx", [mctx] => return when [mctx] ["okMCtx_0", "okMCtx_S"]
  | "okPrologue", [_, mctx, code, _, _] => return when [mctx, code] ["okPrologue_alloc0", "okPrologue_alloc"]
  | "buildStart", _ => return .attempt goal ["buildStartI"]
  /- The correctness of code is not proved yet, just like in the original compiler. -/
  | "okCode", _ => return when [goal] ["sorry"]
  | _, _ => return .attempt goal []

end MM0.Mmc
