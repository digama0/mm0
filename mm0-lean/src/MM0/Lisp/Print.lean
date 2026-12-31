import MM0.Lisp.Value

/-! Converting lisp values to text. -/

namespace MM0

private def hexDigit (n : Nat) : Char := Nat.digitChar n

/-- Write a string as it appears in lisp code. -/
def quoteString (s : ByteArray) : String :=
  s.foldl (fun out b => out ++ escape (Char.ofUInt8 b)) "\"" ++ "\""
where
  escape : Char → String
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '"' => "\\\""
    | c => if ' ' ≤ c && c ≤ '~' then c.toString
      else ("\\x".push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))

/-- Name things a, b, ..., z, aa, ab, ... -/
def alphanumber (n : Nat) : String := String.ofList (go n [])
where
  go (n : Nat) (acc : List Char) : List Char :=
    let acc := Char.ofNat ('a'.toNat + n % 26) :: acc
    if n < 26 then acc else go (n / 26 - 1) acc
  termination_by n

private def Proc.print (src : Source) : Proc → String
  | builtin b => b.name
  | closure _ info .. =>
    let (line, col) := src.position info.pos.span.start
    s!"#<fn {info.name.elim "" (· ++ " ")}at {info.pos.file.name} {line + 1}:{col + 1}>"
  | cont _ => "#<match cont>"
  | refineCallback => "#<refine>"
  | mmcCompiler _ => "#<mmc-compiler>"
  | proofThunk x => s!"#<proof of {x}>"
  | mergeMap _ => "#<merge-map>"

/-- Convert a value to text. The source file is used to display the positions of functions. -/
partial def Val.print (src : Source) (v : Val) : BaseIO String := value ∅ "" v
where
  /-- Append a value to the output, given how often each reference is around it. -/
  value (refs : Std.HashMap Nat Nat) (out : String) : Val → BaseIO String
    | atom x => return out ++ x
    | list [] => return out ++ "()"
    | list (e :: es) => do elements refs (← value refs (out.push '(') e) es (list [])
    | dotted [] r => value refs out r
    | dotted (e :: es) r => do elements refs (← value refs (out.push '(') e) es r
    | annot _ v => value refs out v
    | number n => return out ++ toString n
    | string s => return out ++ quoteString s
    | bool b => return out ++ if b then "#t" else "#f"
    | .syntax s => return out ++ s.name
    | undef => return out ++ "#undef"
    | proc p => return out ++ p.print src
    | atomMap m => do
      let mut out := out ++ "(atom-map!"
      for (k, v) in m.toList.mergeSort (·.1 ≤ ·.1) do
        out := (← value refs (out ++ " [" ++ k ++ " ") v).push ']'
      return out.push ')'
    | ref id cell => do
      -- A reference that is inside itself is displayed until it is too deeply nested
      let depth := refs.getD id 0
      if depth > 30 then return out ++ "#<ref>"
      value (refs.insert id (depth + 1)) out (← cell.get)
    | mvar i _ => return out ++ "?" ++ alphanumber i
    | goal t => return (← value refs (out ++ "(goal ") t).push ')'
  /-- The elements of a list after the first one, and the closing parenthesis. -/
  elements (refs : Std.HashMap Nat Nat) (out : String) : List Val → Val → BaseIO String
    | e :: es, r => do elements refs (← value refs (out.push ' ') e) es r
    | [], list [] => return out.push ')'
    | [], list es => elements refs out es (list [])
    | [], dotted es r => elements refs out es r
    | [], r => do
      if ← r.isNil then return out.push ')'
      return (← value refs (out ++ " . ") r).push ')'

end MM0
