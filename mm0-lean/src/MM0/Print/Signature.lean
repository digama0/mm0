import MM0.Syntax.AST
import MM0.Print.Pretty

/-! Displaying declarations in the same format as they are written in a file. -/

namespace MM0

private def Modifiers.text (ms : Modifiers) : String := String.join (ms.toList.map (s!"{·} "))

def Sort'.signature (s : Sort') : String := s!"{s.mods.text}sort {s.name};"

/-- A binder as it was written in a file, without the parentheses if it is not a bound variable. -/
def Binder.signature (src : Source) (b : Binder) : String :=
  let name := (b.name.map (·.text)).getD "_"
  let type := b.type.elim "" fun ty => s!": {src.slice ty.span}"
  let text := (if b.kind == .dummy then "." else "") ++ name ++ type
  if b.kind.isBound then s!"\{{text}}" else text

/-- A sort, and the bound variables that something of this sort depends on. -/
private def dependentType (args : List VarDecl) (sort : Atom) (deps : Deps) : String :=
  let bound := args.filterMap fun | ⟨x, .bound _⟩ => some (x.getD "_") | _ => none
  " ".intercalate (sort :: deps.select bound)

/-- Variables that have the same type. -/
private def binderGroup (args : List VarDecl) (names : List (Option Atom)) (type : VarType) : String :=
  let names := " ".intercalate (names.map (·.getD "_"))
  match type with
  | .bound s => s!"\{{names}: {s}}"
  | .reg s ds => s!"({names}: {dependentType args s ds})"

private def binders (args : List VarDecl) : Doc :=
  .join <| (args.splitBy (·.type == ·.type)).map fun vs =>
    .softline ++ binderGroup args (vs.map (·.name)) (vs.headD default).type

namespace Decl

def args : Decl → List VarDecl
  | term t | thm t => t.args.toList

/-- The type of a variable in a declaration. -/
def argSignature? (d : Decl) (x : Atom) : Option String :=
  (d.args.find? (·.name == some x)).map fun v => binderGroup d.args [v.name] v.type

/-- The start of a declaration, up to the colon. -/
private def head (keyword : String) (d : Decl) : Doc := .group (s!"{keyword} {d.name}" ++ binders d.args ++ ":")

end Decl

namespace Term

private def type (t : Term) : String := dependentType t.args.toList t.ret t.deps.toNat

private def simpleNota (keyword : String) (t : Term) (tk : Token) (p : Prec) : Doc :=
  s!"{keyword} {t.name}: ${tk}$ prec {p};"

/-- The command that would declare a notation, given its first token if it is not an infix. -/
private def notation? (pe : ParserEnv) (t : Term) (tk : Token) (isInfix : Bool) : Option Doc := do
  let n ← if isInfix then pe.infixes[tk]? else pe.prefixes[tk]?
  let (_, prec) ← pe.consts[tk]?
  if !isInfix && n.isPrefix prec then return t.simpleNota "prefix" tk prec
  if isInfix then
    if let some right := n.infix? prec then
      return t.simpleNota (if right then "infixr" else "infixl") tk prec
  let const (tk : Token) : Doc := s!"(${tk}$:{(pe.consts[tk]?.map (·.2)).getD .max})"
  let names := t.args.toList.map (·.name.getD "_")
  let lits := n.lits.map fun
    | .var i _ => (names[i]?.getD "_" : Doc)
    | .const tk => const tk
  let lits := if isInfix then lits else const tk :: lits
  let assoc : Doc := match isInfix, n.right with
    | true, some right => s!": {prec} {if right then "rassoc" else "lassoc"}"
    | _, _ => .nil
  let start := .group (Decl.head "notation" (.term t) ++ .softline ++ t.type ++ " =")
  return .group <| start ++ .line ++
    .group (.join (lits.intersperse .softline) ++ assoc ++ ";")

/-- The commands for the coercion and the notations of a term. -/
private def notations (pe : ParserEnv) (t : Term) : List Doc :=
  let d := pe.declNota.getD t.name {}
  let coe := match d.coe, t.args.types with
    | true, [ty] => [(s!"coercion {t.name}: {ty.sort} > {t.ret};" : Doc)]
    | _, _ => []
  coe ++ d.tokens.filterMap fun (tk, isInfix) => t.notation? pe tk isInfix

end Term

/-- A declaration without its proof, and its notations. -/
def Decl.signature (p : Pretty) (d : Decl) : BaseIO String := do
  match d with
  | .term t =>
    let doc ← match t.kind with
      | .def (some e) =>
        let value ← p.delimited (e.toLisp t.args.names) " $;"
        pure <| .group (d.head s!"{t.vis.text}def" ++ .softline ++ (t.type ++ " =" : String) ++ .line ++ value)
      | _ =>
        pure (d.head (if t.isDef then s!"{t.vis.text}def" else "term") ++ .softline ++ (t.type ++ ";" : String))
    return "\n".intercalate ((doc :: t.notations p.env.parser).map Doc.render)
  | .thm t =>
    let (hyps, ret) := t.instantiate t.args.names
    let hyps ← hyps.mapM fun h => return (← p.delimited h) ++ " >" ++ .line
    let start := d.head (if t.isAxiom then "axiom" else s!"{t.vis.text}theorem")
    return Doc.render <| .group <| .nest 2 <| start ++ .line ++ .join hyps ++ (← p.delimited ret) ++ ";"

/-- Remove the spaces that are before every line of a documentation comment. -/
def trimMargin (doc : String) : String :=
  let lines := (doc.split '\n').toList
  let margins := (lines.filter (!·.trimAscii.isEmpty)).map fun l => (l.takeWhile ' ').utf8ByteSize
  "\n".intercalate (lines.map fun l => (l.drop (margins.min?.getD 0)).copy)

end MM0
