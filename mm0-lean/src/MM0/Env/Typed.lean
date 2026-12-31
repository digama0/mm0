import MM0.Core.Proof.Implements
import MM0.Env.Expr

/-! The sorts and terms of a file as a signature of the core language in `MM0.Core`.

A core sort is a name together with the modifiers, and a core term is a name together with the type. So
the types of expressions do not depend on the environment, which grows all the time. What has been
declared is in the `Core.Theory` of an environment. -/

namespace MM0

def Modifiers.sortInfo (ms : Modifiers) : Core.SortInfo where
  pure := ms.has .pure
  strict := ms.has .strict
  provable := ms.has .provable
  free := ms.has .free

structure SortDecl where
  name : Atom
  info : Core.SortInfo
  deriving DecidableEq

abbrev sorts : Core.Sorts := { Name := SortDecl, text := (·.name), info := (·.info) }

structure TermDecl where
  name : Atom
  type : Core.TermType sorts

abbrev signature : Core.Signature := { sorts, Term := TermDecl, text := (·.name), type := (·.type) }

/-- A declaration that was checked, without its proof. -/
inductive CoreDecl where
  | sort (s : SortDecl)
  /-- A term, or a definition without a value. -/
  | term (t : TermDecl)
  | def (t : TermDecl) (value : Core.Def signature t.type) (access : DefAccess)
  /-- An axiom, or a theorem that is assumed because its proof is missing or not valid. -/
  | axiom (name : Atom) (A : Core.ThmType signature)
  | theorem (name : Atom) (A : Core.ThmType signature) (isPublic : Bool)

def CoreDecl.name : CoreDecl → Atom
  | .sort s => s.name
  | .term t | .def t .. => t.name
  | .axiom x _ | .theorem x .. => x

end MM0
