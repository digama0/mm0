import MM0.Core.Proof.Extend
import MM0.Env.Compare

/-! The declarations of a file in the core language, with a proof that they implement a specification.

The specification is what the file says to its readers: the sorts, terms and axioms, and the public
definitions and theorems. Theorems without a valid proof are axioms in it, so nothing is assumed silently. -/

namespace MM0

open Std (TreeMap)
open Core (Theory Spec Implements Proves)

/-! ### Names -/

/-- Sorts have their own names, and terms and theorems share theirs. The first part is true for sorts. -/
def Key := Bool × Atom

namespace Key

def sort (x : Atom) : Key := (true, x)
def decl (x : Atom) : Key := (false, x)

instance : Ord Key := lexOrd
instance : Std.TransOrd Key := letI := lexOrd (α := Bool) (β := Atom); inferInstanceAs (Std.TransOrd (Bool × Atom))
instance : Std.LawfulEqOrd Key := letI := lexOrd (α := Bool) (β := Atom); inferInstanceAs (Std.LawfulEqOrd (Bool × Atom))

end Key

/-- Is a name used in a theory? -/
def HasKey (E : Theory signature) : Key → Prop
  | (true, x) => E.HasSortName x
  | (false, x) => E.HasName x

theorem HasKey.mono {E E' : Theory signature} (le : E.Le E') : {k : Key} → HasKey E k → HasKey E' k
  | (true, _), h => Theory.HasSortName.mono le h
  | (false, _), h => Theory.HasName.mono le h

namespace CoreDecl

def key : CoreDecl → Key
  | .sort s => .sort s.name
  | d => .decl d.name

/-! ### Valid declarations -/

/-- What can be used after a declaration. -/
def addTo (E : Theory signature) : CoreDecl → Theory signature
  | .sort s => E.addSort s
  | .term t => E.addTerm t
  | .def t d _ => E.addDef t d
  | .axiom x A | .theorem x A _ => E.addThm x A

/-- A declaration only uses what is in a theory. -/
def Uses (E : Theory signature) : CoreDecl → Prop
  | .sort _ => True
  | .term t => E.UsesType t.type
  | .def t d _ => E.UsesType t.type ∧ E.UsesDef d
  | .axiom _ A | .theorem _ A _ => E.UsesThm A

def Proved (E : Theory signature) : CoreDecl → Prop
  | .theorem _ A _ => Proves E A
  | _ => True

theorem Uses.mono {E E' : Theory signature} (le : E.LeTerms E') : {d : CoreDecl} → d.Uses E → d.Uses E'
  | .sort _, _ => trivial
  | .term _, h => Theory.UsesType.mono le h
  | .def .., h => ⟨Theory.UsesType.mono le h.1, Theory.UsesDef.mono le h.2⟩
  | .axiom .., h | .theorem .., h => Theory.UsesThm.mono le h

theorem Proved.mono {E E' : Theory signature} (le : E.Le E') : {d : CoreDecl} → d.Proved E → d.Proved E'
  | .theorem .., h => Proves.mono le h
  | .sort _, _ | .term _, _ | .def .., _ | .axiom .., _ => trivial

theorem le_addTo (E : Theory signature) (d : CoreDecl) : E.Le (d.addTo E) := by
  cases d <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intros <;> first | assumption | exact .inr ‹_›

/-- Everything that a declaration adds to a theory was there before, or is there without the theory. -/
theorem addTo_le {E E' : Theory signature} (le : E.Le E') {d : CoreDecl} (own : (d.addTo .empty).Le E') :
    (d.addTo E).Le E' := by
  cases d <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intros <;> rename_i h <;>
    first
    | exact le.hasSort h
    | exact le.hasTerm h
    | exact le.hasDef h
    | exact le.hasThm h
    | exact h.elim (fun h => own.hasSort (.inl h)) le.hasSort
    | exact h.elim (fun h => own.hasTerm (.inl h)) le.hasTerm
    | exact h.elim (fun h => own.hasDef (.inl h)) le.hasDef
    | exact h.elim (fun h => own.hasThm (.inl h)) le.hasThm

theorem own_le (E : Theory signature) (d : CoreDecl) : (d.addTo .empty).Le (d.addTo E) := by
  cases d <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intros <;> rename_i h <;>
    first | exact h.elim | exact h.elim .inl False.elim

theorem addTo_mono {E E' : Theory signature} (le : E.Le E') (d : CoreDecl) : (d.addTo E).Le (d.addTo E') :=
  addTo_le (le.trans (le_addTo E' d)) (own_le E' d)

theorem hasKey_addTo {E : Theory signature} {d : CoreDecl} {k : Key} (h : HasKey (d.addTo E) k) : k = d.key ∨ HasKey E k := by
  obtain ⟨_ | _, x⟩ := k
  · cases d with
    | sort => exact .inr h
    | term | «def» =>
      obtain ⟨t, rfl | h, rfl⟩ | h := h
      · exact .inl rfl
      · exact .inr (.inl ⟨t, h, rfl⟩)
      · exact .inr (.inr h)
    | «axiom» | «theorem» =>
      obtain h | ⟨A, ⟨rfl, _⟩ | h⟩ := h
      · exact .inr (.inl h)
      · exact .inl rfl
      · exact .inr (.inr ⟨A, h⟩)
  · cases d with
    | sort =>
      obtain ⟨s, rfl | h, rfl⟩ := h
      · exact .inl rfl
      · exact .inr ⟨s, h, rfl⟩
    | term | «def» | «axiom» | «theorem» => exact .inr h

end CoreDecl

/-! ### Lists of declarations

The last declaration is the first one in the list. -/

def theoryOf (ds : List CoreDecl) : Theory signature := ds.foldr (fun d E => d.addTo E) .empty

/-- Every declaration has a new name, and only uses the ones before it. -/
def AllValid : List CoreDecl → Prop
  | [] => True
  | d :: ds => ¬ HasKey (theoryOf ds) d.key ∧ d.Uses (theoryOf ds) ∧ AllValid ds

/-- Every theorem is proved with the ones before it. -/
def AllProved : List CoreDecl → Prop
  | [] => True
  | d :: ds => d.Proved (theoryOf ds) ∧ AllProved ds

theorem theoryOf_mem {d : CoreDecl} : {ds : List CoreDecl} → d ∈ ds → (d.addTo .empty).Le (theoryOf ds)
  | _ :: ds, .head _ => d.own_le (theoryOf ds)
  | e :: ds, .tail _ h => (theoryOf_mem h).trans (e.le_addTo (theoryOf ds))

/-! ### The specification -/

/-- What the readers of a file see of a declaration. -/
def CoreDecl.publish (hideLocal : Bool) : CoreDecl → Option CoreDecl
  | .def t _ .abstract => some (.term t)
  | .def t d .local => if hideLocal then none else some (.def t d .local)
  | .theorem _ _ false => none
  | d => some d

def publicDecls (hideLocal : Bool) : List CoreDecl → List CoreDecl
  | [] => []
  | d :: ds => match d.publish hideLocal with
    | some d => d :: publicDecls hideLocal ds
    | none => publicDecls hideLocal ds

theorem publicDecls_cons (hide : Bool) (d : CoreDecl) (ds : List CoreDecl) :
    publicDecls hide (d :: ds) = match d.publish hide with
      | some d => d :: publicDecls hide ds
      | none => publicDecls hide ds := rfl

theorem mem_publicDecls {d e : CoreDecl} (h : d.publish hide = some e) : {ds : List CoreDecl} → d ∈ ds → e ∈ publicDecls hide ds
  | _ :: _, .head _ => by simp [publicDecls, h]
  | d' :: _, .tail _ m => by
    have := mem_publicDecls h m
    unfold publicDecls
    split
    · exact .tail _ this
    · exact this

theorem CoreDecl.publish_le {d e : CoreDecl} (h : d.publish hide = some e) (E : Theory signature) :
    (e.addTo E).Le (d.addTo E) ∧ e.key = d.key := by
  have refl (E : Theory signature) : E.Le E := ⟨⟨id, id⟩, id, id⟩
  cases d with
  | sort | term | «axiom» => cases h; exact ⟨refl _, rfl⟩
  | «def» t d access =>
    cases access with
    | «public» => cases h; exact ⟨refl _, rfl⟩
    | abstract => cases h; exact ⟨⟨⟨id, id⟩, .inr, id⟩, rfl⟩
    | «local» =>
      cases hide with
      | true => cases h
      | false => cases h; exact ⟨refl _, rfl⟩
  | «theorem» x A isPublic =>
    cases isPublic with
    | true => cases h; exact ⟨refl _, rfl⟩
    | false => cases h

theorem publicDecls_le (hide : Bool) : (ds : List CoreDecl) → (theoryOf (publicDecls hide ds)).Le (theoryOf ds)
  | [] => Theory.empty_le
  | d :: ds => by
    have le := publicDecls_le hide ds
    unfold publicDecls
    split
    · next h => exact (CoreDecl.addTo_mono le _).trans (CoreDecl.publish_le h _).1
    · exact le.trans (d.le_addTo _)

/-- Every sort and term is public if local definitions are not hidden. -/
theorem le_publicDecls : (ds : List CoreDecl) → (theoryOf ds).LeTerms (theoryOf (publicDecls false ds))
  | [] => ⟨id, id⟩
  | d :: ds => by
    have le := le_publicDecls ds
    cases d with
    | sort => exact ⟨Or.imp_right le.hasSort, le.hasTerm⟩
    | term => exact ⟨le.hasSort, Or.imp_right le.hasTerm⟩
    | «def» _ _ access => cases access <;> exact ⟨le.hasSort, Or.imp_right le.hasTerm⟩
    | «axiom» => exact ⟨le.hasSort, le.hasTerm⟩
    | «theorem» _ _ isPublic => cases isPublic <;> exact ⟨le.hasSort, le.hasTerm⟩

theorem CoreDecl.Uses.publish {E : Theory signature} {d e : CoreDecl} (h : d.Uses E) (he : d.publish hide = some e) : e.Uses E := by
  cases d with
  | sort | term | «axiom» => cases he; exact h
  | «def» t d access =>
    cases access with
    | «public» => cases he; exact h
    | abstract => cases he; exact h.1
    | «local» =>
      cases hide with
      | true => cases he
      | false => cases he; exact h
  | «theorem» x A isPublic =>
    cases isPublic with
    | true => cases he; exact h
    | false => cases he

/-- Add a declaration to a valid public part. -/
theorem AllValid.publish {d : CoreDecl} {ds : List CoreDecl} (h : AllValid (publicDecls hide ds)) (new : ¬ HasKey (theoryOf ds) d.key)
    (uses : ∀ e, d.publish hide = some e → e.Uses (theoryOf (publicDecls hide ds))) : AllValid (publicDecls hide (d :: ds)) := by
  unfold publicDecls
  split
  · next e he =>
    exact ⟨fun hk => new ((CoreDecl.publish_le he .empty).2 ▸ hk.mono (publicDecls_le hide ds)), uses e he, h⟩
  · exact h

theorem AllValid.showLocal : {ds : List CoreDecl} → AllValid ds → AllValid (publicDecls false ds)
  | [], _ => trivial
  | _ :: ds, ⟨new, uses, h⟩ => h.showLocal.publish new fun _ he => (uses.mono (le_publicDecls ds)).publish he

theorem AllValid.uses {d e : CoreDecl} {ds : List CoreDecl} (h : AllValid (publicDecls hide (d :: ds))) (he : d.publish hide = some e) :
    e.Uses (theoryOf (publicDecls hide ds)) := by
  rw [publicDecls, he] at h; exact h.2.1

theorem AllValid.tail {d : CoreDecl} {ds : List CoreDecl} (h : AllValid (publicDecls hide (d :: ds))) : AllValid (publicDecls hide ds) := by
  unfold publicDecls at h
  split at h
  · exact h.2.2
  · exact h

/-- The specification with the public declarations of a file. -/
def specOf : (hide : Bool) → (ds : List CoreDecl) → AllValid (publicDecls hide ds) → Spec signature (theoryOf (publicDecls hide ds))
  | _, [], _ => .nil
  | hide, .sort s :: ds, ⟨new, _, h⟩ => (specOf hide ds h).sort s new
  | hide, .term t :: ds, ⟨new, uses, h⟩ => (specOf hide ds h).term t ⟨new, uses⟩
  | hide, .def t d .public :: ds, ⟨new, uses, h⟩ => (specOf hide ds h).def t d ⟨⟨new, uses.1⟩, uses.2⟩
  | hide, .def t _ .abstract :: ds, ⟨new, uses, h⟩ => (specOf hide ds h).abstractDef t ⟨new, uses⟩
  | false, .def t d .local :: ds, ⟨new, uses, h⟩ => (specOf false ds h).def t d ⟨⟨new, uses.1⟩, uses.2⟩
  | true, .def _ _ .local :: ds, h => specOf true ds h
  | hide, .axiom x A :: ds, ⟨new, uses, h⟩ => (specOf hide ds h).axiom x A ⟨new, uses⟩
  | hide, .theorem x A true :: ds, ⟨new, uses, h⟩ => (specOf hide ds h).theorem x A ⟨new, uses⟩
  | hide, .theorem _ _ false :: ds, h => specOf hide ds h

theorem specOf_implements : (hide : Bool) → (ds : List CoreDecl) → AllValid ds → AllProved ds →
    (h : AllValid (publicDecls hide ds)) → Implements (specOf hide ds h) (theoryOf ds)
  | _, [], _, _, _ => .nil
  | hide, .sort _ :: ds, v, p, h => .sort (specOf_implements hide ds v.2.2 p.2 h.2.2) v.1
  | hide, .term _ :: ds, v, p, h => .term (specOf_implements hide ds v.2.2 p.2 h.2.2) v.1
  | hide, .def _ _ .public :: ds, v, p, h => .def (specOf_implements hide ds v.2.2 p.2 h.2.2) v.1
  | hide, .def _ _ .abstract :: ds, v, p, h =>
    .abstractDef (specOf_implements hide ds v.2.2 p.2 h.2.2) ⟨⟨v.1, v.2.1.1⟩, v.2.1.2⟩
  | false, .def _ _ .local :: ds, v, p, h => .def (specOf_implements false ds v.2.2 p.2 h.2.2) v.1
  | true, .def _ _ .local :: ds, v, p, h => .localDef (specOf_implements true ds v.2.2 p.2 h) ⟨⟨v.1, v.2.1.1⟩, v.2.1.2⟩
  | hide, .axiom .. :: ds, v, p, h => .axiom (specOf_implements hide ds v.2.2 p.2 h.2.2) v.1
  | hide, .theorem _ _ true :: ds, v, p, h => .theorem (specOf_implements hide ds v.2.2 p.2 h.2.2) v.1 p.1
  | hide, .theorem _ _ false :: ds, v, p, h => .lemma (specOf_implements hide ds v.2.2 p.2 h) ⟨v.1, v.2.1⟩ p.1

/-! ### Developments -/

/-- The declarations of an environment, which can be looked up by name. -/
structure Development where
  decls : List CoreDecl := []
  /-- This is not a hash map, because the old development is still in use when a declaration is added. -/
  index : TreeMap Key CoreDecl := ∅
  sound : ∀ {k : Key} {d : CoreDecl}, index[k]? = some d → d ∈ decls := by simp
  complete : ∀ {k : Key}, HasKey (theoryOf decls) k → k ∈ index
  /-- This is false after an error that makes the environment inconsistent, such as two imported files that
  declare different things with the same name. -/
  isJustified : Bool := true
  justified : isJustified = true → AllValid decls ∧ AllProved decls := by exact fun _ => ⟨trivial, trivial⟩
  /-- The public declarations do not use local definitions. If this is false, then the specification has the
  local definitions too, because it cannot be read without them. -/
  hideLocal : Bool := true
  closed : isJustified = true → hideLocal = true → AllValid (publicDecls true decls) := by exact fun _ _ => trivial

namespace Development

def empty : Development where
  complete := fun {k} h => match k, h with
    | (true, _), ⟨_, h, _⟩ => h.elim
    | (false, _), .inl ⟨_, h, _⟩ | (false, _), .inr ⟨_, h⟩ => h.elim

instance : EmptyCollection Development := ⟨empty⟩
instance : Inhabited Development := ⟨∅⟩

variable (D : Development)

/-- What can be used in proofs. -/
def theory : Theory signature := theoryOf D.decls

/-- What can be used in the specification. -/
def publicTheory : Theory signature := theoryOf (publicDecls D.hideLocal D.decls)

private theorem public_valid (h : D.isJustified = true) : AllValid (publicDecls D.hideLocal D.decls) := by
  cases hd : D.hideLocal with
  | true => exact D.closed h hd
  | false => exact (D.justified h).1.showLocal

def spec (h : D.isJustified = true) : Spec signature D.publicTheory := specOf D.hideLocal D.decls (D.public_valid h)

/-- Everything that the compiler accepted is a consequence of what the specification says. -/
theorem implements (h : D.isJustified = true) : Implements (D.spec h) D.theory :=
  specOf_implements _ _ (D.justified h).1 (D.justified h).2 _

/-! ### Looking up declarations -/

private theorem le_of_index {D : Development} {k : Key} {d : CoreDecl} (h : D.index[k]? = some d) : (d.addTo .empty).Le D.theory :=
  theoryOf_mem (D.sound h)

def term? (x : Atom) : Option { t : TermDecl // D.theory.hasTerm t } :=
  match h : D.index[Key.decl x]? with
  | some (.term t) => some ⟨t, (le_of_index h).hasTerm (.inl rfl)⟩
  | some (.def t ..) => some ⟨t, (le_of_index h).hasTerm (.inl rfl)⟩
  | _ => none

def def? (x : Atom) : Option ((t : TermDecl) × { d : Core.Def signature t.type // D.theory.hasDef t d }) :=
  match h : D.index[Key.decl x]? with
  | some (.def t d _) => some ⟨t, d, (le_of_index h).hasDef (.inl rfl)⟩
  | _ => none

def thm? (x : Atom) : Option { A : Core.ThmType signature // D.theory.hasThm x A } :=
  match h : D.index[Key.decl x]? with
  | some (.axiom y A) => if e : y = x then some ⟨A, (le_of_index h).hasThm (.inl ⟨e.symm, rfl⟩)⟩ else none
  | some (.theorem y A _) => if e : y = x then some ⟨A, (le_of_index h).hasThm (.inl ⟨e.symm, rfl⟩)⟩ else none
  | _ => none

/-! ### Adding declarations -/

/-- After an error, there is no claim about the declarations. -/
def withoutProof : Development := { D with isJustified := false, justified := nofun, closed := nofun }

/-- A declaration that is valid after a development, unless there was an error. -/
structure Step (d : CoreDecl) where
  isJustified : Bool
  justified : D.isJustified = true → isJustified = true → d.Uses D.theory ∧ d.Proved D.theory
  hideLocal : Bool
  closed : D.isJustified = true → D.hideLocal = true → isJustified = true → hideLocal = true →
    ∀ e, d.publish true = some e → e.Uses (theoryOf (publicDecls true D.decls))

/-- Add a declaration, which is ignored if the name is not new. -/
def add (d : CoreDecl) (step : D.Step d) : Development :=
  if hx : d.key ∈ D.index then D else {
    decls := d :: D.decls
    index := D.index.insert d.key d
    sound := by
      intro x e he
      rw [TreeMap.getElem?_insert] at he
      split at he
      · cases he; exact .head _
      · exact .tail _ (D.sound he)
    complete := by
      intro k hk
      rw [TreeMap.mem_insert]
      exact (CoreDecl.hasKey_addTo hk).elim (fun h => .inl (by simp [h])) fun h => .inr (D.complete h)
    isJustified := D.isJustified && step.isJustified
    justified := by
      intro hj
      simp only [Bool.and_eq_true] at hj
      have ⟨uses, proved⟩ := step.justified hj.1 hj.2
      have ⟨v, p⟩ := D.justified hj.1
      exact ⟨⟨fun h => hx (D.complete h), uses, v⟩, proved, p⟩
    hideLocal := D.hideLocal && step.hideLocal
    closed := by
      intro hj hl
      simp only [Bool.and_eq_true] at hj hl
      exact (D.closed hj.1 hl.1).publish (fun h => hx (D.complete h)) (step.closed hj.1 hl.1 hj.2 hl.2) }

/-! ### Other files -/

/-- A development has everything that is in a list of declarations. -/
private structure Has (ds : List CoreDecl) : Prop where
  all : D.isJustified = true → (theoryOf ds).Le D.theory
  «public» : D.isJustified = true → D.hideLocal = true → (theoryOf (publicDecls true ds)).Le (theoryOf (publicDecls true D.decls))

private theorem has_cons {ds : List CoreDecl} (h : D.Has ds) (hd : D.isJustified = true → d ∈ D.decls) : D.Has (d :: ds) where
  all hj := CoreDecl.addTo_le (h.all hj) (theoryOf_mem (hd hj))
  «public» hj hl := by
    rw [publicDecls_cons]
    split
    · next he => exact CoreDecl.addTo_le (h.public hj hl) (theoryOf_mem (mem_publicDecls he (hd hj)))
    · exact h.public hj hl

private theorem has_add {ds : List CoreDecl} (h : D.Has ds) (step : D.Step d) (hx : d.key ∉ D.index) : (D.add d step).Has (d :: ds) := by
  refine has_cons _ ⟨fun hj => ?_, fun hj hl => ?_⟩ fun _ => ?_
  · simp only [add, hx, dite_false, Bool.and_eq_true] at hj
    simp only [add, hx, dite_false, theory]
    exact (h.all hj.1).trans (d.le_addTo _)
  · simp only [add, hx, dite_false, Bool.and_eq_true] at hj hl
    simp only [add, hx, dite_false]
    refine (h.public hj.1 hl.1).trans ?_
    rw [publicDecls_cons]
    split
    · exact CoreDecl.le_addTo _ _
    · exact ⟨⟨id, id⟩, id, id⟩
  · simp [add, hx]

/-- Add the declarations of another file that `keep` is true for. The proofs can be used again, because
the result has everything that was declared in the other file. -/
def merge (D' : Development) (keep : CoreDecl → Bool) : Development :=
  if D.decls.isEmpty && D'.decls.all keep then D' else
    (go D'.decls (fun h => (D'.justified h).1) (fun h => (D'.justified h).2) D'.closed).1
where
  go : (ds : List CoreDecl) → (D'.isJustified = true → AllValid ds) → (D'.isJustified = true → AllProved ds) →
      (D'.isJustified = true → D'.hideLocal = true → AllValid (publicDecls true ds)) → { D : Development // D.Has ds }
    | [], _, _, _ => ⟨D, fun _ => Theory.empty_le, fun _ _ => Theory.empty_le⟩
    | d :: ds, hv, hp, hc =>
      let ⟨D, has⟩ := go ds (fun h => (hv h).2.2) (fun h => (hp h).2) fun h h' => (hc h h').tail
      let conflict := ⟨D.withoutProof, nofun, nofun⟩
      match hx : D.index[d.key]? with
      | some e => if he : e = d then ⟨D, D.has_cons has fun _ => he ▸ D.sound hx⟩ else conflict
      | none =>
        if keep d then
          let step : D.Step d := {
            isJustified := D'.isJustified
            justified := fun hj hj' =>
              ⟨(hv hj').2.1.mono (has.all hj).toLeTerms, (hp hj').1.mono (has.all hj)⟩
            hideLocal := D'.hideLocal
            closed := fun hj hl hj' hl' _ he => ((hc hj' hl').uses he).mono (has.public hj hl).toLeTerms }
          ⟨D.add d step, D.has_add has step (by simpa using hx)⟩
        else conflict

end Development

/-! ### Checking that everything was declared -/

/-- A way to find the sorts and terms that were declared. This does not have the theory as a parameter,
because Lean only leaves out predicates when it compiles a program: the theory would be computed. -/
structure Lookup (hasSort : SortDecl → Prop) (hasTerm : TermDecl → Prop) where
  sort? : (s : SortDecl) → Option (PLift (hasSort s))
  term? : (t : TermDecl) → Option (PLift (hasTerm t))

/-- Everything that a declaration adds satisfies the predicates. -/
structure CoreDecl.In (hasSort : SortDecl → Prop) (hasTerm : TermDecl → Prop) (d : CoreDecl) : Prop where
  sort : (d.addTo .empty).hasSort s → hasSort s
  term : (d.addTo .empty).hasTerm t → hasTerm t

theorem CoreDecl.In.of_mem {d : CoreDecl} {ds : List CoreDecl} (h : d ∈ ds) : d.In (theoryOf ds).hasSort (theoryOf ds).hasTerm :=
  ⟨(theoryOf_mem h).hasSort, (theoryOf_mem h).hasTerm⟩

namespace Lookup

variable {hasSort : SortDecl → Prop} {hasTerm : TermDecl → Prop}

def ofIndex (find : Key → Option { d : CoreDecl // d.In hasSort hasTerm }) : Lookup hasSort hasTerm where
  sort? s := match find (.sort s.name) with
    | some ⟨.sort s', h⟩ => if e : s' = s then some ⟨h.sort (.inl e.symm)⟩ else none
    | _ => none
  term? t := match find (.decl t.name) with
    | some ⟨.term t', h⟩ => if e : t' = t then some ⟨h.term (.inl e.symm)⟩ else none
    | some ⟨.def t' .., h⟩ => if e : t' = t then some ⟨h.term (.inl e.symm)⟩ else none
    | _ => none

variable (look : Lookup hasSort hasTerm)

/-- Find a proof for each element of a list. -/
def all? {α : Type} {P : α → Prop} (find : (a : α) → Option (PLift (P a))) : (as : List α) → Option (PLift (∀ a ∈ as, P a))
  | [] => some ⟨nofun⟩
  | a :: as => do
    let ⟨h⟩ ← find a
    let ⟨hs⟩ ← all? find as
    return ⟨fun | _, .head _ => h | _, .tail _ m => hs _ m⟩

mutual

def expr? {Γ : Core.Ctx sorts b} {s : SortDecl} : (e : Core.Expr signature Γ s) → Option (PLift (e.Uses hasTerm))
  | .bvar _ | .rvar _ => some ⟨by simp [Core.Expr.Uses]⟩
  | .app t es => do
    let ⟨h⟩ ← look.term? t
    let ⟨hs⟩ ← args? es
    return ⟨by rw [Core.Expr.Uses]; exact ⟨h, hs⟩⟩

def args? {Γ : Core.Ctx sorts b} {k : Nat} {Δ : Core.Ctx sorts k} :
    (es : Core.Args signature Γ Δ) → Option (PLift (es.Uses hasTerm))
  | .nil => some ⟨by simp [Core.Args.Uses]⟩
  | .bound es _ => do
    let ⟨h⟩ ← args? es
    return ⟨by rw [Core.Args.Uses]; exact h⟩
  | .reg es e => do
    let ⟨hs⟩ ← args? es
    let ⟨h⟩ ← expr? e
    return ⟨by rw [Core.Args.Uses]; exact ⟨hs, h⟩⟩

end

def ctx? {k : Nat} : (Δ : Core.Ctx sorts k) → Option (PLift (Δ.Uses hasSort))
  | .nil => some ⟨trivial⟩
  | .bound Δ s => do
    let ⟨hs⟩ ← ctx? Δ
    let ⟨h⟩ ← look.sort? s.sort
    return ⟨hs, h⟩
  | .reg Δ s _ => do
    let ⟨hs⟩ ← ctx? Δ
    let ⟨h⟩ ← look.sort? s
    return ⟨hs, h⟩

def sorts? (ds : List (Core.DummySort sorts)) : Option (PLift (∀ s ∈ ds, hasSort s.sort)) := all? (look.sort? ·.sort) ds

/-- Check that everything in a declaration was declared before. -/
@[inline] def decl? {E : Theory signature} (look : Lookup E.hasSort E.hasTerm) (d : CoreDecl) : Option (PLift (d.Uses E)) :=
  match d with
  | .sort _ => some ⟨trivial⟩
  | .term t => do
    let ⟨args⟩ ← look.ctx? t.type.args
    let ⟨ret⟩ ← look.sort? t.type.ret.sort
    return ⟨args, ret⟩
  | .def t d _ => do
    let ⟨args⟩ ← look.ctx? t.type.args
    let ⟨ret⟩ ← look.sort? t.type.ret.sort
    let ⟨dummies⟩ ← look.sorts? d.dummies
    let ⟨value⟩ ← look.expr? d.value
    return ⟨⟨args, ret⟩, dummies, value⟩
  | .axiom _ A | .theorem _ A _ => do
    let ⟨args⟩ ← look.ctx? A.args
    let ⟨hyps⟩ ← all? (look.expr? ·.expr) A.hyps
    let ⟨concl⟩ ← look.expr? A.concl.expr
    return ⟨args, hyps, concl⟩

end Lookup

namespace Development

variable (D : Development)

def lookup : Lookup D.theory.hasSort D.theory.hasTerm := .ofIndex fun k =>
  match h : D.index[k]? with
  | some d => some ⟨d, .of_mem (D.sound h)⟩
  | none => none

private def publicLookup :
    Lookup (theoryOf (publicDecls true D.decls)).hasSort (theoryOf (publicDecls true D.decls)).hasTerm := .ofIndex fun k =>
  match h : D.index[k]? with
  | some d => match he : d.publish true with
    | some e => some ⟨e, .of_mem (mem_publicDecls he (D.sound h))⟩
    | none => none
  | none => none

/-- Check a declaration, given a proof if it is a theorem, and add it. -/
def check (d : CoreDecl) (proved : d.Proved D.theory) : Development :=
  let uses : Option (PLift (d.Uses D.theory)) := D.lookup.decl? d
  D.add d {
    isJustified := uses.isSome
    justified := fun _ h => ⟨(uses.get h).down, proved⟩
    hideLocal := match d.publish true with
      | some e => (D.publicLookup.decl? e).isSome
      | none => true
    closed := fun _ _ _ hl e he => by
      rw [he] at hl
      exact ((D.publicLookup.decl? e).get hl).down }

end Development

end MM0
