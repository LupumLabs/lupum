import Minerva.Process.Lexical.Basic
import Vav.TelescopeView

/-!
# Named lookup into validated capture views

A name inventory is aligned with the fields of each existing telescope view.
Resolution retains nearest-scope and first-declaration semantics, and produces
an in-range field address. The layout is supplied explicitly; these laws do not
certify a source elaborator, encode channels, or equate capture slots with
resource identities.
-/

namespace Minerva.Verification.LexicalCapture

open Aeneas Aeneas.Std Result vav_core
open Minerva.Process

structure NamedView (Name : Type) where
  view : telescope.substitution.View
  valid : Vav.TelescopeView.Valid view
  names : List Name
  count : names.length = view.context.fields.val.length

variable {Name : Type} [DecidableEq Name] {size : Nat}

abbrev Address (scopes : Fin size → NamedView Name) :=
  (scope : Fin size) × Fin (scopes scope).view.context.fields.val.length

def coordinate {scopes : Fin size → NamedView Name} (address : Address scopes) : Fin size × Nat :=
  (address.1, address.2.val)

theorem resolved_bound (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start target : Fin size) (index : Nat)
    (found : Lexical.resolve forest (fun s => Lexical.lookup (scopes s).names needle) start =
      some (target, index)) : index < (scopes target).view.context.fields.val.length := by
  have hit := (Lexical.resolved_origin found).2
  obtain ⟨inside, _, _⟩ := (Lexical.lookup_first (scopes target).names needle index).mp hit
  simpa only [(scopes target).count] using inside

def resolve (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start : Fin size) : Option (Address scopes) :=
  match found : Lexical.resolve forest (fun s => Lexical.lookup (scopes s).names needle) start with
  | none => none
  | some (target, index) => some ⟨target, index, resolved_bound forest scopes needle start target index found⟩

theorem resolve_exact (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start : Fin size) :
    (resolve forest scopes needle start).map coordinate =
      Lexical.resolve forest (fun s => Lexical.lookup (scopes s).names needle) start := by
  unfold resolve
  split <;> simp_all [coordinate]

theorem resolve_none_iff (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start : Fin size) :
    resolve forest scopes needle start = none ↔
      Lexical.resolve forest (fun s => Lexical.lookup (scopes s).names needle) start = none := by
  rw [← resolve_exact]
  simp

theorem resolved_origin {forest : Lexical.Forest size} {scopes : Fin size → NamedView Name}
    {needle : Name} {start : Fin size} {address : Address scopes}
    (found : resolve forest scopes needle start = some address) :
    Lexical.Ancestor forest start address.1 ∧
      Lexical.lookup (scopes address.1).names needle = some address.2.val := by
  have raw := resolve_exact forest scopes needle start
  rw [found] at raw
  exact Lexical.resolved_origin raw.symm

def position {scopes : Fin size → NamedView Name} (address : Address scopes) : Usize :=
  Usize.ofNatCore address.2.val (by have := (scopes address.1).view.context.fields.property; scalar_tac)

def read {scopes : Fin size → NamedView Name} (address : Address scopes) : Result (Option telescope.Value) :=
  telescope.substitution.View.get (scopes address.1).view (position address)

def readName (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start : Fin size) : Result (Option telescope.Value) :=
  match resolve forest scopes needle start with
  | none => ok none
  | some address => read address

omit [DecidableEq Name] in
theorem read_exact {scopes : Fin size → NamedView Name} (address : Address scopes) :
    read address = ok ((Vav.TelescopeView.values (scopes address.1).view
      (scopes address.1).valid).val[address.2.val]?) := by
  exact Vav.TelescopeView.get_spec _ _ _

omit [DecidableEq Name] in
theorem read_present {scopes : Fin size → NamedView Name} (address : Address scopes) :
    ∃ value, read address = ok (some value) ∧
      (Vav.TelescopeView.values (scopes address.1).view (scopes address.1).valid).val[address.2.val]? =
        some value := by
  have count := (Vav.TelescopeView.reconstruction (scopes address.1).view (scopes address.1).valid).2.1
  have inside : address.2.val <
      (Vav.TelescopeView.values (scopes address.1).view (scopes address.1).valid).val.length := by
    rw [count]
    exact address.2.isLt
  rw [read_exact]
  exact ⟨_, by rw [List.getElem?_eq_getElem inside], List.getElem?_eq_getElem inside⟩

theorem readName_resolved {forest : Lexical.Forest size} {scopes : Fin size → NamedView Name}
    {needle : Name} {start : Fin size} {address : Address scopes}
    (found : resolve forest scopes needle start = some address) :
    ∃ value, readName forest scopes needle start = ok (some value) ∧
      (Vav.TelescopeView.values (scopes address.1).view (scopes address.1).valid).val[address.2.val]? =
        some value := by
  simpa only [readName, found] using read_present address

theorem readName_missing_iff (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start : Fin size) :
    readName forest scopes needle start = ok none ↔ resolve forest scopes needle start = none := by
  cases found : resolve forest scopes needle start with
  | none => simp [readName, found]
  | some address =>
    obtain ⟨value, returned, _⟩ := read_present address
    simp [readName, found, returned]

theorem readName_exact (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (needle : Name) (start : Fin size) :
    readName forest scopes needle start = ok
      ((Lexical.resolve forest (fun s => Lexical.lookup (scopes s).names needle) start).bind
        (fun address => (Vav.TelescopeView.values (scopes address.1).view
          (scopes address.1).valid).val[address.2]?)) := by
  have raw := resolve_exact forest scopes needle start
  cases found : resolve forest scopes needle start with
  | none =>
    rw [found] at raw
    rw [← raw]
    simp only [readName, found, Option.map_none, Option.bind_none]
  | some address =>
    rw [found] at raw
    rw [← raw]
    simpa only [readName, found, Option.map_some, Option.bind_some, coordinate] using read_exact address

def parameter {scopes : Fin size → NamedView Name} (address : Address scopes) :
    telescope.substitution.Term := .Parameter (position address)

omit [DecidableEq Name] in
theorem parameter_infer {scopes : Fin size → NamedView Name} (address : Address scopes) :
    Vav.TelescopeSubstitution.Model.infer (scopes address.1).view.context.fields.val (parameter address) =
      some (Vav.TelescopeSubstitution.Model.fieldType
        (scopes address.1).view.context.fields.val[address.2.val]) := by
  simp [parameter, position, Vav.TelescopeSubstitution.Model.infer]

omit [DecidableEq Name] in
theorem read_parameter {scopes : Fin size → NamedView Name} (address : Address scopes) :
    read address = ok (Vav.TelescopeSubstitution.Model.evaluate
      (Vav.TelescopeView.values (scopes address.1).view (scopes address.1).valid).val
      (parameter address)) := by
  rw [read_exact]
  rfl

omit [DecidableEq Name] in
theorem read_decode {scopes : Fin size → NamedView Name} (address : Address scopes)
    (value : telescope.Value) (actual : read address = ok (some value)) :
    (Vav.TelescopeView.decode (scopes address.1).view (scopes address.1).valid).val[address.2.val]? =
      some (Vav.Telescope.decodeValue value) := by
  rw [read_exact] at actual
  have selected := Result.ok.inj actual
  rw [Vav.TelescopeView.decode_evaluation _ (scopes address.1).valid _
    (Vav.TelescopeView.evaluation _ (scopes address.1).valid)]
  simp only [List.getElem?_map, selected, Option.map_some]

omit [DecidableEq Name] in
theorem read_field_valid {scopes : Fin size → NamedView Name} (address : Address scopes) :
    Vav.Telescope.DatumValid (scopes address.1).view.context.fields.val[address.2.val]
      (Vav.TelescopeView.decode (scopes address.1).view (scopes address.1).valid).val address.2.val := by
  exact (Vav.TelescopeView.decode (scopes address.1).view (scopes address.1).valid).property.2.2
    (position address) address.2.isLt

omit [DecidableEq Name] in
theorem read_vector_header {scopes : Fin size → NamedView Name} (address : Address scopes)
    (length : Usize) (entries : alloc.vec.Vec Bool)
    (field : (scopes address.1).view.context.fields.val[address.2.val] = .Vector length)
    (actual : read address = ok (some (.Vector entries))) :
    (Vav.TelescopeView.decode (scopes address.1).view (scopes address.1).valid).val[length.val]? =
      some (.length entries.val.length) := by
  have valid := read_field_valid address
  have selected := read_decode address (.Vector entries) actual
  simpa only [Vav.Telescope.DatumValid, field, selected, Vav.Telescope.decodeValue] using valid

def NamedView.rename {Other : Type} (rename : Name → Other) (scope : NamedView Name) : NamedView Other :=
  { scope with names := scope.names.map rename, count := by simp [scope.count] }

omit [DecidableEq Name] in
theorem coordinate_injective (scopes : Fin size → NamedView Name) :
    Function.Injective (coordinate (scopes := scopes)) := by
  intro left right same
  obtain ⟨leftScope, leftIndex⟩ := left
  obtain ⟨rightScope, rightIndex⟩ := right
  have sameScope := congrArg Prod.fst same
  cases sameScope
  have sameIndex := Fin.ext (congrArg Prod.snd same)
  cases sameIndex
  rfl

theorem resolve_rename {Other : Type} [DecidableEq Other]
    (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (rename : Name → Other) (injective : Function.Injective rename) (needle : Name) (start : Fin size) :
    (resolve forest (fun scope => (scopes scope).rename rename) (rename needle) start).map coordinate =
      (resolve forest scopes needle start).map coordinate := by
  rw [resolve_exact, resolve_exact]
  exact Lexical.resolve_rename forest (fun s => (scopes s).names) needle rename injective start

theorem readName_rename {Other : Type} [DecidableEq Other]
    (forest : Lexical.Forest size) (scopes : Fin size → NamedView Name)
    (rename : Name → Other) (injective : Function.Injective rename) (needle : Name) (start : Fin size) :
    readName forest (fun scope => (scopes scope).rename rename) (rename needle) start =
      readName forest scopes needle start := by
  rw [readName_exact, readName_exact]
  simp only [NamedView.rename]
  rw [Lexical.resolve_rename forest (fun s => (scopes s).names) needle rename injective start]

end Minerva.Verification.LexicalCapture

/-- info: 'Minerva.Verification.LexicalCapture.resolved_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.resolved_bound
/-- info: 'Minerva.Verification.LexicalCapture.resolve_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.resolve_exact
/-- info: 'Minerva.Verification.LexicalCapture.resolve_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.resolve_none_iff
/-- info: 'Minerva.Verification.LexicalCapture.resolved_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.resolved_origin
/-- info: 'Minerva.Verification.LexicalCapture.read_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.read_exact
/-- info: 'Minerva.Verification.LexicalCapture.read_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.read_present
/-- info: 'Minerva.Verification.LexicalCapture.readName_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.readName_resolved
/-- info: 'Minerva.Verification.LexicalCapture.readName_missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.readName_missing_iff
/-- info: 'Minerva.Verification.LexicalCapture.readName_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.readName_exact
/-- info: 'Minerva.Verification.LexicalCapture.parameter_infer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.parameter_infer
/-- info: 'Minerva.Verification.LexicalCapture.read_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.read_parameter
/-- info: 'Minerva.Verification.LexicalCapture.read_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.read_decode
/-- info: 'Minerva.Verification.LexicalCapture.read_field_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.read_field_valid
/-- info: 'Minerva.Verification.LexicalCapture.read_vector_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.read_vector_header
/-- info: 'Minerva.Verification.LexicalCapture.coordinate_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.coordinate_injective
/-- info: 'Minerva.Verification.LexicalCapture.resolve_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.resolve_rename
/-- info: 'Minerva.Verification.LexicalCapture.readName_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LexicalCapture.readName_rename
