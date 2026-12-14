import Minerva.Order.PartialAssignment
import Minerva.Verification.Helly.Alma.Comparisons
import EpochBasis.RefoundMap

/-! Exact ordered-map validation, with sortedness required only at the semantic boundary. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open Minerva.Order.PartialAssignment (Compatible ExactJoint compatible_iff_exact_joint)
open alma.collab.shared_text
open EpochBasis.Refound (lookupDot Ordered)

namespace Minerva.Verification.Helly.Alma

variable {V W : Type}

abbrev Dot := _root_.minerva.metis.dot.Dot
abbrev BindingMap (V : Type) := alloc.collections.btree.map.BTreeMap Dot V Global
abbrev BindingIter (V : Type) := alloc.collections.btree.map.Iter Dot V
abbrev Validation := core.result.Result Unit CollabDeliveryError

/-- The first conflicting entry determines the existing native refusal. -/
noncomputable def mismatch (project : V → W) (known : List (Dot × V)) (entry : Dot × V) : Bool := by
  classical
  exact (lookupDot entry.1 known).any (fun held => decide (project held ≠ project entry.2))

noncomputable def validateEntries (project : V → W) (fault : Dot → CollabDeliveryError)
    (known incoming : List (Dot × V)) : Validation :=
  match incoming.find? (mismatch project known) with
  | none => .Ok ()
  | some entry => .Err (fault entry.1)

private noncomputable def validationStep (project : V → W) (fault : Dot → CollabDeliveryError)
    (known : List (Dot × V)) (iter : BindingIter V) : ControlFlow (BindingIter V) Validation :=
  match iter.remaining with
  | [] => .done (.Ok ())
  | entry :: rest =>
    if mismatch project known entry then .done (.Err (fault entry.1))
    else .cont { remaining := rest }

private theorem loop_exact (project : V → W) (fault : Dot → CollabDeliveryError)
    (known : List (Dot × V)) (body : BindingIter V → Result (ControlFlow (BindingIter V) Validation))
    (bodyLaw : ∀ iter, body iter = ok (validationStep project fault known iter))
    (iter : BindingIter V) : loop body iter = ok (validateEntries project fault known iter.remaining) := by
  let target := validateEntries project fault known iter.remaining
  have total : loop body iter ⦃ result => result = target ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state : BindingIter V => state.remaining.length)
      (inv := fun state => validateEntries project fault known state.remaining = target)
      (post := fun result => result = target)
    · intro state invariant
      rw [bodyLaw]
      cases state with
      | mk remaining =>
        cases remaining with
        | nil => simpa [validationStep, validateEntries] using invariant
        | cons entry rest =>
          simp only [validationStep]
          split
          · rename_i conflict
            simpa [validateEntries, List.find?, conflict] using invariant
          · rename_i agrees
            simp only [spec_ok]
            exact ⟨by simpa [validateEntries, List.find?, agrees] using invariant, by simp⟩
    · rfl
  obtain ⟨result, execution, same⟩ := spec_imp_exists total
  exact execution.trans (congrArg ok same)

private theorem get_exact (known : BindingMap V) (query : Dot) :
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (alma.core.borrow.Borrow.Blanket Dot) alma.minerva.metis.dot.Dot.Insts.CoreCmpOrd
      alma.minerva.metis.dot.Dot.Insts.CoreCmpOrd known query = ok (lookupDot query known.entries) := by
  change VersionVector.CollectionModel.lookup (_root_.minerva.core.borrow.Borrow.Blanket Dot)
    _root_.minerva.metis.dot.Dot.Insts.CoreCmpOrd query known.entries = _
  exact EpochBasis.Refound.lookup_exact query known.entries

def glyphFault (dot : Dot) : CollabDeliveryError := .ConflictingGlyph dot.station dot.counter.val

private theorem glyph_body (known : BindingMap Char) (iter : BindingIter Char) :
    validate_glyph_maps_loop.body known iter = ok (validationStep id glyphFault known.entries iter) := by
  classical
  cases iter with
  | mk remaining =>
    cases remaining with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨identity, glyph⟩
      simp only [validate_glyph_maps_loop.body,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_tc_ok]
      simp only [get_exact, bind_tc_ok]
      cases found : lookupDot identity known.entries <;>
        simp [alma.core.option.Option.is_some_and,
          glyph_comparison, validationStep, mismatch, found, glyphFault,
          conflicting_glyph, alma.minerva.metis.dot.Dot.impl.station,
          alma.minerva.metis.dot.Dot.impl.counter, core.num.nonzero.NonZero.get]
      split <;> rfl

theorem glyph_validation (known incoming : BindingMap Char) :
    validate_glyph_maps known incoming = ok (validateEntries id glyphFault known.entries incoming.entries) := by
  change loop (validate_glyph_maps_loop.body known) { remaining := incoming.entries } = _
  exact loop_exact id glyphFault known.entries _ (glyph_body known) _

def cursorFault (dot : Dot) : CollabDeliveryError := .ConflictingCursorBinding dot.station dot.counter.val

private theorem cursor_body (known : BindingMap (Std.Array Std.U8 32#usize)) (iter : BindingIter (Std.Array Std.U8 32#usize)) :
    validate_cursor_binding_maps_loop.body known iter = ok (validationStep id cursorFault known.entries iter) := by
  classical
  cases iter with
  | mk remaining =>
    cases remaining with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨identity, glyph⟩
      simp only [validate_cursor_binding_maps_loop.body,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_tc_ok]
      simp only [get_exact, bind_tc_ok]
      cases found : lookupDot identity known.entries <;>
        simp [alma.core.option.Option.is_some_and,
          cursor_comparison, validationStep, mismatch, found, cursorFault,
          conflicting_cursor_binding, alma.minerva.metis.dot.Dot.impl.station,
          alma.minerva.metis.dot.Dot.impl.counter, core.num.nonzero.NonZero.get]
      split <;> rfl

theorem cursor_validation (known incoming : BindingMap (Std.Array Std.U8 32#usize)) :
    validate_cursor_binding_maps known incoming = ok (validateEntries id cursorFault known.entries incoming.entries) := by
  change loop (validate_cursor_binding_maps_loop.body known) { remaining := incoming.entries } = _
  exact loop_exact id cursorFault known.entries _ (cursor_body known) _


/-- The document predicate intentionally ignores the optional glyph commitment. -/
def documentValue (binding : DocumentBinding) := (binding.kind, binding.digest)

def documentFault (dot : Dot) : CollabDeliveryError := .ConflictingDocumentBinding dot.station dot.counter.val

private theorem document_body (known : BindingMap DocumentBinding) (iter : BindingIter DocumentBinding) :
    validate_document_binding_maps_loop.body known iter = ok (validationStep documentValue documentFault known.entries iter) := by
  classical
  cases iter with
  | mk remaining =>
    cases remaining with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨identity, glyph⟩
      simp only [validate_document_binding_maps_loop.body,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
        bind_tc_ok]
      simp only [get_exact, bind_tc_ok]
      cases found : lookupDot identity known.entries <;>
        simp [alma.core.option.Option.is_some_and,
          document_comparison, DocumentAgrees, documentValue, validationStep, mismatch, found, documentFault,
          conflicting_document_binding, alma.minerva.metis.dot.Dot.impl.station,
          alma.minerva.metis.dot.Dot.impl.counter, core.num.nonzero.NonZero.get]
      split <;> rfl

theorem document_validation (known incoming : BindingMap DocumentBinding) :
    validate_document_binding_maps known incoming = ok (validateEntries documentValue documentFault known.entries incoming.entries) := by
  change loop (validate_document_binding_maps_loop.body known) { remaining := incoming.entries } = _
  exact loop_exact documentValue documentFault known.entries _ (document_body known) _

private theorem mismatch_false (project : V → W) (known : List (Dot × V)) (entry : Dot × V) :
    mismatch project known entry = false ↔
      ∀ held, lookupDot entry.1 known = some held → project held = project entry.2 := by
  classical
  cases found : lookupDot entry.1 known <;> simp [mismatch, found]

theorem validation_ok_iff (project : V → W) (fault : Dot → CollabDeliveryError)
    (known incoming : List (Dot × V)) :
    validateEntries project fault known incoming = .Ok () ↔
      ∀ entry ∈ incoming, ∀ held,
        lookupDot entry.1 known = some held → project held = project entry.2 := by
  have noConflict : validateEntries project fault known incoming = .Ok () ↔
      incoming.find? (mismatch project known) = none := by
    unfold validateEntries
    cases incoming.find? (mismatch project known) <;> simp
  rw [noConflict, List.find?_eq_none]
  exact forall_congr' (fun entry => forall_congr' (fun _ => by simpa using mismatch_false project known entry))

/-- The map's modeled assignment observes only values admitted by the comparison. -/
def assignment (project : V → W) (entries : List (Dot × V)) (key : Dot) : Option W :=
  (lookupDot key entries).map project

theorem assignment_binding_iff (project : V → W) (entries : List (Dot × V))
    (ordered : Ordered entries) (key : Dot) (value : W) :
    assignment project entries key = some value ↔
      ∃ held, (key, held) ∈ entries ∧ project held = value := by
  simp only [assignment, Option.map_eq_some_iff, ordered.lookup_iff]

def bindingFamily (project : V → W) (known incoming : List (Dot × V)) : Bool → Dot → Option W
  | false => assignment project known
  | true => assignment project incoming

theorem validation_compatible_iff (project : V → W) (fault : Dot → CollabDeliveryError)
    (known incoming : List (Dot × V)) (ordered : Ordered incoming) :
    validateEntries project fault known incoming = .Ok () ↔
      Compatible (bindingFamily project known incoming) := by
  rw [validation_ok_iff]
  constructor
  · intro agrees i j key a b ha hb
    cases i <;> cases j
    · exact Option.some.inj (ha.symm.trans hb)
    · obtain ⟨held, found, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨added, present, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact agrees (key, added) (EpochBasis.Refound.lookupDot_mem present) held found
    · obtain ⟨added, present, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨held, found, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact (agrees (key, added) (EpochBasis.Refound.lookupDot_mem present) held found).symm
    · exact Option.some.inj (ha.symm.trans hb)
  · intro compatible entry member held found
    exact compatible false true entry.1 (project held) (project entry.2)
      (by simp [bindingFamily, assignment, found])
      (by simp [bindingFamily, assignment, (ordered.lookup_iff entry.1 entry.2).mpr member])

theorem validation_exact_joint_iff (project : V → W) (fault : Dot → CollabDeliveryError)
    (known incoming : List (Dot × V)) (ordered : Ordered incoming) :
    validateEntries project fault known incoming = .Ok () ↔
      ∃ joint, ExactJoint (bindingFamily project known incoming) joint :=
  (validation_compatible_iff project fault known incoming ordered).trans
    (compatible_iff_exact_joint _)

/-- Ordered lookup represents every stored binding, rather than only its searchable prefix. -/
theorem validation_overlap_iff (project : V → W) (fault : Dot → CollabDeliveryError)
    (known incoming : List (Dot × V)) (ordered : Ordered known) :
    validateEntries project fault known incoming = .Ok () ↔
      ∀ key held added, (key, held) ∈ known → (key, added) ∈ incoming →
        project held = project added := by
  rw [validation_ok_iff]
  constructor
  · intro agrees key held added present member
    exact agrees (key, added) member held ((ordered.lookup_iff key held).mpr present)
  · intro agrees entry member held found
    exact agrees entry.1 held entry.2 (EpochBasis.Refound.lookupDot_mem found) member

theorem inventory_validation (known incoming : Inventory) :
    validate_binding_inventories known incoming = ok
      (match validateEntries documentValue documentFault known.1.entries incoming.1.entries with
       | .Ok _ => validateEntries id cursorFault known.2.entries incoming.2.entries
       | .Err error => .Err error) := by
  rw [inventory_chronology, document_validation]
  simp only [bind_tc_ok]
  cases validateEntries documentValue documentFault known.1.entries incoming.1.entries with
  | Ok _ => exact cursor_validation known.2 incoming.2
  | Err _ => rfl

theorem glyph_validation_joint_iff (known incoming : BindingMap Char)
    (ordered : Ordered incoming.entries) :
    validate_glyph_maps known incoming = ok (.Ok ()) ↔
      ∃ joint, ExactJoint (bindingFamily id known.entries incoming.entries) joint := by
  rw [glyph_validation, Result.ok.injEq]
  exact validation_exact_joint_iff id glyphFault known.entries incoming.entries ordered

/-- Document and cursor domains have independent witnesses; document refusal takes precedence. -/
theorem inventory_validation_joint_iff (known incoming : Inventory)
    (documents : Ordered incoming.1.entries) (cursors : Ordered incoming.2.entries) :
    validate_binding_inventories known incoming = ok (.Ok ()) ↔
      (∃ joint, ExactJoint
        (bindingFamily documentValue known.1.entries incoming.1.entries) joint) ∧
      (∃ joint, ExactJoint (bindingFamily id known.2.entries incoming.2.entries) joint) := by
  rw [inventory_validation, Result.ok.injEq,
    ← validation_exact_joint_iff documentValue documentFault _ _ documents,
    ← validation_exact_joint_iff id cursorFault _ _ cursors]
  cases validateEntries documentValue documentFault known.1.entries incoming.1.entries <;> simp

/-- Arbitrary extracted map records need not satisfy the native uniqueness invariant. -/
theorem duplicate_incoming_not_joint (key : Dot) :
    validateEntries id glyphFault [] [(key, 'a'), (key, 'b')] = .Ok () ∧
      ¬ ∃ joint : Dot → Option Char,
        ∀ entry ∈ [(key, 'a'), (key, 'b')], joint entry.1 = some entry.2 := by
  constructor
  · simp [validateEntries, List.find?, mismatch, lookupDot]
  · rintro ⟨joint, preserves⟩
    have first := preserves (key, 'a') (by simp)
    have second := preserves (key, 'b') (by simp)
    have impossible := Option.some.inj (first.symm.trans second)
    exact (by decide : ('a' : Char) ≠ 'b') impossible

end Minerva.Verification.Helly.Alma

/-- info: 'Minerva.Verification.Helly.Alma.glyph_validation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.glyph_validation

/-- info: 'Minerva.Verification.Helly.Alma.cursor_validation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.cursor_validation

/-- info: 'Minerva.Verification.Helly.Alma.document_validation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.document_validation

/-- info: 'Minerva.Verification.Helly.Alma.inventory_validation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.inventory_validation

/-- info: 'Minerva.Verification.Helly.Alma.validation_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.validation_ok_iff

/-- info: 'Minerva.Verification.Helly.Alma.assignment_binding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.assignment_binding_iff

/-- info: 'Minerva.Verification.Helly.Alma.validation_overlap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.validation_overlap_iff

/-- info: 'Minerva.Verification.Helly.Alma.validation_compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.validation_compatible_iff

/-- info: 'Minerva.Verification.Helly.Alma.validation_exact_joint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.validation_exact_joint_iff

/-- info: 'Minerva.Verification.Helly.Alma.glyph_validation_joint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.glyph_validation_joint_iff

/-- info: 'Minerva.Verification.Helly.Alma.inventory_validation_joint_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.inventory_validation_joint_iff

/-- info: 'Minerva.Verification.Helly.Alma.duplicate_incoming_not_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.duplicate_incoming_not_joint
