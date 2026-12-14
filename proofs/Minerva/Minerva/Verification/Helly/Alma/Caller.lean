import Minerva.Verification.Helly.Alma.Validation
import Minerva.Verification.Helly.Alma.Basis

/-! Chronology of the concrete caller, parameterized only by unresolved inventory construction. -/

open Aeneas Aeneas.Std Result ControlFlow
open alma
open alma.collab.shared_text
open alma.minerva.metis.attest.Cut.Insts (CoreCmpPartialEqCut)
open alma.collab.DocumentLineage.Insts (CoreCmpPartialEqDocumentLineage)

namespace Minerva.Verification.Helly.Alma.Caller

abbrev Admission (A : Type) := Result (core.result.Result A CollabDeliveryError)
abbrev Inventories := TextDelta → CursorDelta → Admission Minerva.Verification.Helly.Alma.Inventory

/-- Native try sequencing retains both layers of failure and outer divergence. -/
def thenAdmission (stage : Admission A) (next : A → Admission B) : Admission B := do
  let result ← stage
  match result with
  | .Ok value => next value
  | .Err error => ok (.Err error)

def guard (different : Result Bool) (error : CollabDeliveryError) : Admission Unit := do
  let mismatch ← different
  if mismatch then ok (.Err error) else ok (.Ok ())

def specification (inventories : Inventories) (self other : CollabDelta) : Admission Unit :=
  thenAdmission (guard (ok (self.generation != other.generation))
    (.Generation self.generation other.generation)) fun _ =>
  thenAdmission (guard (core.cmp.PartialEq.ne.trait_default
    CoreCmpPartialEqCut self.basis other.basis)
    (.EpochBasis self.generation)) fun _ =>
  thenAdmission (guard (core.cmp.PartialEq.ne.trait_default
    CoreCmpPartialEqDocumentLineage self.lineage other.lineage)
    (.Lineage self.generation)) fun _ =>
  thenAdmission (validate_glyph_maps self.text.glyphs other.text.glyphs) fun _ =>
  thenAdmission (inventories self.text self.cursors) fun known =>
  thenAdmission (inventories other.text other.cursors) fun incoming =>
  validate_binding_inventories known incoming

theorem correspondence (inventories : Inventories) (self other : CollabDelta) :
    CollabDelta.validate_compatible_with inventories self other =
      specification inventories self other := by
  simp only [CollabDelta.validate_compatible_with, specification, guard, thenAdmission, bind_tc_ok]
  split
  · rfl
  · generalize core.cmp.PartialEq.ne.trait_default
      CoreCmpPartialEqCut self.basis other.basis = basis
    cases basis with
    | fail error => rfl
    | div => rfl
    | ok different =>
      cases different
      · generalize core.cmp.PartialEq.ne.trait_default
          CoreCmpPartialEqDocumentLineage self.lineage other.lineage = lineage
        cases lineage with
        | fail error => rfl
        | div => rfl
        | ok different =>
          cases different
          · generalize validate_glyph_maps self.text.glyphs other.text.glyphs = glyphs
            cases glyphs with
            | fail error => rfl
            | div => rfl
            | ok result =>
              cases result with
              | Err error => rfl
              | Ok _ =>
                generalize inventories self.text self.cursors = known
                cases known with
                | fail error => rfl
                | div => rfl
                | ok result =>
                  cases result with
                  | Err error => rfl
                  | Ok _ =>
                    generalize inventories other.text other.cursors = incoming
                    cases incoming with
                    | fail error => rfl
                    | div => rfl
                    | ok result => cases result <;> rfl
          · rfl
      · rfl

local instance : DecidableEq (Std.Array Std.U8 32#usize) := by
  unfold Std.Array
  infer_instance

theorem lineage_comparison (self other : Std.Array Std.U8 32#usize) :
    core.cmp.PartialEq.ne.trait_default CoreCmpPartialEqDocumentLineage self other =
      ok (decide (self ≠ other)) := by
  have laws : Minerva.Verification.Helly.EqualityLaws core.cmp.EqU8 := by
    constructor <;> intros <;> rfl
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    CoreCmpPartialEqDocumentLineage.eq,
    Minerva.Verification.Helly.array_eq core.cmp.EqU8 laws]

theorem scope_pass (inventories : Inventories) (self other : CollabDelta)
    (generation : self.generation = other.generation)
    (basis : self.basis = other.basis)
    (lineage : self.lineage = other.lineage) :
    CollabDelta.validate_compatible_with inventories self other =
      thenAdmission (validate_glyph_maps self.text.glyphs other.text.glyphs) fun _ =>
      thenAdmission (inventories self.text self.cursors) fun known =>
      thenAdmission (inventories other.text other.cursors) fun incoming =>
      validate_binding_inventories known incoming := by
  rw [correspondence]
  simp [specification, guard, thenAdmission, generation, Basis.inequality, basis,
    lineage_comparison, lineage]

/-- Canonical causal-coordinate agreement discharges the actual basis gate. -/
theorem scope_pass_of_denotation (inventories : Inventories) (self other : CollabDelta)
    (generation : self.generation = other.generation)
    (selfCanonical : VersionVector.Wire.EncoderWellFormed self.basis)
    (otherCanonical : VersionVector.Wire.EncoderWellFormed other.basis)
    (basis : ∀ query, VersionVector.denoteNat self.basis.counters.entries query =
      VersionVector.denoteNat other.basis.counters.entries query)
    (lineage : self.lineage = other.lineage) :
    CollabDelta.validate_compatible_with inventories self other =
      thenAdmission (validate_glyph_maps self.text.glyphs other.text.glyphs) fun _ =>
      thenAdmission (inventories self.text self.cursors) fun known =>
      thenAdmission (inventories other.text other.cursors) fun incoming =>
      validate_binding_inventories known incoming := by
  apply scope_pass inventories self other generation _ lineage
  exact (Basis.equal_iff _ _).mp
    ((Basis.denotation_iff _ _ selfCanonical otherCanonical).mpr basis)

/-- Formation must supply these actual returns and ordered representations. -/
theorem successful_inventories_joint_iff (inventories : Inventories) (self other : CollabDelta)
    (generation : self.generation = other.generation)
    (basis : self.basis = other.basis)
    (lineage : self.lineage = other.lineage)
    (known incoming : Minerva.Verification.Helly.Alma.Inventory)
    (knownReturn : inventories self.text self.cursors = ok (.Ok known))
    (incomingReturn : inventories other.text other.cursors = ok (.Ok incoming))
    (glyphOrder : EpochBasis.Refound.Ordered other.text.glyphs.entries)
    (documentOrder : EpochBasis.Refound.Ordered incoming.1.entries)
    (cursorOrder : EpochBasis.Refound.Ordered incoming.2.entries) :
    CollabDelta.validate_compatible_with inventories self other = ok (.Ok ()) ↔
      (∃ joint, Minerva.Order.PartialAssignment.ExactJoint
        (Minerva.Verification.Helly.Alma.bindingFamily id self.text.glyphs.entries other.text.glyphs.entries) joint) ∧
      (∃ joint, Minerva.Order.PartialAssignment.ExactJoint
        (Minerva.Verification.Helly.Alma.bindingFamily Minerva.Verification.Helly.Alma.documentValue known.1.entries incoming.1.entries) joint) ∧
      (∃ joint, Minerva.Order.PartialAssignment.ExactJoint
        (Minerva.Verification.Helly.Alma.bindingFamily id known.2.entries incoming.2.entries) joint) := by
  rw [← Minerva.Verification.Helly.Alma.glyph_validation_joint_iff _ _ glyphOrder,
    ← Minerva.Verification.Helly.Alma.inventory_validation_joint_iff _ _ documentOrder cursorOrder]
  rw [scope_pass inventories self other generation basis lineage]
  simp only [Minerva.Verification.Helly.Alma.glyph_validation]
  cases Minerva.Verification.Helly.Alma.validateEntries id Minerva.Verification.Helly.Alma.glyphFault
      self.text.glyphs.entries other.text.glyphs.entries with
  | Err error => simp [thenAdmission]
  | Ok value => cases value; simp [thenAdmission, knownReturn, incomingReturn]

/-- Earlier refusal wins even when inventory construction would diverge. -/
theorem generation_refusal (inventories : Inventories) (self other : CollabDelta)
    (different : self.generation ≠ other.generation) :
    CollabDelta.validate_compatible_with inventories self other =
      ok (.Err (.Generation self.generation other.generation)) := by
  simp [CollabDelta.validate_compatible_with, different]

/-- A known-inventory refusal precedes any incoming-inventory outcome. -/
theorem known_inventory_refusal (inventories : Inventories) (self other : CollabDelta)
    (generation : self.generation = other.generation)
    (basis : self.basis = other.basis)
    (lineage : self.lineage = other.lineage)
    (glyphs : validate_glyph_maps self.text.glyphs other.text.glyphs = ok (.Ok ()))
    (error : CollabDeliveryError)
    (known : inventories self.text self.cursors = ok (.Err error)) :
    CollabDelta.validate_compatible_with inventories self other = ok (.Err error) := by
  rw [scope_pass inventories self other generation basis lineage]
  simp [thenAdmission, glyphs, known]

end Minerva.Verification.Helly.Alma.Caller

/-- info: 'Minerva.Verification.Helly.Alma.Caller.lineage_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.lineage_comparison

/-- info: 'Minerva.Verification.Helly.Alma.Caller.correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.correspondence
/-- info: 'Minerva.Verification.Helly.Alma.Caller.scope_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.scope_pass
/-- info: 'Minerva.Verification.Helly.Alma.Caller.scope_pass_of_denotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.scope_pass_of_denotation
/-- info: 'Minerva.Verification.Helly.Alma.Caller.successful_inventories_joint_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.successful_inventories_joint_iff
/-- info: 'Minerva.Verification.Helly.Alma.Caller.generation_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.generation_refusal
/-- info: 'Minerva.Verification.Helly.Alma.Caller.known_inventory_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Caller.known_inventory_refusal
