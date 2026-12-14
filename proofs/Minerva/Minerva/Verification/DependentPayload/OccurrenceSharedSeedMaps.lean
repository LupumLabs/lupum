import DependentPayload.Types
import DependentPayload.OccurrenceShared.Types

/-! The canonical shared model includes a fresh extraction of the native source.
These exhaustive maps retain every collection cell, selected value and whole
advancement. The two generated native carrier families are not identified. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps

open Aeneas Aeneas.Std

def input : dependent_occurrence_shared.seed_adapter.collection.OccSharedInput →
    dependent_payload.collection.Input
  | .Zero => .Zero
  | .One => .One
  | .Two => .Two

def trit : dependent_occurrence_shared.seed_adapter.collection.OccSharedTrit →
    dependent_payload.collection.Trit
  | .Zero => .Zero
  | .One => .One
  | .Two => .Two

def payload : dependent_occurrence_shared.seed_adapter.collection.OccSharedPayload →
    dependent_payload.collection.Payload
  | .Zero => .Zero
  | .One bit => .One bit
  | .Two value => .Two (trit value)

def collection (raw : dependent_occurrence_shared.seed_adapter.collection.Collection) :
    dependent_payload.collection.Collection :=
  ⟨input raw.input, ⟨raw.values.val.map payload, by simpa using raw.values.property⟩⟩

def quart : dependent_occurrence_shared.seed_adapter.continuation.OccSharedQuart →
    dependent_payload.continuation.Quart
  | .Zero => .Zero
  | .One => .One
  | .Two => .Two
  | .Three => .Three

def advanced : dependent_occurrence_shared.seed_adapter.continuation.OccSharedAdvanced →
    dependent_payload.continuation.Advanced
  | .Zero bit => .Zero bit
  | .One value => .One (trit value)
  | .Two value => .Two (quart value)

def completion (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion) :
    dependent_payload.continuation.Completion :=
  ⟨collection raw.collected, payload raw.selected, advanced raw.advanced⟩

def inputBack : dependent_payload.collection.Input →
    dependent_occurrence_shared.seed_adapter.collection.OccSharedInput
  | .Zero => .Zero
  | .One => .One
  | .Two => .Two

def tritBack : dependent_payload.collection.Trit →
    dependent_occurrence_shared.seed_adapter.collection.OccSharedTrit
  | .Zero => .Zero
  | .One => .One
  | .Two => .Two

def payloadBack : dependent_payload.collection.Payload →
    dependent_occurrence_shared.seed_adapter.collection.OccSharedPayload
  | .Zero => .Zero
  | .One bit => .One bit
  | .Two value => .Two (tritBack value)

def collectionBack (raw : dependent_payload.collection.Collection) :
    dependent_occurrence_shared.seed_adapter.collection.Collection :=
  ⟨inputBack raw.input, ⟨raw.values.val.map payloadBack, by simpa using raw.values.property⟩⟩

def quartBack : dependent_payload.continuation.Quart →
    dependent_occurrence_shared.seed_adapter.continuation.OccSharedQuart
  | .Zero => .Zero
  | .One => .One
  | .Two => .Two
  | .Three => .Three

def advancedBack : dependent_payload.continuation.Advanced →
    dependent_occurrence_shared.seed_adapter.continuation.OccSharedAdvanced
  | .Zero bit => .Zero bit
  | .One value => .One (tritBack value)
  | .Two value => .Two (quartBack value)

def completionBack (raw : dependent_payload.continuation.Completion) :
    dependent_occurrence_shared.seed_adapter.continuation.Completion :=
  ⟨collectionBack raw.collected, payloadBack raw.selected, advancedBack raw.advanced⟩

private theorem input_roundtrip (raw : dependent_payload.collection.Input) :
    input (inputBack raw) = raw := by cases raw <;> rfl

private theorem input_back_roundtrip (raw : dependent_occurrence_shared.seed_adapter.collection.OccSharedInput) :
    inputBack (input raw) = raw := by cases raw <;> rfl

private theorem payload_roundtrip (raw : dependent_payload.collection.Payload) :
    payload (payloadBack raw) = raw := by
  cases raw with
  | Zero | One _ => rfl
  | Two value => cases value <;> rfl

private theorem payload_back_roundtrip
    (raw : dependent_occurrence_shared.seed_adapter.collection.OccSharedPayload) :
    payloadBack (payload raw) = raw := by
  cases raw with
  | Zero | One _ => rfl
  | Two value => cases value <;> rfl

private theorem advanced_roundtrip (raw : dependent_payload.continuation.Advanced) :
    advanced (advancedBack raw) = raw := by
  cases raw with
  | Zero _ => rfl
  | One value => cases value <;> rfl
  | Two value => cases value <;> rfl

private theorem advanced_back_roundtrip
    (raw : dependent_occurrence_shared.seed_adapter.continuation.OccSharedAdvanced) :
    advancedBack (advanced raw) = raw := by
  cases raw with
  | Zero _ => rfl
  | One value => cases value <;> rfl
  | Two value => cases value <;> rfl

private theorem collection_roundtrip (raw : dependent_payload.collection.Collection) :
    collection (collectionBack raw) = raw := by
  rcases raw with ⟨originalInput, values⟩
  simp only [collection, collectionBack, input_roundtrip]
  congr 1
  apply Subtype.ext
  simp [List.map_map, Function.comp_def, payload_roundtrip]

private theorem collection_back_roundtrip
    (raw : dependent_occurrence_shared.seed_adapter.collection.Collection) :
    collectionBack (collection raw) = raw := by
  rcases raw with ⟨originalInput, values⟩
  simp only [collection, collectionBack, input_back_roundtrip]
  congr 1
  apply Subtype.ext
  simp [List.map_map, Function.comp_def, payload_back_roundtrip]

theorem completion_roundtrip (raw : dependent_payload.continuation.Completion) :
    completion (completionBack raw) = raw := by
  rcases raw with ⟨collected, selected, result⟩
  simp [completion, completionBack, collection_roundtrip, payload_roundtrip, advanced_roundtrip]

theorem completion_back_roundtrip
    (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion) :
    completionBack (completion raw) = raw := by
  rcases raw with ⟨collected, selected, result⟩
  simp [completion, completionBack, collection_back_roundtrip,
    payload_back_roundtrip, advanced_back_roundtrip]

end Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.input' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.input

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.trit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.trit

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.payload' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.payload

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.collection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.collection

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.quart' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.quart

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.advanced' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.advanced

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completion

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.inputBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.inputBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.tritBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.tritBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.payloadBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.payloadBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.collectionBack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.collectionBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.quartBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.quartBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.advancedBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.advancedBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completionBack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completionBack

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completion_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completion_roundtrip

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completion_back_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.SeedMaps.completion_back_roundtrip
