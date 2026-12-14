import Minerva.Verification.Desc.PreparedCustodyHandoff

/-! Opt-in attachment controls. These are implications about the selected
interpretation, not synthetic native executions or allocator facts. Actual Rust
field/no-heap and source-projection controls are recorded separately. -/

namespace Minerva.Verification.Desc.PreparedCustody.Examples

open Aeneas Aeneas.Std Result affectio
open Desc.Prepared

private def emptyPrefix : alloc.vec.Vec Bool := ⟨[], by simp⟩

private def unbacked : Cell := ⟨.booleans emptyPrefix, ⟨.booleans, .empty⟩, none⟩

/-- Capacity-zero dangling data addresses are intentionally unobservable here. -/
theorem empty_data_address_irrelevant (address : Nat) :
    (Native.Observation.mk (.booleans emptyPrefix) .booleans 0 address none).Matches unbacked := by
  simp [Native.Observation.Matches, unbacked, Backing.Storage.capacity]

/-- Empty initialized contents do not erase positive-capacity allocation custody. -/
theorem empty_contents_retain_allocation (address capacity : Nat) (lifetime : Token)
    (addressPositive : 0 < address) (capacityPositive : 0 < capacity) :
    let cell : Cell := ⟨.booleans emptyPrefix,
      ⟨.booleans, .allocated address capacity addressPositive capacityPositive⟩, some lifetime⟩
    Backing.Supports (.booleans 0) cell.buffer ∧ cell.token ≠ none := by
  exact ⟨⟨rfl, Nat.zero_le _⟩, by simp⟩

/-- An equal initialized prefix cannot justify swapping two native fields with
different allocation births, even if both are individually valid and disjoint. -/
theorem equal_payload_rejects_swapped_field (observed : Native.Observation)
    (original other : Cell) (equalPayload : original.payload = other.payload)
    (differentBirths : original.token ≠ other.token) (attached : observed.Matches original) :
    original.payload = other.payload ∧ ¬ observed.Matches other := by
  exact ⟨equalPayload, fun swapped =>
    differentBirths (Native.Observation.matches_same_lifetime attached swapped)⟩

/-- Repeating a live allocation token fails the global premise independently of
whether two descriptors have equal addresses or equal initialized values. -/
theorem duplicate_lifetime_rejected (platform : Platform)
    (owns : Token → Backing.Storage → Prop) (left right : Cell) (lifetime : Token)
    (first : left.token = some lifetime) (second : right.token = some lifetime) :
    ¬ Custody platform owns [left, right] := by
  intro custody
  simpa [tokens, first, second] using custody.unique

/-- Allocation-free descriptors carry no lifetime obligation at any field path. -/
theorem zero_capacity_has_no_birth {platform : Platform}
    {owns : Token → Backing.Storage → Prop} {cell : Cell}
    (valid : cell.Valid platform owns) (zero : cell.buffer.storage.capacity = 0) :
    cell.token = none := Cell.zero_capacity valid zero

/-- Outer initialized-element updates preserve outer backing while nested state
and trace owners move to their exact destinations. -/
theorem outer_and_nested_destinations (prepared : desc.prepared.Prepared) (fields : Entry)
    (within : prepared.renewed.key.val < fields.store.prefixes.length) :
    let result := commit prepared fields within
    result.store.resources.stamp = fields.store.resources.stamp ∧
      result.store.prefixes[prepared.renewed.key.val]? = some fields.nextPrefix ∧
      result.receipt.retiredPrefix = fields.store.prefixes[prepared.renewed.key.val] ∧
      result.store.trace = fields.nextTrace ∧ result.receipt.retiredTrace = fields.store.trace := by
  exact ⟨(commit_outer_backing prepared fields within).1, commit_next_prefix prepared fields within,
    commit_retired_prefix prepared fields within, (commit_trace_assignment prepared fields within).1,
    (commit_trace_assignment prepared fields within).2⟩

/-- The unchanged frame may include earlier ordinary receipts. Endpoint custody
of those objects is retained without claiming a native tail execution theorem. -/
theorem retained_frame_unchanged (prepared : desc.prepared.Prepared) (fields : Entry)
    (within : prepared.renewed.key.val < fields.store.prefixes.length) :
    (commit prepared fields within).frame = fields.frame := commit_frame prepared fields within

end Minerva.Verification.Desc.PreparedCustody.Examples

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.empty_data_address_irrelevant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.empty_data_address_irrelevant

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.empty_contents_retain_allocation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.empty_contents_retain_allocation

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.equal_payload_rejects_swapped_field' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.equal_payload_rejects_swapped_field

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.duplicate_lifetime_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.duplicate_lifetime_rejected

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.zero_capacity_has_no_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.zero_capacity_has_no_birth

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.outer_and_nested_destinations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.outer_and_nested_destinations

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Examples.retained_frame_unchanged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Examples.retained_frame_unchanged
