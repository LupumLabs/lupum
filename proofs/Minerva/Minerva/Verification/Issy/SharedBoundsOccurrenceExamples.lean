import Minerva.Verification.Issy.SharedBoundsOccurrence

/-! Controls for retained machine-word payloads and replay from the returned owner. -/

namespace Minerva.Verification.Issy.SharedBoundsOccurrenceExamples

open Aeneas Aeneas.Std issy_lifecycle shared_bounds
open SharedBoundsFutureCore SharedBoundsFollowup SharedBoundsWeightedExecution
open SharedBoundsOccurrence
open Minerva.Transition (RecordedEdges)

private def leftFrom (lower : U32) (ordered : lower ≤ 7#u32) : State :=
  ⟨⟨⟨⟨lower, 7#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨2#u32⟩⟩,
    ⟨ordered, by change (1#u32) ≤ 2#u32; decide⟩⟩

private def fromThree : State := leftFrom 3#u32 (by decide)
private def fromFour : State := leftFrom 4#u32 (by decide)
private def nonContaining : Request := ⟨.Left, 5#u32, 9#u32, 0#u32⟩

/-- The same historical class, allowance, and refusal reason permit distinct follow-ups. -/
theorem same_class_noncontaining_payloads :
    let three := complete_contact fromThree nonContaining
    let four := complete_contact fromFour nonContaining
    SharedBoundsGenerated.historicalClass fromThree.val =
      SharedBoundsGenerated.historicalClass fromFour.val ∧
    fromThree.val.allowance.remaining = fromFour.val.allowance.remaining ∧
    three.firstReply.invocation.decision = .Refused .NonContaining ∧
    four.firstReply.invocation.decision = .Refused .NonContaining ∧
    three.firstReply.invocation.canonical = .Err ⟨3#u32⟩ ∧
    four.firstReply.invocation.canonical = .Err ⟨4#u32⟩ ∧
    three.secondReceipt.val.1.payload = 3#u32 ∧
    four.secondReceipt.val.1.payload = 4#u32 ∧
    three.secondReceipt.val.1 ≠ four.secondReceipt.val.1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro equal
  exact (show (3#u32) ≠ 4#u32 by decide) (congrArg Request.payload equal)

private def singletonLeft (previous : U32) : State :=
  ⟨⟨⟨⟨previous, previous⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨2#u32⟩⟩,
    ⟨le_rfl, by change (1#u32) ≤ 2#u32; decide⟩⟩

private def unordered : Request := ⟨.Left, 2#u32, 1#u32, 0#u32⟩

theorem same_class_retains_high_lower (previous : U32) (high : (5#u32) < previous) :
    let source := singletonLeft previous
    let contact := complete_contact source unordered
    SharedBoundsGenerated.historicalClass source.val = .Z2 ∧
    contact.firstReply.invocation.decision = .Refused .Unordered ∧
    contact.firstReply.invocation.canonical = .Err ⟨previous⟩ ∧
    contact.secondReceipt.val.1.payload = previous := by
  have absent : SharedBoundsGenerated.leftMembership (singletonLeft previous).val = false := by
    change decide (previous ≤ (5#u32) ∧ (5#u32) ≤ previous) = false
    exact decide_eq_false (fun member => high.not_ge member.1)
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [SharedBoundsGenerated.historicalClass, absent]
  rfl

/-- A key that determines the checked second request distinguishes every word above 5. -/
theorem high_lower_key_injective {Key : Type} (key : State → Key)
    (preserves : ∀ {s t : State}, key s = key t →
      (complete_contact s unordered).secondReceipt.val.1 =
      (complete_contact t unordered).secondReceipt.val.1) :
    Function.Injective (fun previous : {x : U32 // (5#u32) < x} =>
      key (singletonLeft previous.val)) := by
  intro x y same
  apply Subtype.ext
  exact congrArg Request.payload (preserves same)

/-- Replaying the first request from the returned owner changes both its canonical value
and the remaining allowance. The entry receipt fails at this replay source. -/
theorem replay_uses_returned_owner :
    let contact := checked_contact initial successRequest successReturn success_followup_complete
    let entry := actualReceipt initial successRequest
    let replay := contact.replayReceipt successRequest
    contact.secondReply.invocation.canonical = .Err ⟨0#u32⟩ ∧
    replay.val.2.invocation.canonical = .Ok (0#u32) ∧
    entry.val.2.invocation.canonical = .Ok (1#u32) ∧
    (RecordedEdges.finish initial (contact.replayEdges successRequest)).val.allowance.remaining =
      0#u32 ∧
    entry.val.2.owner.allowance.remaining = 1#u32 ∧
    RecordedEdges.Valid execution.calls initial (contact.replayEdges successRequest) ∧
    ¬ execution.returns contact.finish entry := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, (checked_contact initial successRequest successReturn
    success_followup_complete).replay_valid successRequest, ?_⟩
  intro wrong
  have equal := receipt_exact _ _ wrong
  have canonical := congrArg (fun receipt : Receipt => receipt.val.2.invocation.canonical) equal
  change core.result.Result.Ok (1#u32) = core.result.Result.Ok (0#u32) at canonical
  exact (show (1#u32) ≠ 0#u32 by decide) (core.result.Result.Ok.inj canonical)

/-- An accepted second call spends the last credit and makes the middle receipt stale. -/
theorem replay_rejects_middle_owner :
    let request : Request := ⟨.Left, 1#u32, 4294967295#u32, 0#u32⟩
    let contact := complete_contact initial request
    let stale := actualReceipt contact.middle request
    let replay := contact.replayReceipt request
    contact.secondReply.invocation.decision = .Accepted ∧
    contact.middle.val.allowance.remaining = 1#u32 ∧
    contact.finish.val.allowance.remaining = 0#u32 ∧
    replay.val.2.invocation.decision = .Refused .Exhausted ∧
    stale.val.2.invocation.decision = .Accepted ∧
    ¬ execution.returns contact.finish stale := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro wrong
  have equal := receipt_exact _ _ wrong
  have decision := congrArg (fun receipt : Receipt => receipt.val.2.invocation.decision) equal
  change Decision.Accepted = Decision.Refused .Exhausted at decision
  cases decision

end Minerva.Verification.Issy.SharedBoundsOccurrenceExamples

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.same_class_noncontaining_payloads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.same_class_noncontaining_payloads

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.same_class_retains_high_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.same_class_retains_high_lower

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.high_lower_key_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.high_lower_key_injective

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.replay_uses_returned_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.replay_uses_returned_owner

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.replay_rejects_middle_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrenceExamples.replay_rejects_middle_owner
