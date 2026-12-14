import Minerva.Verification.Issy.SharedBoundsCompositional

/-! Controls for returned refusal, the actual middle owner, and charged replay. -/

namespace Minerva.Verification.Issy.SharedBoundsCompositionalExamples

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsCompositional SharedBoundsFollowup
open SharedBoundsGenerated (complete invoke_complete)
open SharedBoundsFutureCore (afterCall classify)

private theorem success_executed :
    execute extracted successRequest initial.val = .ok successReturn :=
  (caller_eq initial.val successRequest).symm.trans success_followup_complete

private theorem refusal_executed :
    execute extracted refusalRequest initial.val = .ok refusalReturn :=
  (caller_eq initial.val refusalRequest).symm.trans refusal_followup_complete

/-- A policy refusal returns normally and the selected second call spends one credit. -/
theorem refusal_continues_control :
    execute extracted refusalRequest initial.val = .ok refusalReturn ∧
    SharedBoundsCompositional.lift (extracted refusalRequest initial.val) =
      .ok (.Ok refusalReturn.first, initial.val) ∧
    refusalReturn.first.decision = .Refused .Unordered ∧
    refusalReturn.second.decision = .Accepted ∧
    refusalReturn.owner.allowance.remaining = 1#u32 ∧
    ∃ middle : SharedBounds,
      extracted refusalRequest initial.val = .ok ⟨refusalReturn.first, middle⟩ ∧
      extracted (followupRequest refusalReturn.first) middle =
        .ok ⟨refusalReturn.second, refusalReturn.owner⟩ := by
  have first : extracted refusalRequest initial.val =
      .ok ⟨refusalReturn.first, initial.val⟩ := invoke_complete _ _
  exact ⟨refusal_executed, (lift_returned_iff _ _ _).mpr first, rfl, rfl, rfl,
    (execute_returned_iff _ _ _ _).mp refusal_executed⟩

/-- Reusing the entry owner changes both the second canonical receipt and returned bounds. -/
theorem entry_owner_control :
    let entryReply := complete initial.val (followupRequest successReturn.first)
    execute extracted successRequest initial.val = .ok successReturn ∧
    ∃ middle : SharedBounds,
      extracted successRequest initial.val = .ok ⟨successReturn.first, middle⟩ ∧
      extracted (followupRequest successReturn.first) middle =
        .ok ⟨successReturn.second, successReturn.owner⟩ ∧
      extracted (followupRequest successReturn.first) initial.val = .ok entryReply ∧
      entryReply.invocation.canonical ≠ successReturn.second.canonical ∧
      entryReply.owner.left.pair.left ≠ successReturn.owner.left.pair.left := by
  dsimp only
  obtain ⟨middle, first, second⟩ :=
    (execute_returned_iff _ _ _ _).mp success_executed
  refine ⟨success_executed, middle, first, second, invoke_complete _ _, ?_, ?_⟩
  · intro same
    cases same
  · change (1#u32) ≠ 0#u32
    decide

/-- Replaying the producer on its actual return accepts an identity and exhausts the owner. -/
theorem producer_replay_control :
    let replayReturn := complete (afterCall initial successRequest).val successRequest
    execute extracted successRequest initial.val = .ok successReturn ∧
    extracted successRequest initial.val =
      .ok ⟨successReturn.first, (afterCall initial successRequest).val⟩ ∧
    extracted successRequest (afterCall initial successRequest).val = .ok replayReturn ∧
    replayReturn.invocation = ⟨successRequest, .Accepted, .Ok (0#u32)⟩ ∧
    replayReturn.owner.allowance.remaining = 0#u32 ∧
    successReturn.owner.allowance.remaining = 1#u32 ∧
    classify (afterFollowup initial successRequest) = SharedBoundsFrame.L1 ∧
    classify (afterCall (afterCall initial successRequest) successRequest) =
      SharedBoundsFrame.L0 := by
  dsimp only
  exact ⟨success_executed, invoke_complete _ _, replayed_identity_complete.1,
    rfl, rfl, rfl, followup_classes.2.2.1, replayed_identity_complete.2⟩

end Minerva.Verification.Issy.SharedBoundsCompositionalExamples

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositionalExamples.refusal_continues_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositionalExamples.refusal_continues_control

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositionalExamples.entry_owner_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositionalExamples.entry_owner_control

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositionalExamples.producer_replay_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositionalExamples.producer_replay_control
