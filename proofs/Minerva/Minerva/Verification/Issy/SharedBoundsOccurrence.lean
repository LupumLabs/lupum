import Minerva.Transition.Composition
import Minerva.Verification.Issy.SharedBoundsFollowup

/-! The generated continuation determines both complete replies and their reached owners.
The recording retains both calls and supports replay from the last returned owner. -/

namespace Minerva.Verification.Issy.SharedBoundsOccurrence

open Aeneas issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore SharedBoundsFollowup SharedBoundsWeightedExecution
open Minerva.Transition (RecordedEdges)

/-- Each complete reply is constrained by the call from its actual starting owner. -/
structure Contact (source : State) (request : Request) (returned : TwoReply) where
  middle : State
  caller_exact : SharedBounds.invoke_with_followup source.val request = .ok returned
  first_exact : SharedBounds.invoke source.val request = .ok ⟨returned.first, middle.val⟩
  second_exact : SharedBounds.invoke middle.val (followupRequest returned.first) =
    .ok ⟨returned.second, returned.owner⟩
  finish_valid : SharedBoundsGenerated.Valid returned.owner

private theorem checked_calls (source : State) (request : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val request = .ok returned) :
    SharedBounds.invoke source.val request = .ok ⟨returned.first, (afterCall source request).val⟩ ∧
    SharedBounds.invoke (afterCall source request).val (followupRequest returned.first) =
      .ok ⟨returned.second, returned.owner⟩ := by
  obtain ⟨first, second, firstCall, secondCall, _, _, firstInvocation, secondInvocation, owner⟩ :=
    followup_actual_threading source.val request returned actual
  have middle : first.owner = (afterCall source request).val :=
    congrArg Reply.owner (SharedBoundsGenerated.returned_exact _ _ _ firstCall)
  have firstReply : first = ⟨returned.first, (afterCall source request).val⟩ :=
    congrArg₂ Reply.mk firstInvocation.symm middle
  have secondReply : second = ⟨returned.second, returned.owner⟩ :=
    congrArg₂ Reply.mk secondInvocation.symm owner.symm
  exact ⟨firstReply ▸ firstCall, by
    simpa only [middle, ← firstInvocation, secondReply] using secondCall⟩

/-- The intermediate owner is computed from the first call and checked by its exact return. -/
def checked_contact (source : State) (request : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val request = .ok returned) :
    Contact source request returned where
  middle := afterCall source request
  caller_exact := actual
  first_exact := (checked_calls source request returned actual).1
  second_exact := (checked_calls source request returned actual).2
  finish_valid := followup_valid_preserved source.val source.property request returned actual

def complete_contact (source : State) (request : Request) :
    Contact source request (completeFollowup source.val request) :=
  checked_contact source request _ (followup_complete source.val request)

namespace Contact

variable {source : State} {request : Request} {returned : TwoReply}

def firstReply (contact : Contact source request returned) : Reply :=
  ⟨returned.first, contact.middle.val⟩

def finish (contact : Contact source request returned) : State :=
  ⟨returned.owner, contact.finish_valid⟩

def secondReply (contact : Contact source request returned) : Reply :=
  ⟨returned.second, contact.finish.val⟩

def firstReceipt (contact : Contact source request returned) : Receipt :=
  ⟨(request, contact.firstReply), contact.middle.property⟩

def secondReceipt (contact : Contact source request returned) : Receipt :=
  ⟨(followupRequest returned.first, contact.secondReply), contact.finish.property⟩

theorem first_request_retained (contact : Contact source request returned) :
    contact.firstReply.invocation.request = request :=
  SharedBoundsGenerated.request_retained _ _ _ contact.first_exact

theorem second_request_retained (contact : Contact source request returned) :
    contact.secondReply.invocation.request = followupRequest returned.first :=
  SharedBoundsGenerated.request_retained _ _ _ contact.second_exact

def edges (contact : Contact source request returned) : RecordedEdges State Receipt :=
  [(contact.firstReceipt, contact.middle), (contact.secondReceipt, contact.finish)]

theorem edges_valid (contact : Contact source request returned) :
    RecordedEdges.Valid execution.calls source contact.edges :=
  ⟨⟨contact.first_exact, rfl⟩, ⟨⟨contact.second_exact, rfl⟩, trivial⟩⟩

theorem edges_finish (contact : Contact source request returned) :
    RecordedEdges.finish source contact.edges = contact.finish := rfl

theorem reach (contact : Contact source request returned) :
    calls.Reach source contact.finish :=
  (path_forget (RecordedEdges.path contact.edges_valid)).reach

def replayReceipt (contact : Contact source request returned) (next : Request) : Receipt :=
  actualReceipt contact.finish next

theorem replay_actual (contact : Contact source request returned) (next : Request) :
    SharedBounds.invoke contact.finish.val next = .ok (contact.replayReceipt next).val.2 :=
  actual_return contact.finish next

theorem replay_step_exact (contact : Contact source request returned)
    {candidate : Receipt} {target : State}
    (step : execution.calls.step contact.finish candidate target) :
    candidate = contact.replayReceipt candidate.val.1 ∧
      target = afterCall contact.finish candidate.val.1 := by
  obtain ⟨actual, owner⟩ := step
  have receipt := receipt_exact contact.finish candidate actual
  exact ⟨receipt, owner.trans (congrArg returnedOwner receipt)⟩

def replayEdges (contact : Contact source request returned) (next : Request) :
    RecordedEdges State Receipt :=
  contact.edges ++ [(contact.replayReceipt next, afterCall contact.finish next)]

theorem replay_valid (contact : Contact source request returned) (next : Request) :
    RecordedEdges.Valid execution.calls source (contact.replayEdges next) :=
  RecordedEdges.valid_append contact.edges_valid ⟨⟨contact.replay_actual next, rfl⟩, trivial⟩

theorem replay_finish (contact : Contact source request returned) (next : Request) :
    RecordedEdges.finish source (contact.replayEdges next) = afterCall contact.finish next := rfl

end Contact

end Minerva.Verification.Issy.SharedBoundsOccurrence

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.checked_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.checked_contact

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.complete_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.complete_contact

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.first_request_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.first_request_retained

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.second_request_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.second_request_retained

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.edges_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.edges_valid

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.edges_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.edges_finish

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.reach

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_actual

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_step_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_step_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_valid

/-- info: 'Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsOccurrence.Contact.replay_finish
