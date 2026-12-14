import Minerva.Verification.Issy.SharedBoundsFollowup
import ResultModel.StateRetained

/-! The captured two-call caller realizes retained sequencing over actual replies.
Policy refusal is returned invocation data. Native custody, compiler correspondence,
and issuance remain separate assumptions. -/

namespace Minerva.Verification.Issy.SharedBoundsCompositional

open Aeneas Aeneas.Std Result issy_lifecycle bounds shared_bounds
open MinervaExtract.ResultModel
open SharedBoundsFollowup (followupRequest)

abbrev Primitive := Request → SharedBounds → Result Reply

/-- Both policy decisions return the full invocation and actual owner. -/
def lift : Result Reply → State.Computation Invocation Empty SharedBounds
  | .ok returned => .ok (.Ok returned.invocation, returned.owner)
  | .fail error => .fail error
  | .div => .div

private def decode (computation : State.Computation
    (Σ _ : Invocation, core.result.Result Invocation Empty) Empty SharedBounds) :
    Result TwoReply := do
  let (result, after) ← computation
  match result with
  | .Err impossible => nomatch impossible
  | .Ok ⟨first, tail⟩ =>
      match tail with
      | .Err impossible => nomatch impossible
      | .Ok second => ok ⟨first, second, after⟩

def execute (primitive : Primitive) (firstRequest : Request) (owner : SharedBounds) :
    Result TwoReply :=
  decode (State.retain (lift (primitive firstRequest owner))
    (fun first middle => lift (primitive (followupRequest first) middle)))

def extracted : Primitive := fun request owner => SharedBounds.invoke owner request

theorem lift_returned_iff (call : Result Reply) (invocation : Invocation)
    (owner : SharedBounds) :
    lift call = .ok (.Ok invocation, owner) ↔ call = .ok ⟨invocation, owner⟩ := by
  cases call with
  | fail _ => simp [lift]
  | div => simp [lift]
  | ok returned =>
      cases returned
      simp [lift]

private theorem decode_returned_iff (computation : State.Computation
    (Σ _ : Invocation, core.result.Result Invocation Empty) Empty SharedBounds)
    (returned : TwoReply) :
    decode computation = .ok returned ↔
      computation = .ok (.Ok ⟨returned.first, .Ok returned.second⟩, returned.owner) := by
  cases computation with
  | fail _ => simp [decode]
  | div => simp [decode]
  | ok pair =>
      rcases pair with ⟨result, after⟩
      cases result with
      | Err impossible => nomatch impossible
      | Ok retained =>
          rcases retained with ⟨first, tail⟩
          cases tail with
          | Err impossible => nomatch impossible
          | Ok second =>
              cases returned
              simp [decode]

/-- The middle owner is recovered from the first primitive return. -/
theorem execute_returned_iff (primitive : Primitive) (firstRequest : Request)
    (owner : SharedBounds) (returned : TwoReply) :
    execute primitive firstRequest owner = .ok returned ↔
      ∃ middle : SharedBounds,
        primitive firstRequest owner = .ok ⟨returned.first, middle⟩ ∧
        primitive (followupRequest returned.first) middle =
          .ok ⟨returned.second, returned.owner⟩ := by
  rw [execute, decode_returned_iff, State.retain_result]
  simp only [lift_returned_iff]

private theorem lift_failed_iff (call : Result Reply) (error : Error) :
    lift call = .fail error ↔ call = .fail error := by
  cases call <;> simp [lift]

private theorem lift_diverged_iff (call : Result Reply) :
    lift call = .div ↔ call = .div := by
  cases call <;> simp [lift]

private theorem decode_failed_iff (computation : State.Computation
    (Σ _ : Invocation, core.result.Result Invocation Empty) Empty SharedBounds)
    (error : Error) : decode computation = .fail error ↔ computation = .fail error := by
  cases computation with
  | fail _ => simp [decode]
  | div => simp [decode]
  | ok pair =>
      rcases pair with ⟨result, after⟩
      cases result with
      | Err impossible => nomatch impossible
      | Ok retained =>
          rcases retained with ⟨first, tail⟩
          cases tail with
          | Err impossible => nomatch impossible
          | Ok second => simp [decode]

private theorem decode_diverged_iff (computation : State.Computation
    (Σ _ : Invocation, core.result.Result Invocation Empty) Empty SharedBounds) :
    decode computation = .div ↔ computation = .div := by
  cases computation with
  | fail _ => simp [decode]
  | div => simp [decode]
  | ok pair =>
      rcases pair with ⟨result, after⟩
      cases result with
      | Err impossible => nomatch impossible
      | Ok retained =>
          rcases retained with ⟨first, tail⟩
          cases tail with
          | Err impossible => nomatch impossible
          | Ok second => simp [decode]

theorem execute_failed_iff (primitive : Primitive) (firstRequest : Request)
    (owner : SharedBounds) (error : Error) :
    execute primitive firstRequest owner = .fail error ↔
      primitive firstRequest owner = .fail error ∨
      ∃ (first : Invocation) (middle : SharedBounds),
        primitive firstRequest owner = .ok ⟨first, middle⟩ ∧
        primitive (followupRequest first) middle = .fail error := by
  rw [execute, decode_failed_iff, State.retain_failed_iff]
  simp only [lift_failed_iff, lift_returned_iff]

theorem execute_diverged_iff (primitive : Primitive) (firstRequest : Request)
    (owner : SharedBounds) :
    execute primitive firstRequest owner = .div ↔
      primitive firstRequest owner = .div ∨
      ∃ (first : Invocation) (middle : SharedBounds),
        primitive firstRequest owner = .ok ⟨first, middle⟩ ∧
        primitive (followupRequest first) middle = .div := by
  rw [execute, decode_diverged_iff, State.retain_diverged_iff]
  simp only [lift_diverged_iff, lift_returned_iff]

/-- Equality covers every generated owner and request without a readiness premise. -/
theorem caller_eq (owner : SharedBounds) (firstRequest : Request) :
    SharedBounds.invoke_with_followup owner firstRequest =
      execute extracted firstRequest owner := by
  rw [SharedBoundsFollowup.followup_complete]
  symm
  apply (execute_returned_iff extracted firstRequest owner _).mpr
  refine ⟨(SharedBoundsGenerated.complete owner firstRequest).owner, ?_, ?_⟩
  · exact SharedBoundsGenerated.invoke_complete owner firstRequest
  · exact SharedBoundsGenerated.invoke_complete _ _

end Minerva.Verification.Issy.SharedBoundsCompositional

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.Primitive' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.Primitive

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.lift

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.execute

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.extracted

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.lift_returned_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.lift_returned_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.execute_returned_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.execute_returned_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.execute_failed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.execute_failed_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.execute_diverged_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.execute_diverged_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsCompositional.caller_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsCompositional.caller_eq
