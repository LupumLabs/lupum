import Minerva.Verification.Issy.LifecycleRuntimeComposition

/-!
# Exact continuity from a completed retryable return to a fresh call

The connector certifies an existing indexed event and requires the fresh method
arguments to be exactly its returned owner and runtime. The whole historical
return, including its restoration callback, stays in that event. It supplies
no edge leaving the old terminal endpoint, native custody or trace evidence,
interference permission, progress claim, or packet conversion.
-/

namespace Minerva.Verification.Issy.LifecycleRetryConnector

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open MinervaOrder.Spine
open LifecycleRuntimePath LifecycleRuntimeMatching LifecycleRuntimeComposition

/-- Proof-only continuity; all retained data is in the existing event and arguments. -/
structure RetryConnector {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (first last : IndexedEndpoint S X)
    (prior : IndexedEvent S X) (freshOwner : runtime.Retiring S (Borrowed U32 X))
    (freshRuntime : runtime.Runtime) : Prop where
  historical : (indexedSystem operation replacements).step first prior last
  input_exact : match prior.2 with
    | .returned _ (.Retryable actual, returnedRuntime, _) =>
        freshOwner = actual ∧ freshRuntime = returnedRuntime
    | _ => False

namespace RetryConnector

variable {S X : Type} {operation : ReleaseResource X U32} {replacements : Slice U32}
  {first last : IndexedEndpoint S X} {index : Nat} {before : Input S X}
  {actual freshOwner : runtime.Retiring S (Borrowed U32 X)}
  {returnedRuntime freshRuntime : runtime.Runtime}
  {restore : runtime.Finish S (Borrowed U32 X) → U32}

theorem returned
    (historical : (indexedSystem operation replacements).step first
      (index, .returned before (.Retryable actual, returnedRuntime, restore)) last) :
    RetryConnector operation replacements first last
      (index, .returned before (.Retryable actual, returnedRuntime, restore))
      actual returnedRuntime :=
  ⟨historical, rfl, rfl⟩

theorem returned_input
    (connector : RetryConnector operation replacements first last
      (index, .returned before (.Retryable actual, returnedRuntime, restore))
      freshOwner freshRuntime) :
    freshOwner = actual ∧ freshRuntime = returnedRuntime := connector.input_exact

/-- Historical retry legality supplies the reservation for the exact fresh owner. -/
theorem reservation
    (connector : RetryConnector operation replacements first last
      (index, .returned before (.Retryable actual, returnedRuntime, restore))
      freshOwner freshRuntime) :
    freshRuntime.slot = .Retiring freshOwner.incarnation := by
  obtain ⟨ownerSame, runtimeSame⟩ := connector.returned_input
  rw [ownerSame, runtimeSame]
  have normal : NormalBody operation replacements before
      (.done (.Retryable actual, returnedRuntime, restore)) := connector.historical.1.2.2
  cases normal
  rfl

/-- A separate fresh generated call releases using the current returned resource and capability. -/
theorem fresh_released
    (connector : RetryConnector operation replacements first last
      (index, .returned before (.Retryable actual, returnedRuntime, restore))
      freshOwner freshRuntime) (after : U32)
    (attempted : operation.try_release freshOwner.release.capability freshOwner.release.resource =
      .ok (.Released, after)) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation freshOwner freshRuntime =
      .ok (.Released freshOwner.state,
        fun _ => ⟨freshOwner.incarnation, freshOwner.state,
          ⟨after, freshOwner.release.capability⟩, ()⟩,
        ⟨match U32.checked_add freshOwner.incarnation 1#u32 with
          | none => .Exhausted | some next => .Free next, freshRuntime.queued, ()⟩) := by
  have matched := connector.reservation
  rcases freshOwner with ⟨owner, state, ⟨resource, capability⟩, ⟨⟩⟩
  rcases freshRuntime with ⟨slot, queued, ⟨⟩⟩
  change slot = .Retiring owner at matched
  subst slot
  exact LifecycleRuntime.released operation owner state resource after capability queued attempted

theorem continued_rejected {input after : Input S X} :
    ¬ RetryConnector operation replacements first last
      (index, .continued input after) freshOwner freshRuntime :=
  fun connector => connector.input_exact

theorem released_rejected {state : S} :
    ¬ RetryConnector operation replacements first last
      (index, .returned before (.Released state, returnedRuntime, restore))
      freshOwner freshRuntime :=
  fun connector => connector.input_exact

theorem uncertain_rejected {uncertain : runtime.Uncertain S (Borrowed U32 X)} :
    ¬ RetryConnector operation replacements first last
      (index, .returned before (.Uncertain uncertain, returnedRuntime, restore))
      freshOwner freshRuntime :=
  fun connector => connector.input_exact

theorem mismatch_rejected :
    ¬ RetryConnector operation replacements first last
      (index, .returned before (.ReservationMismatch actual, returnedRuntime, restore))
      freshOwner freshRuntime :=
  fun connector => connector.input_exact

end RetryConnector
end Minerva.Verification.Issy.LifecycleRetryConnector

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.mk

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.historical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.historical

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.input_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.input_exact

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.returned

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.returned_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.returned_input

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.reservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.reservation

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.fresh_released' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.fresh_released

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.continued_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.continued_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.released_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.released_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.uncertain_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.uncertain_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.mismatch_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnector.RetryConnector.mismatch_rejected
