import Minerva.Verification.Issy.LifecycleRuntime

/-!
Finite schedules refine the generated owner-carrying loop. Only a retryable
return consumes a replacement. Failure, divergence and uncertainty stop the
schedule. Restoration uses the final returned resource and the entry frame.
-/

namespace Minerva.Verification.Issy.LifecycleRuntimeSchedule

open Aeneas Aeneas.Std Aeneas.Std.WP issy_lifecycle release.borrowed

structure Observation (X : Type) where
  attempt : release.Attempt X
  before : U32
  after : U32

def evaluate {X : Type} (operation : ReleaseResource X U32) :
    List U32 → U32 → X → Result (Observation X)
  | replacements, resource, capability => do
    let (attempt, after) ← operation.try_release capability resource
    match attempt, replacements with
    | .Retryable remaining, replacement :: rest => evaluate operation rest replacement remaining
    | _, _ => .ok ⟨attempt, resource, after⟩
  termination_by replacements _ _ => replacements.length

def Observation.finish {S X : Type} (observation : Observation X) (owner : U32) (state : S) :
    runtime.Finish S (Borrowed U32 X) :=
  match observation.attempt with
  | .Released => .Released state
  | .Retryable remaining => .Retryable ⟨owner, state, ⟨observation.after, remaining⟩, ()⟩
  | .Uncertain remaining => .Uncertain ⟨owner, state, ⟨observation.after, remaining⟩, ()⟩

def Observation.restore {S X : Type} (observation : Observation X)
    (final : runtime.Finish S (Borrowed U32 X)) : U32 :=
  match observation.attempt, final with
  | .Released, _ => observation.after
  | .Retryable _, .Retryable pending => pending.release.resource
  | .Uncertain _, .Uncertain pending => pending.release.resource
  | _, _ => observation.before

def Observation.slot {X : Type} (observation : Observation X) (owner : U32) : protocol.Slot :=
  match observation.attempt with
  | .Released => match U32.checked_add owner 1#u32 with
    | none => .Exhausted
    | some next => .Free next
  | _ => .Retiring owner

attribute [local irreducible]
  runtime.RetiringIdSBorrowed.try_finish_resource
  runtime.Retiring0SBorrowed.resource_mut

private theorem index_eq (row : Slice U32) (index : Usize) (inside : index.val < row.val.length) :
    Slice.index_usize row index = .ok row.val[index.val] := by
  obtain ⟨value, equation, rfl⟩ := spec_imp_exists (Slice.index_usize_spec row index inside)
  exact equation

theorem loop_eq {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (owner : U32) (state : S) (queued : Option protocol.Event)
    (back : U32 → U32) (resource : U32) (capability : X) (next : Usize)
    (within : next.val ≤ replacements.val.length) :
    scheduled_retry.finish_scheduled_loop operation back owner state resource capability ()
      ⟨.Retiring owner, queued, ()⟩ replacements next = (do
        let observation ← evaluate operation (replacements.val.drop next.val) resource capability
        .ok (observation.finish owner state, ⟨observation.slot owner, queued, ()⟩,
          fun final => back (observation.restore final))) := by
  generalize size : replacements.val.length - next.val = fuel
  induction fuel using Nat.strong_induction_on generalizing next resource capability back with
  | h fuel ih =>
    rw [scheduled_retry.finish_scheduled_loop, loop]
    dsimp only
    rw [scheduled_retry.finish_scheduled_loop.body]
    conv_rhs => rw [evaluate]
    cases attempted : operation.try_release capability resource with
    | fail error =>
      simp [LifecycleRuntime.backend_failure operation owner state resource capability queued error attempted]
    | div =>
      simp [LifecycleRuntime.divergence operation owner state resource capability queued attempted]
    | ok pair =>
      obtain ⟨attempt, after⟩ := pair
      cases attempt with
      | Released =>
        simp [LifecycleRuntime.released operation owner state resource after capability queued attempted,
          Observation.finish, Observation.restore, Observation.slot]
        rfl
      | Uncertain remaining =>
        simp [LifecycleRuntime.uncertain operation owner state resource after capability remaining queued attempted,
          Observation.finish, Observation.restore, Observation.slot]
        funext final
        cases final <;> rfl
      | Retryable remaining =>
        rw [LifecycleRuntime.retry operation owner state resource after capability remaining queued attempted]
        simp only [bind_tc_ok]
        by_cases exhausted : next = Slice.len replacements
        · simp [exhausted, Observation.finish,
            Observation.restore, Observation.slot]
          funext final
          cases final <;> rfl
        · have inside : next.val < replacements.val.length := by scalar_tac
          have bound := replacements.property
          obtain ⟨next', increment, value⟩ := spec_imp_exists
            (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
          have value' : next'.val = next.val + 1 := by simpa using value
          simp [exhausted, index_eq replacements next inside,
            LifecycleRuntime.resource_mut_exact owner state after remaining, increment]
          change scheduled_retry.finish_scheduled_loop operation back owner state
            replacements.val[next.val] remaining () ⟨.Retiring owner, queued, ()⟩ replacements next' = _
          rw [ih (replacements.val.length - next'.val) (by omega) back
            replacements.val[next.val] remaining next' (by omega) rfl]
          rw [List.drop_eq_getElem_cons inside]
          simp [value']

theorem schedule_eq {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacements : Slice U32) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacements = (do
        let observation ← evaluate operation replacements.val resource capability
        .ok (observation.finish owner state, fun final =>
          runtime.Retiring.mk owner state ⟨observation.restore final, capability⟩ (),
          ⟨observation.slot owner, queued, ()⟩)) := by
  rw [scheduled_retry.finish_scheduled,
    loop_eq operation replacements owner state queued (fun value => value)
      resource capability 0#usize (by simp)]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
  cases evaluate operation replacements.val resource capability <;> rfl

theorem mismatch {S X : Type} (operation : ReleaseResource X U32)
    (slot : protocol.Slot) (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacements : Slice U32) (different : slot ≠ .Retiring owner) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨slot, queued, ()⟩ replacements =
      .ok (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩, fun final =>
        ⟨owner, state, ⟨match final with
          | .ReservationMismatch pending => pending.release.resource | _ => resource, capability⟩, ()⟩,
        ⟨slot, queued, ()⟩) := by
  rw [scheduled_retry.finish_scheduled, scheduled_retry.finish_scheduled_loop, loop]
  simp [scheduled_retry.finish_scheduled_loop.body,
    LifecycleRuntime.mismatch operation slot owner state resource capability queued different]
  funext final
  cases final <;> rfl

theorem released {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource before after : U32) (capability : X)
    (queued : Option protocol.Event) (replacements : Slice U32)
    (completed : evaluate operation replacements.val resource capability = .ok ⟨.Released, before, after⟩) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacements =
      .ok (.Released state, fun _ => ⟨owner, state, ⟨after, capability⟩, ()⟩,
        ⟨match U32.checked_add owner 1#u32 with | none => .Exhausted | some next => .Free next,
          queued, ()⟩) := by
  rw [schedule_eq, completed]
  rfl

theorem retry {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource before after : U32) (capability remaining : X)
    (queued : Option protocol.Event) (replacements : Slice U32)
    (completed : evaluate operation replacements.val resource capability =
      .ok ⟨.Retryable remaining, before, after⟩) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacements =
      .ok (.Retryable ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun final =>
        ⟨owner, state, ⟨match final with
          | .Retryable pending => pending.release.resource | _ => before, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  rw [schedule_eq, completed]
  simp [Observation.finish, Observation.restore, Observation.slot]
  funext final
  cases final <;> rfl

theorem uncertain {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource before after : U32) (capability remaining : X)
    (queued : Option protocol.Event) (replacements : Slice U32)
    (completed : evaluate operation replacements.val resource capability =
      .ok ⟨.Uncertain remaining, before, after⟩) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacements =
      .ok (.Uncertain ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun final =>
        ⟨owner, state, ⟨match final with
          | .Uncertain pending => pending.release.resource | _ => before, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  rw [schedule_eq, completed]
  simp [Observation.finish, Observation.restore, Observation.slot]
  funext final
  cases final <;> rfl

theorem backend_failure {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacements : Slice U32) (error : Error)
    (failed : evaluate operation replacements.val resource capability = .fail error) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacements = .fail error := by
  rw [schedule_eq, failed]
  rfl

theorem divergence {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacements : Slice U32)
    (diverges : evaluate operation replacements.val resource capability = .div) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacements = .div := by
  rw [schedule_eq, diverges]
  rfl

theorem uncertain_stops {X : Type} (operation : ReleaseResource X U32)
    (resource after : U32) (capability remaining : X) (replacements : List U32)
    (attempted : operation.try_release capability resource = .ok (.Uncertain remaining, after)) :
    evaluate operation replacements resource capability = .ok ⟨.Uncertain remaining, resource, after⟩ := by
  rw [evaluate, attempted]
  rfl

end Minerva.Verification.Issy.LifecycleRuntimeSchedule

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.loop_eq

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.schedule_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.schedule_eq

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.mismatch

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.released

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.retry

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.uncertain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.divergence

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeSchedule.uncertain_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeSchedule.uncertain_stops
