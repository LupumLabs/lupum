import Issy.Lifecycle.Runtime
import Minerva.Verification.Issy.LifecycleRetirement

/-! Value and restoration contracts for the unchanged native retirement adapter.
The marker preparation erases no Rust lifetime checks, but supplies no native
ownership or reachability theorem. -/

namespace Minerva.Verification.Issy.LifecycleRuntime

open Aeneas Aeneas.Std issy_lifecycle release.borrowed

attribute [local irreducible] Borrowed.replace_resource
attribute [local irreducible] Borrowed.resource_mut

theorem replace_exact {S R X : Type} (owner : U32) (state : S)
    (resource replacement : R) (capability : X) :
    runtime.Retiring0SBorrowed.replace_resource ⟨owner, state, ⟨resource, capability⟩, ()⟩ replacement =
      .ok (resource, ⟨owner, state, ⟨replacement, capability⟩, ()⟩, fun pending =>
        ⟨owner, state, ⟨pending.release.resource, capability⟩, ()⟩) := by
  simp [runtime.Retiring0SBorrowed.replace_resource,
    LifecycleResource.replace_exact resource replacement capability]

theorem resource_mut_exact {S R X : Type} (owner : U32) (state : S)
    (resource : R) (capability : X) :
    runtime.Retiring0SBorrowed.resource_mut ⟨owner, state, ⟨resource, capability⟩, ()⟩ =
      .ok (resource,
        fun next => runtime.Retiring.mk owner state ⟨next, capability⟩ (),
        fun pending => runtime.Retiring.mk owner state ⟨pending.release.resource, capability⟩ ()) := by
  simp only [runtime.Retiring0SBorrowed.resource_mut, LifecycleResource.resource_mut_exact]
  rfl

theorem wrap_released {S R X : Type} (owner : U32) (state : S) :
    runtime.Retiring.finish_result (T1 := R) (T2 := X) owner () (.Released state) =
      .ok (.Released state, fun _ => .Released state) := rfl

theorem wrap_retry {S R X : Type} (owner : U32) (state : S) (resource : R) (capability : X) :
    runtime.Retiring.finish_result owner () (.Retryable state ⟨resource, capability⟩) =
      .ok (.Retryable ⟨owner, state, ⟨resource, capability⟩, ()⟩, fun result =>
        .Retryable state ⟨match result with
          | .Retryable pending => pending.release.resource | _ => resource, capability⟩) := by
  simp [runtime.Retiring.finish_result]
  funext result
  cases result <;> rfl

theorem wrap_uncertain {S R X : Type} (owner : U32) (state : S) (resource : R) (capability : X) :
    runtime.Retiring.finish_result owner () (.Uncertain state ⟨resource, capability⟩) =
      .ok (.Uncertain ⟨owner, state, ⟨resource, capability⟩, ()⟩, fun result =>
        .Uncertain state ⟨match result with
          | .Uncertain pending => pending.release.resource | _ => resource, capability⟩) := by
  simp [runtime.Retiring.finish_result]
  funext result
  cases result <;> rfl

theorem wrap_mismatch {S R X : Type} (owner : U32) (state : S) (resource : R) (capability : X) :
    runtime.Retiring.finish_result owner () (.ReservationMismatch state ⟨resource, capability⟩) =
      .ok (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩, fun result =>
        .ReservationMismatch state ⟨match result with
          | .ReservationMismatch pending => pending.release.resource | _ => resource, capability⟩) := by
  simp [runtime.Retiring.finish_result]
  funext result
  cases result <;> rfl

attribute [local irreducible] runtime.Retiring.finish_result release.borrowed.finish

theorem released {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource after : R) (capability : X)
    (queued : Option protocol.Event)
    (attempted : operation.try_release capability resource = .ok (.Released, after)) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ =
      .ok (.Released state, fun _ => ⟨owner, state, ⟨after, capability⟩, ()⟩,
        ⟨match U32.checked_add owner 1#u32 with | none => .Exhausted | some next => .Free next,
          queued, ()⟩) := by
  simp [runtime.RetiringIdSBorrowed.try_finish_resource,
    LifecycleRetirement.released operation owner state resource after capability attempted,
    wrap_released]
  rfl

theorem retry {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource after : R) (capability remaining : X)
    (queued : Option protocol.Event)
    (attempted : operation.try_release capability resource = .ok (.Retryable remaining, after)) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ =
      .ok (.Retryable ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .Retryable pending => pending.release.resource | _ => after, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  simp [runtime.RetiringIdSBorrowed.try_finish_resource,
    LifecycleRetirement.retry operation owner state resource after capability remaining attempted,
    wrap_retry]

theorem uncertain {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource after : R) (capability remaining : X)
    (queued : Option protocol.Event)
    (attempted : operation.try_release capability resource = .ok (.Uncertain remaining, after)) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ =
      .ok (.Uncertain ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .Uncertain pending => pending.release.resource | _ => after, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  simp [runtime.RetiringIdSBorrowed.try_finish_resource,
    LifecycleRetirement.uncertain operation owner state resource after capability remaining attempted,
    wrap_uncertain]

theorem mismatch {S R X : Type} (operation : ReleaseResource X R)
    (slot : protocol.Slot) (owner : U32) (state : S) (resource : R) (capability : X)
    (queued : Option protocol.Event) (different : slot ≠ .Retiring owner) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨slot, queued, ()⟩ =
      .ok (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .ReservationMismatch pending => pending.release.resource | _ => resource, capability⟩, ()⟩,
        ⟨slot, queued, ()⟩) := by
  simp [runtime.RetiringIdSBorrowed.try_finish_resource,
    LifecycleRetirement.mismatch operation slot owner state resource capability different, wrap_mismatch]

theorem backend_failure {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource : R) (capability : X)
    (queued : Option protocol.Event) (error : Error)
    (attempted : operation.try_release capability resource = .fail error) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ = .fail error := by
  simp [runtime.RetiringIdSBorrowed.try_finish_resource,
    LifecycleRetirement.backend_failure operation owner state resource capability error attempted]

theorem divergence {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource : R) (capability : X)
    (queued : Option protocol.Event)
    (attempted : operation.try_release capability resource = .div) :
    runtime.RetiringIdSBorrowed.try_finish_resource operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ = .div := by
  simp [runtime.RetiringIdSBorrowed.try_finish_resource,
    LifecycleRetirement.divergence operation owner state resource capability attempted]

end Minerva.Verification.Issy.LifecycleRuntime

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.wrap_released' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.wrap_released

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.wrap_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.wrap_retry

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.wrap_uncertain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.wrap_uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.wrap_mismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.wrap_mismatch

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.released

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.retry

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.uncertain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.mismatch

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.backend_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.divergence

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.replace_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.replace_exact

/-- info: 'Minerva.Verification.Issy.LifecycleRuntime.resource_mut_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntime.resource_mut_exact
