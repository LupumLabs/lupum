import Minerva.Verification.Issy.LifecycleRuntime

/-! A bounded retry preserves the generated restoration through an intervening write. -/

namespace Minerva.Verification.Issy.LifecycleRuntimeRetry

open Aeneas Aeneas.Std issy_lifecycle release.borrowed

attribute [local irreducible]
  runtime.RetiringIdSBorrowed.try_finish_resource
  runtime.Retiring0SBorrowed.resource_mut

theorem first_released {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource after : U32) (capability : X)
    (queued : Option protocol.Event) (replacement : U32)
    (attempted : operation.try_release capability resource = .ok (.Released, after)) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement =
      .ok (.Released state, fun _ => ⟨owner, state, ⟨after, capability⟩, ()⟩,
        ⟨match U32.checked_add owner 1#u32 with | none => .Exhausted | some next => .Free next,
          queued, ()⟩) := by
  simp [retry.finish_twice,
    LifecycleRuntime.released operation owner state resource after capability queued attempted]
  rfl


theorem first_uncertain {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource after : U32) (capability remaining : X)
    (queued : Option protocol.Event) (replacement : U32)
    (attempted : operation.try_release capability resource = .ok (.Uncertain remaining, after)) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement =
      .ok (.Uncertain ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .Uncertain pending => pending.release.resource | _ => after, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  simp [retry.finish_twice,
    LifecycleRuntime.uncertain operation owner state resource after capability remaining queued attempted]
  funext result
  cases result <;> rfl


theorem mismatch {S X : Type} (operation : ReleaseResource X U32)
    (slot : protocol.Slot) (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacement : U32) (different : slot ≠ .Retiring owner) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨slot, queued, ()⟩ replacement =
      .ok (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .ReservationMismatch pending => pending.release.resource | _ => resource, capability⟩, ()⟩,
        ⟨slot, queued, ()⟩) := by
  simp [retry.finish_twice,
    LifecycleRuntime.mismatch operation slot owner state resource capability queued different]
  funext result
  cases result <;> rfl


theorem first_backend_failure {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacement : U32) (error : Error)
    (attempted : operation.try_release capability resource = .fail error) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement = .fail error := by
  simp [retry.finish_twice,
    LifecycleRuntime.backend_failure operation owner state resource capability queued error attempted]

theorem first_divergence {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacement : U32)
    (attempted : operation.try_release capability resource = .div) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement = .div := by
  simp [retry.finish_twice,
    LifecycleRuntime.divergence operation owner state resource capability queued attempted]

theorem second_released {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource after : U32) (capability : X)
    (queued : Option protocol.Event) (replacement intermediate : U32) (pending : X)
    (first : operation.try_release capability resource = .ok (.Retryable pending, intermediate))
    (attempted : operation.try_release pending replacement = .ok (.Released, after)) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement =
      .ok (.Released state, fun _ => ⟨owner, state, ⟨after, capability⟩, ()⟩,
        ⟨match U32.checked_add owner 1#u32 with | none => .Exhausted | some next => .Free next,
          queued, ()⟩) := by
  simp [retry.finish_twice,
    LifecycleRuntime.retry operation owner state resource intermediate capability pending queued first,
    LifecycleRuntime.resource_mut_exact owner state intermediate pending,
    LifecycleRuntime.released operation owner state replacement after pending queued attempted]
  rfl


theorem second_retry {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource after : U32) (capability remaining : X)
    (queued : Option protocol.Event) (replacement intermediate : U32) (pending : X)
    (first : operation.try_release capability resource = .ok (.Retryable pending, intermediate))
    (attempted : operation.try_release pending replacement = .ok (.Retryable remaining, after)) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement =
      .ok (.Retryable ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .Retryable pending => pending.release.resource | _ => after, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  simp [retry.finish_twice,
    LifecycleRuntime.retry operation owner state resource intermediate capability pending queued first,
    LifecycleRuntime.resource_mut_exact owner state intermediate pending,
    LifecycleRuntime.retry operation owner state replacement after pending remaining queued attempted]
  funext result
  cases result <;> rfl


theorem second_uncertain {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource after : U32) (capability remaining : X)
    (queued : Option protocol.Event) (replacement intermediate : U32) (pending : X)
    (first : operation.try_release capability resource = .ok (.Retryable pending, intermediate))
    (attempted : operation.try_release pending replacement = .ok (.Uncertain remaining, after)) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement =
      .ok (.Uncertain ⟨owner, state, ⟨after, remaining⟩, ()⟩, fun result =>
        ⟨owner, state, ⟨match result with
          | .Uncertain pending => pending.release.resource | _ => after, capability⟩, ()⟩,
        ⟨.Retiring owner, queued, ()⟩) := by
  simp [retry.finish_twice,
    LifecycleRuntime.retry operation owner state resource intermediate capability pending queued first,
    LifecycleRuntime.resource_mut_exact owner state intermediate pending,
    LifecycleRuntime.uncertain operation owner state replacement after pending remaining queued attempted]
  funext result
  cases result <;> rfl


theorem second_backend_failure {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacement intermediate : U32) (pending : X)
    (first : operation.try_release capability resource = .ok (.Retryable pending, intermediate)) (error : Error)
    (attempted : operation.try_release pending replacement = .fail error) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement = .fail error := by
  simp [retry.finish_twice,
    LifecycleRuntime.retry operation owner state resource intermediate capability pending queued first,
    LifecycleRuntime.resource_mut_exact owner state intermediate pending,
    LifecycleRuntime.backend_failure operation owner state replacement pending queued error attempted]

theorem second_divergence {S X : Type} (operation : ReleaseResource X U32)
    (owner : U32) (state : S) (resource : U32) (capability : X)
    (queued : Option protocol.Event) (replacement intermediate : U32) (pending : X)
    (first : operation.try_release capability resource = .ok (.Retryable pending, intermediate))
    (attempted : operation.try_release pending replacement = .div) :
    retry.finish_twice operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ ⟨.Retiring owner, queued, ()⟩ replacement = .div := by
  simp [retry.finish_twice,
    LifecycleRuntime.retry operation owner state resource intermediate capability pending queued first,
    LifecycleRuntime.resource_mut_exact owner state intermediate pending,
    LifecycleRuntime.divergence operation owner state replacement pending queued attempted]

end Minerva.Verification.Issy.LifecycleRuntimeRetry

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.first_released' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.first_released

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.first_uncertain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.first_uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.mismatch

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.first_backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.first_backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.first_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.first_divergence

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.second_released' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.second_released

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.second_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.second_retry

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.second_uncertain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.second_uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.second_backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.second_backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeRetry.second_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeRetry.second_divergence
