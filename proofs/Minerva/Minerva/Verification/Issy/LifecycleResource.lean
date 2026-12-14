import Minerva.Verification.Issy.AeneasSpec
import Minerva.Verification.Issy.LifecycleLease

/-! Explicit resource contracts retain the generated borrow restoration.
Rust's private owner supplies native borrow association and quarantine access. -/

namespace Minerva.Verification.Issy.LifecycleResource

open Aeneas Aeneas.Std issy_lifecycle release release.borrowed

theorem new_exact {R X : Type} (resource : R) (capability : X) :
    Borrowed.new resource capability = .ok (⟨resource, capability⟩, Borrowed.resource) := rfl

theorem replace_exact {R X : Type} (resource replacement : R) (capability : X) :
    Borrowed.replace_resource ⟨resource, capability⟩ replacement =
      .ok (resource, ⟨replacement, capability⟩, fun owner => ⟨owner.resource, capability⟩) := rfl

theorem resource_mut_exact {R X : Type} (resource : R) (capability : X) :
    Borrowed.resource_mut ⟨resource, capability⟩ =
      .ok (resource, fun next => Borrowed.mk next capability,
        fun owner => Borrowed.mk owner.resource capability) := rfl

theorem released_exact {R X : Type} (operation : ReleaseResource X R)
    (resource after : R) (capability : X)
    (attempted : operation.try_release capability resource = .ok (.Released, after)) :
    Borrowed.try_release operation ⟨resource, capability⟩ =
      .ok (.Released, fun _ => ⟨after, capability⟩) := by
  simp [Borrowed.try_release, attempted]

theorem retry_exact {R X : Type} (operation : ReleaseResource X R)
    (resource after : R) (capability remaining : X)
    (attempted : operation.try_release capability resource = .ok (.Retryable remaining, after)) :
    Borrowed.try_release operation ⟨resource, capability⟩ =
      .ok (.Retryable ⟨after, remaining⟩, fun outcome =>
        ⟨match outcome with | .Retryable owner => owner.resource | _ => after, capability⟩) := by
  simp [Borrowed.try_release, attempted]
  funext outcome
  rcases outcome with _ | ⟨value, capability⟩ | remaining <;> rfl

theorem uncertain_exact {R X : Type} (operation : ReleaseResource X R)
    (resource after : R) (capability remaining : X)
    (attempted : operation.try_release capability resource = .ok (.Uncertain remaining, after)) :
    Borrowed.try_release operation ⟨resource, capability⟩ =
      .ok (.Uncertain ⟨after, remaining⟩, fun outcome =>
        ⟨match outcome with | .Uncertain owner => owner.resource | _ => after, capability⟩) := by
  simp [Borrowed.try_release, attempted]
  funext outcome
  rcases outcome with _ | remaining | ⟨value, capability⟩ <;> rfl

theorem backend_failure {R X : Type} (operation : ReleaseResource X R)
    (resource : R) (capability : X) (error : Error)
    (attempted : operation.try_release capability resource = .fail error) :
    Borrowed.try_release operation ⟨resource, capability⟩ = .fail error := by
  simp [Borrowed.try_release, attempted]

theorem divergence {R X : Type} (operation : ReleaseResource X R)
    (resource : R) (capability : X)
    (attempted : operation.try_release capability resource = .div) :
    Borrowed.try_release operation ⟨resource, capability⟩ = .div := by
  simp [Borrowed.try_release, attempted]

attribute [local irreducible] Borrowed.new Borrowed.try_release

theorem attempt_spec {R X : Type} (operation : ReleaseResource X R)
    (resource : R) (capability : X) (post : Attempt X × R → Prop)
    (attempted : WP.spec (operation.try_release capability resource) post) :
    WP.spec (Borrowed.try_release operation ⟨resource, capability⟩) (fun (outcome, back) =>
      match outcome with
      | .Released => post (.Released, (back outcome).resource)
      | .Retryable owner => post (.Retryable owner.capability, owner.resource) ∧
          (back outcome).resource = owner.resource
      | .Uncertain owner => post (.Uncertain owner.capability, owner.resource) ∧
          (back outcome).resource = owner.resource) := by
  cases observed : operation.try_release capability resource with
  | fail error =>
      rw [observed] at attempted
      exact False.elim attempted
  | div =>
      rw [observed] at attempted
      exact False.elim attempted
  | ok result =>
      rw [observed] at attempted
      rcases result with ⟨outcome, after⟩
      cases outcome with
      | Released =>
          rw [released_exact operation resource after capability observed]
          exact attempted
      | Retryable remaining =>
          rw [retry_exact operation resource after capability remaining observed]
          exact ⟨attempted, rfl⟩
      | Uncertain remaining =>
          rw [uncertain_exact operation resource after capability remaining observed]
          exact ⟨attempted, rfl⟩

theorem readiness_ready (resource : U32) :
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release
      ⟨true⟩ resource = .ok (.Released, 0#u32) := rfl

theorem readiness_retry (resource : U32) :
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release
      ⟨false⟩ resource = .ok (.Retryable ⟨true⟩, resource) := rfl

attribute [local irreducible]
  Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release

theorem release_cell_exact (target : U32) (ready : Bool) :
    release_cell target ready = .ok (true, 0#u32) := by
  have completed (value : U32) := released_exact
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    value 0#u32 ⟨true⟩ (readiness_ready value)
  have deferred (value : U32) := retry_exact
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    value value ⟨false⟩ ⟨true⟩ (readiness_retry value)
  cases ready <;> simp [release_cell, new_exact, completed, deferred]

attribute [local irreducible] release_cell lease.release_with_retry

theorem release_cell_matches_lease (target : U32) (ready : Bool) :
    release_cell target ready = lease.release_with_retry target ready := by
  rw [release_cell_exact, LifecycleLease.release_with_retry_exact]

end Minerva.Verification.Issy.LifecycleResource

/-- info: 'Minerva.Verification.Issy.LifecycleResource.new_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.new_exact

/-- info: 'Minerva.Verification.Issy.LifecycleResource.released_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.released_exact

/-- info: 'Minerva.Verification.Issy.LifecycleResource.retry_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.retry_exact

/-- info: 'Minerva.Verification.Issy.LifecycleResource.uncertain_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.uncertain_exact

/-- info: 'Minerva.Verification.Issy.LifecycleResource.backend_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleResource.divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.divergence

/-- info: 'Minerva.Verification.Issy.LifecycleResource.attempt_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.attempt_spec

/-- info: 'Minerva.Verification.Issy.LifecycleResource.readiness_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.readiness_ready

/-- info: 'Minerva.Verification.Issy.LifecycleResource.readiness_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.readiness_retry

/-- info: 'Minerva.Verification.Issy.LifecycleResource.release_cell_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.release_cell_exact

/-- info: 'Minerva.Verification.Issy.LifecycleResource.release_cell_matches_lease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.release_cell_matches_lease

/-- info: 'Minerva.Verification.Issy.LifecycleResource.replace_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.replace_exact

/-- info: 'Minerva.Verification.Issy.LifecycleResource.resource_mut_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResource.resource_mut_exact
