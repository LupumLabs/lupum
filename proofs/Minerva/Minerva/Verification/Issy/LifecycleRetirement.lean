import Minerva.Verification.Issy.LifecycleRelease
import Minerva.Verification.Issy.LifecycleResource

/-! Borrowed retirement composes reservation, resource, and reclamation contracts. -/

namespace Minerva.Verification.Issy.LifecycleRetirement

open Aeneas Aeneas.Std issy_lifecycle protocol release borrowed
open Lifecycle LifecycleRelease

attribute [local irreducible] reservation_matches reclaim Borrowed.new Borrowed.try_release

theorem mismatch {S R X : Type} (operation : ReleaseResource X R)
    (slot : Slot) (owner : U32) (state : S) (resource : R) (capability : X)
    (different : slot ≠ .Retiring owner) :
    borrowed.finish operation slot owner state ⟨resource, capability⟩ =
      .ok (.ReservationMismatch state ⟨resource, capability⟩, fun result =>
        ⟨match result with | .ReservationMismatch _ pending => pending.resource | _ => resource,
          capability⟩, slot) := by
  simp [borrowed.finish, reservation_mismatch slot owner different]
  funext result
  rcases result with _ | ⟨_, pending⟩ | ⟨_, pending⟩ | ⟨_, value, cap⟩ <;> rfl

theorem released {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource after : R) (capability : X)
    (attempted : operation.try_release capability resource = .ok (.Released, after)) :
    borrowed.finish operation (.Retiring owner) owner state ⟨resource, capability⟩ =
      .ok (.Released state, fun _ => ⟨after, capability⟩,
        match U32.checked_add owner 1#u32 with | none => .Exhausted | some next => .Free next) := by
  simp [borrowed.finish, reservation_exact,
    LifecycleResource.released_exact operation resource after capability attempted, reclaim_exact]
  rfl

theorem retry {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource after : R) (capability remaining : X)
    (attempted : operation.try_release capability resource = .ok (.Retryable remaining, after)) :
    borrowed.finish operation (.Retiring owner) owner state ⟨resource, capability⟩ =
      .ok (.Retryable state ⟨after, remaining⟩, fun result =>
        ⟨match result with | .Retryable _ pending => pending.resource | _ => after, capability⟩,
        .Retiring owner) := by
  simp [borrowed.finish, reservation_exact,
    LifecycleResource.retry_exact operation resource after capability remaining attempted]
  funext result
  rcases result with _ | ⟨_, value, cap⟩ | ⟨_, pending⟩ | ⟨_, pending⟩ <;> rfl

theorem uncertain {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource after : R) (capability remaining : X)
    (attempted : operation.try_release capability resource = .ok (.Uncertain remaining, after)) :
    borrowed.finish operation (.Retiring owner) owner state ⟨resource, capability⟩ =
      .ok (.Uncertain state ⟨after, remaining⟩, fun result =>
        ⟨match result with | .Uncertain _ pending => pending.resource | _ => after, capability⟩,
        .Retiring owner) := by
  simp [borrowed.finish, reservation_exact,
    LifecycleResource.uncertain_exact operation resource after capability remaining attempted]
  funext result
  rcases result with _ | ⟨_, pending⟩ | ⟨_, value, cap⟩ | ⟨_, pending⟩ <;> rfl

theorem backend_failure {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource : R) (capability : X) (error : Error)
    (attempted : operation.try_release capability resource = .fail error) :
    borrowed.finish operation (.Retiring owner) owner state ⟨resource, capability⟩ = .fail error := by
  simp [borrowed.finish, reservation_exact,
    LifecycleResource.backend_failure operation resource capability error attempted]

theorem divergence {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource : R) (capability : X)
    (attempted : operation.try_release capability resource = .div) :
    borrowed.finish operation (.Retiring owner) owner state ⟨resource, capability⟩ = .div := by
  simp [borrowed.finish, reservation_exact,
    LifecycleResource.divergence operation resource capability attempted]

attribute [local irreducible] borrowed.finish

theorem released_requires_reservation {S R X : Type} (operation : ReleaseResource X R)
    (slot after : Slot) (owner : U32) (state returned : S) (resource : R) (capability : X)
    (back : Finish S (Borrowed R X) → Borrowed R X)
    (completed : borrowed.finish operation slot owner state ⟨resource, capability⟩ =
      .ok (.Released returned, back, after)) : slot = .Retiring owner := by
  by_cases reserved : slot = .Retiring owner
  · exact reserved
  · rw [mismatch operation slot owner state resource capability reserved] at completed
    cases completed

theorem reserved_spec {S R X : Type} (operation : ReleaseResource X R)
    (owner : U32) (state : S) (resource : R) (capability : X) (post : Attempt X × R → Prop)
    (attempted : WP.spec (operation.try_release capability resource) post) :
    WP.spec (borrowed.finish operation (.Retiring owner) owner state ⟨resource, capability⟩)
      (fun (result, back, slot) => match result with
        | .Released returned => returned = state ∧ post (.Released, (back result).resource) ∧
            slot = (match U32.checked_add owner 1#u32 with
              | none => .Exhausted | some next => .Free next)
        | .Retryable returned pending => returned = state ∧
            post (.Retryable pending.capability, pending.resource) ∧
            (back result).resource = pending.resource ∧ slot = .Retiring owner
        | .Uncertain returned pending => returned = state ∧
            post (.Uncertain pending.capability, pending.resource) ∧
            (back result).resource = pending.resource ∧ slot = .Retiring owner
        | .ReservationMismatch _ _ => False) := by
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
          rw [released operation owner state resource after capability observed]
          exact ⟨rfl, attempted, rfl⟩
      | Retryable remaining =>
          rw [retry operation owner state resource after capability remaining observed]
          exact ⟨rfl, attempted, rfl, rfl⟩
      | Uncertain remaining =>
          rw [uncertain operation owner state resource after capability remaining observed]
          exact ⟨rfl, attempted, rfl, rfl⟩

attribute [local irreducible]
  Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release

theorem finish_cell_reserved (owner target : U32) (ready : Bool) :
    finish_cell (.Retiring owner) owner target ready =
      .ok (true, match U32.checked_add owner 1#u32 with
        | none => .Exhausted | some next => .Free next, 0#u32) := by
  have completed (value : U32) := released
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    owner () value 0#u32 ⟨true⟩ (LifecycleResource.readiness_ready value)
  have deferred (value : U32) := retry
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    owner () value value ⟨false⟩ ⟨true⟩ (LifecycleResource.readiness_retry value)
  cases ready <;> simp [finish_cell, LifecycleResource.new_exact, completed, deferred]

theorem finish_cell_mismatch (slot : Slot) (owner target : U32) (ready : Bool)
    (different : slot ≠ .Retiring owner) :
    finish_cell slot owner target ready = .ok (false, slot, target) := by
  simp [finish_cell, LifecycleResource.new_exact,
    mismatch Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
      slot owner () target ⟨ready⟩ different]

end Minerva.Verification.Issy.LifecycleRetirement

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.mismatch

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.released

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.retry

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.uncertain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.divergence

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.released_requires_reservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.released_requires_reservation

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.reserved_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.reserved_spec

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.finish_cell_reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.finish_cell_reserved

/-- info: 'Minerva.Verification.Issy.LifecycleRetirement.finish_cell_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetirement.finish_cell_mismatch
