import Minerva.Verification.Issy.Lifecycle

/-! Owned release results compose with matching slot reclamation.
External release semantics and Rust's quarantine privacy remain separate obligations. -/

namespace Minerva.Verification.Issy.LifecycleRelease

open Aeneas Aeneas.Std issy_lifecycle protocol release Lifecycle

theorem reservation_exact (slot : Slot) (owner : U32) :
    reservation_matches slot owner = .ok (match slot with
      | .Retiring current => decide (current = owner) | _ => false) := by
  cases slot with
  | Retiring current =>
      by_cases same : current = owner <;> simp [reservation_matches, same]
  | Free _ => rfl
  | Active _ => rfl
  | Exhausted => rfl

attribute [local irreducible] reclaim reservation_matches

theorem reservation_mismatch (slot : Slot) (owner : U32)
    (different : slot ≠ .Retiring owner) :
    reservation_matches slot owner = .ok false := by
  cases slot <;> simp_all [reservation_exact]

theorem finish_mismatch {S X : Type} (capability : Release X)
    (slot : Slot) (owner : U32) (state : S) (resource : X)
    (different : slot ≠ .Retiring owner) :
    finish capability slot owner state resource =
      .ok (.ReservationMismatch state resource, slot) := by
  simp [finish, reservation_mismatch slot owner different]

theorem finish_reserved_eq {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource : X) :
    finish capability (.Retiring owner) owner state resource =
      Aeneas.Std.bind (capability.try_release resource) (fun result => .ok (match result with
        | .Released => (.Released state, match U32.checked_add owner 1#u32 with
            | none => .Exhausted | some next => .Free next)
        | .Retryable remaining => (.Retryable state remaining, .Retiring owner)
        | .Uncertain remaining => (.Uncertain state remaining, .Retiring owner))) := by
  cases attempted : capability.try_release resource with
  | fail error => simp [finish, reservation_exact, attempted]
  | div => simp [finish, reservation_exact, attempted]
  | ok result =>
      cases result <;> simp [finish, reservation_exact, attempted, reclaim_exact, Aeneas.Std.bind]
      rfl

theorem finish_retry {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource remaining : X)
    (attempted : capability.try_release resource = .ok (.Retryable remaining)) :
    finish capability (.Retiring owner) owner state resource =
      .ok (.Retryable state remaining, .Retiring owner) := by
  rw [finish_reserved_eq, attempted]
  rfl

theorem finish_uncertain {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource : X) (remaining : Quarantined X)
    (attempted : capability.try_release resource = .ok (.Uncertain remaining)) :
    finish capability (.Retiring owner) owner state resource =
      .ok (.Uncertain state remaining, .Retiring owner) := by
  rw [finish_reserved_eq, attempted]
  rfl

theorem finish_released {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource : X)
    (attempted : capability.try_release resource = .ok .Released) :
    finish capability (.Retiring owner) owner state resource =
      .ok (.Released state, match U32.checked_add owner 1#u32 with
        | none => .Exhausted | some next => .Free next) := by
  rw [finish_reserved_eq, attempted]
  rfl

theorem finish_released_requires_reservation {S X : Type} (capability : Release X)
    (slot after : Slot) (owner : U32) (state returned : S) (resource : X)
    (completed : finish capability slot owner state resource = .ok (.Released returned, after)) :
    slot = .Retiring owner := by
  by_cases reserved : slot = .Retiring owner
  · exact reserved
  · rw [finish_mismatch capability slot owner state resource reserved] at completed
    cases completed

theorem finish_reserved_spec {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource : X) (post : Attempt X → Prop)
    (attempted : WP.spec (capability.try_release resource) post) :
    WP.spec (finish capability (.Retiring owner) owner state resource) (fun (result, after) =>
      match result with
      | .Released returned => returned = state ∧ post .Released ∧
          after = (match U32.checked_add owner 1#u32 with
            | none => .Exhausted | some next => .Free next)
      | .Retryable returned remaining =>
          returned = state ∧ post (.Retryable remaining) ∧ after = .Retiring owner
      | .Uncertain returned remaining =>
          returned = state ∧ post (.Uncertain remaining) ∧ after = .Retiring owner
      | .ReservationMismatch _ _ => False) := by
  rw [finish_reserved_eq]
  apply WP.spec_bind attempted
  intro result verified
  cases result <;> exact ⟨rfl, verified, rfl⟩

theorem finish_backend_failure {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource : X) (error : Error)
    (attempted : capability.try_release resource = .fail error) :
    finish capability (.Retiring owner) owner state resource = .fail error := by
  rw [finish_reserved_eq, attempted]
  rfl

theorem finish_divergence {S X : Type} (capability : Release X)
    (owner : U32) (state : S) (resource : X)
    (attempted : capability.try_release resource = .div) :
    finish capability (.Retiring owner) owner state resource = .div := by
  rw [finish_reserved_eq, attempted]
  rfl

theorem second_released {A B : Type} (capability : Release B) (second : B)
    (attempted : capability.try_release second = .ok .Released) :
    Then.release_second A capability second = .ok .Released := by
  simp [Then.release_second, attempted]

theorem second_retry {A B : Type} (capability : Release B) (second remaining : B)
    (attempted : capability.try_release second = .ok (.Retryable remaining)) :
    Then.release_second A capability second = .ok (.Retryable ⟨.Second remaining⟩) := by
  simp [Then.release_second, attempted]

theorem second_uncertain {A B : Type} (capability : Release B) (second : B)
    (remaining : Quarantined B)
    (attempted : capability.try_release second = .ok (.Uncertain remaining)) :
    Then.release_second A capability second = .ok (.Uncertain ⟨.Second remaining⟩) := by
  simp [Then.release_second, attempted, Attempt.uncertain]

attribute [local irreducible] Then.release_second

theorem first_released {A B : Type} (firstCap : Release A) (secondCap : Release B)
    (first : A) (second : B) (attempted : firstCap.try_release first = .ok .Released) :
    Then.Insts.Issy_lifecycleReleaseRelease.try_release firstCap secondCap ⟨.First first second⟩ =
      Then.release_second A secondCap second := by
  simp [Then.Insts.Issy_lifecycleReleaseRelease.try_release, attempted]

theorem first_retry {A B : Type} (firstCap : Release A) (secondCap : Release B)
    (first remaining : A) (second : B)
    (attempted : firstCap.try_release first = .ok (.Retryable remaining)) :
    Then.Insts.Issy_lifecycleReleaseRelease.try_release firstCap secondCap ⟨.First first second⟩ =
      .ok (.Retryable ⟨.First remaining second⟩) := by
  simp [Then.Insts.Issy_lifecycleReleaseRelease.try_release, attempted, Then.new]

theorem first_uncertain {A B : Type} (firstCap : Release A) (secondCap : Release B)
    (first : A) (remaining : Quarantined A) (second : B)
    (attempted : firstCap.try_release first = .ok (.Uncertain remaining)) :
    Then.Insts.Issy_lifecycleReleaseRelease.try_release firstCap secondCap ⟨.First first second⟩ =
      .ok (.Uncertain ⟨.First remaining second⟩) := by
  simp [Then.Insts.Issy_lifecycleReleaseRelease.try_release, attempted, Then.new, Attempt.uncertain]

theorem resume_eq {A B : Type} (firstCap : Release A) (secondCap : Release B) (second : B) :
    Then.Insts.Issy_lifecycleReleaseRelease.try_release firstCap secondCap ⟨.Second second⟩ =
      Then.release_second A secondCap second := rfl

attribute [local irreducible] finish Then.Insts.Issy_lifecycleReleaseRelease.try_release

theorem finish_pair_retry {S A B : Type} (firstCap : Release A) (secondCap : Release B)
    (owner : U32) (state : S) (first : A) (second remaining : B)
    (firstDone : firstCap.try_release first = .ok .Released)
    (secondPending : secondCap.try_release second = .ok (.Retryable remaining)) :
    finish (Then.Insts.Issy_lifecycleReleaseRelease firstCap secondCap)
      (.Retiring owner) owner state ⟨.First first second⟩ =
      .ok (.Retryable state ⟨.Second remaining⟩, .Retiring owner) := by
  apply finish_retry
  change Then.Insts.Issy_lifecycleReleaseRelease.try_release _ _ _ = _
  rw [first_released firstCap secondCap first second firstDone]
  exact second_retry secondCap second remaining secondPending

theorem finish_pair_resume {S A B : Type} (firstCap : Release A) (secondCap : Release B)
    (owner : U32) (state : S) (remaining : B)
    (secondDone : secondCap.try_release remaining = .ok .Released) :
    finish (Then.Insts.Issy_lifecycleReleaseRelease firstCap secondCap)
      (.Retiring owner) owner state ⟨.Second remaining⟩ =
      .ok (.Released state, match U32.checked_add owner 1#u32 with
        | none => .Exhausted | some next => .Free next) := by
  apply finish_released
  change Then.Insts.Issy_lifecycleReleaseRelease.try_release _ _ _ = _
  rw [resume_eq]
  exact second_released secondCap remaining secondDone

end Minerva.Verification.Issy.LifecycleRelease

/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_mismatch
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_reserved_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_reserved_eq
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_retry
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_uncertain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_uncertain
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_released
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_released_requires_reservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_released_requires_reservation
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_reserved_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_reserved_spec
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_backend_failure
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_divergence
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.second_released' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.second_released
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.second_retry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.second_retry
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.second_uncertain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.second_uncertain
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.first_released' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.first_released
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.first_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.first_retry
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.first_uncertain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.first_uncertain
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.resume_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.resume_eq
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_pair_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_pair_retry
/-- info: 'Minerva.Verification.Issy.LifecycleRelease.finish_pair_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.finish_pair_resume

/-- info: 'Minerva.Verification.Issy.LifecycleRelease.reservation_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.reservation_exact

/-- info: 'Minerva.Verification.Issy.LifecycleRelease.reservation_mismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRelease.reservation_mismatch
