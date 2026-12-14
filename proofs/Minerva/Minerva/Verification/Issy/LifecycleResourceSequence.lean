import Minerva.Verification.Issy.LifecycleRetirement

/-! Sequential providers preserve intermediate resource state and unfinished ownership.
Retirement callers reuse provider equations with their implementation bodies closed. -/

namespace Minerva.Verification.Issy.LifecycleResourceSequence

open Aeneas Aeneas.Std issy_lifecycle protocol release borrowed

theorem second_released {A B R : Type} (operation : ReleaseResource B R)
    (second : B) (resource after : R)
    (attempted : operation.try_release second resource = .ok (.Released, after)) :
    borrowed.Then.release_second_resource A operation second resource =
      .ok (.Released, after) := by
  simp [borrowed.Then.release_second_resource, attempted]

theorem second_retry {A B R : Type} (operation : ReleaseResource B R)
    (second remaining : B) (resource after : R)
    (attempted : operation.try_release second resource = .ok (.Retryable remaining, after)) :
    borrowed.Then.release_second_resource A operation second resource =
      .ok (.Retryable ⟨.Second remaining⟩, after) := by
  simp [borrowed.Then.release_second_resource, attempted]

theorem second_uncertain {A B R : Type} (operation : ReleaseResource B R)
    (second remaining : B) (resource after : R)
    (attempted : operation.try_release second resource = .ok (.Uncertain remaining, after)) :
    borrowed.Then.release_second_resource A operation second resource =
      .ok (.Uncertain ⟨.Second remaining⟩, after) := by
  simp [borrowed.Then.release_second_resource, attempted, Attempt.uncertain]

theorem second_backend_failure {A B R : Type} (operation : ReleaseResource B R)
    (second : B) (resource : R) (error : Error)
    (attempted : operation.try_release second resource = .fail error) :
    borrowed.Then.release_second_resource A operation second resource = .fail error := by
  simp [borrowed.Then.release_second_resource, attempted]

theorem second_divergence {A B R : Type} (operation : ReleaseResource B R)
    (second : B) (resource : R)
    (attempted : operation.try_release second resource = .div) :
    borrowed.Then.release_second_resource A operation second resource = .div := by
  simp [borrowed.Then.release_second_resource, attempted]

attribute [local irreducible] borrowed.Then.release_second_resource

theorem first_released {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first : A) (second : B) (resource intermediate : R)
    (attempted : firstOp.try_release first resource = .ok (.Released, intermediate)) :
    Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource =
      borrowed.Then.release_second_resource A secondOp second intermediate := by
  simp [Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release, attempted]

theorem first_retry {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first remaining : A) (second : B) (resource after : R)
    (attempted : firstOp.try_release first resource = .ok (.Retryable remaining, after)) :
    Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource =
      .ok (.Retryable ⟨.First remaining second⟩, after) := by
  simp [Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release, attempted, Then.new]

theorem first_uncertain {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first remaining : A) (second : B) (resource after : R)
    (attempted : firstOp.try_release first resource = .ok (.Uncertain remaining, after)) :
    Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource =
      .ok (.Uncertain ⟨.First remaining second⟩, after) := by
  simp [Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release,
    attempted, Then.new, Attempt.uncertain]

theorem first_backend_failure {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first : A) (second : B) (resource : R) (error : Error)
    (attempted : firstOp.try_release first resource = .fail error) :
    Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource = .fail error := by
  simp [Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release, attempted]

theorem first_divergence {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first : A) (second : B) (resource : R)
    (attempted : firstOp.try_release first resource = .div) :
    Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource = .div := by
  simp [Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release, attempted]

theorem resume_eq {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (second : B) (resource : R) :
    Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.Second second⟩ resource =
      borrowed.Then.release_second_resource A secondOp second resource := rfl

attribute [local irreducible]
  Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release borrowed.finish

theorem finish_pair_retry {S A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (owner : U32) (state : S) (first : A) (second remaining : B)
    (resource intermediate after : R)
    (firstDone : firstOp.try_release first resource = .ok (.Released, intermediate))
    (secondPending : secondOp.try_release second intermediate = .ok (.Retryable remaining, after)) :
    borrowed.finish (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
      (.Retiring owner) owner state ⟨resource, ⟨.First first second⟩⟩ =
      .ok (.Retryable state ⟨after, ⟨.Second remaining⟩⟩, fun result =>
        ⟨match result with | .Retryable _ pending => pending.resource | _ => after,
          ⟨.First first second⟩⟩, .Retiring owner) := by
  have attempted :
      Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
        firstOp secondOp ⟨.First first second⟩ resource =
        .ok (.Retryable ⟨.Second remaining⟩, after) := by
    rw [first_released firstOp secondOp first second resource intermediate firstDone]
    exact second_retry secondOp second remaining intermediate after secondPending
  rw [LifecycleRetirement.retry
    (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
    owner state resource after ⟨.First first second⟩ ⟨.Second remaining⟩ attempted]
  congr 1
  simp only [Prod.mk.injEq, true_and, and_true]
  funext result
  cases result <;> rfl

theorem finish_pair_uncertain {S A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (owner : U32) (state : S) (first : A) (second remaining : B)
    (resource intermediate after : R)
    (firstDone : firstOp.try_release first resource = .ok (.Released, intermediate))
    (secondPending : secondOp.try_release second intermediate = .ok (.Uncertain remaining, after)) :
    borrowed.finish (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
      (.Retiring owner) owner state ⟨resource, ⟨.First first second⟩⟩ =
      .ok (.Uncertain state ⟨after, ⟨.Second remaining⟩⟩, fun result =>
        ⟨match result with | .Uncertain _ pending => pending.resource | _ => after,
          ⟨.First first second⟩⟩, .Retiring owner) := by
  have attempted :
      Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
        firstOp secondOp ⟨.First first second⟩ resource =
        .ok (.Uncertain ⟨.Second remaining⟩, after) := by
    rw [first_released firstOp secondOp first second resource intermediate firstDone]
    exact second_uncertain secondOp second remaining intermediate after secondPending
  rw [LifecycleRetirement.uncertain
    (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
    owner state resource after ⟨.First first second⟩ ⟨.Second remaining⟩ attempted]
  congr 1
  simp only [Prod.mk.injEq, true_and, and_true]
  funext result
  cases result <;> rfl

theorem finish_pair_resume {S A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (owner : U32) (state : S) (remaining : B) (resource after : R)
    (secondDone : secondOp.try_release remaining resource = .ok (.Released, after)) :
    borrowed.finish (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
      (.Retiring owner) owner state ⟨resource, ⟨.Second remaining⟩⟩ =
      .ok (.Released state, fun _ => ⟨after, ⟨.Second remaining⟩⟩,
        match U32.checked_add owner 1#u32 with | none => .Exhausted | some next => .Free next) := by
  apply LifecycleRetirement.released
  change Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release _ _ _ _ = _
  rw [resume_eq]
  exact second_released secondOp remaining resource after secondDone

theorem finish_pair_backend_failure {S A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (owner : U32) (state : S) (first : A) (second : B)
    (resource intermediate : R) (error : Error)
    (firstDone : firstOp.try_release first resource = .ok (.Released, intermediate))
    (secondFailed : secondOp.try_release second intermediate = .fail error) :
    borrowed.finish (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
      (.Retiring owner) owner state ⟨resource, ⟨.First first second⟩⟩ = .fail error := by
  apply LifecycleRetirement.backend_failure
  change Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release _ _ _ _ = _
  rw [first_released firstOp secondOp first second resource intermediate firstDone]
  exact second_backend_failure secondOp second intermediate error secondFailed

theorem finish_pair_divergence {S A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (owner : U32) (state : S) (first : A) (second : B) (resource intermediate : R)
    (firstDone : firstOp.try_release first resource = .ok (.Released, intermediate))
    (secondDiverged : secondOp.try_release second intermediate = .div) :
    borrowed.finish (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
      (.Retiring owner) owner state ⟨resource, ⟨.First first second⟩⟩ = .div := by
  apply LifecycleRetirement.divergence
  change Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release _ _ _ _ = _
  rw [first_released firstOp secondOp first second resource intermediate firstDone]
  exact second_divergence secondOp second intermediate secondDiverged

theorem second_spec {A B R : Type} (operation : ReleaseResource B R)
    (second : B) (resource : R) (post : Attempt (Then A B) × R → Prop)
    (attempted : WP.spec (operation.try_release second resource) (fun (outcome, after) =>
      post (match outcome with
        | .Released => .Released
        | .Retryable remaining => .Retryable ⟨.Second remaining⟩
        | .Uncertain remaining => .Uncertain ⟨.Second remaining⟩, after))) :
    WP.spec (borrowed.Then.release_second_resource A operation second resource) post := by
  cases observed : operation.try_release second resource with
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
          rw [second_released operation second resource after observed]
          exact attempted
      | Retryable remaining =>
          rw [second_retry operation second remaining resource after observed]
          exact attempted
      | Uncertain remaining =>
          rw [second_uncertain operation second remaining resource after observed]
          exact attempted

theorem first_spec {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first : A) (second : B) (resource : R) (post : Attempt (Then A B) × R → Prop)
    (attempted : WP.spec (firstOp.try_release first resource) (fun (outcome, after) =>
      match outcome with
      | .Released => WP.spec (secondOp.try_release second after) (fun (outcome, final) =>
          post (match outcome with
            | .Released => .Released
            | .Retryable remaining => .Retryable ⟨.Second remaining⟩
            | .Uncertain remaining => .Uncertain ⟨.Second remaining⟩, final))
      | .Retryable remaining => post (.Retryable ⟨.First remaining second⟩, after)
      | .Uncertain remaining => post (.Uncertain ⟨.First remaining second⟩, after))) :
    WP.spec (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource) post := by
  cases observed : firstOp.try_release first resource with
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
          rw [first_released firstOp secondOp first second resource after observed]
          exact second_spec secondOp second after post attempted
      | Retryable remaining =>
          rw [first_retry firstOp secondOp first remaining second resource after observed]
          exact attempted
      | Uncertain remaining =>
          rw [first_uncertain firstOp secondOp first remaining second resource after observed]
          exact attempted

theorem resume_spec {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (second : B) (resource : R) (post : Attempt (Then A B) × R → Prop)
    (attempted : WP.spec (secondOp.try_release second resource) (fun (outcome, after) =>
      post (match outcome with
        | .Released => .Released
        | .Retryable remaining => .Retryable ⟨.Second remaining⟩
        | .Uncertain remaining => .Uncertain ⟨.Second remaining⟩, after))) :
    WP.spec (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.Second second⟩ resource) post := by
  rw [resume_eq]
  exact second_spec secondOp second resource post attempted

theorem first_state_spec {A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (first : A) (second : B) (resource : R) (invariant : R → Prop)
    (firstPreserves : WP.spec (firstOp.try_release first resource)
      (fun result => invariant result.2))
    (secondPreserves : ∀ value, invariant value →
      WP.spec (secondOp.try_release second value) (fun result => invariant result.2)) :
    WP.spec (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource.try_release
      firstOp secondOp ⟨.First first second⟩ resource) (fun result => invariant result.2) := by
  apply first_spec
  apply AeneasSpec.consequence firstPreserves
  rintro ⟨outcome, after⟩ valid
  cases outcome with
  | Released =>
      apply AeneasSpec.consequence (secondPreserves after valid)
      rintro ⟨outcome, final⟩ preserved
      exact preserved
  | Retryable _ => exact valid
  | Uncertain _ => exact valid

theorem finish_pair_state_spec {S A B R : Type}
    (firstOp : ReleaseResource A R) (secondOp : ReleaseResource B R)
    (owner : U32) (state : S) (first : A) (second : B) (resource : R)
    (invariant : R → Prop)
    (firstPreserves : WP.spec (firstOp.try_release first resource)
      (fun result => invariant result.2))
    (secondPreserves : ∀ value, invariant value →
      WP.spec (secondOp.try_release second value) (fun result => invariant result.2)) :
    WP.spec (borrowed.finish
      (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
      (.Retiring owner) owner state ⟨resource, ⟨.First first second⟩⟩)
      (fun (result, back, _) => invariant (back result).resource) := by
  have sequencePreserves := first_state_spec firstOp secondOp first second resource
    invariant firstPreserves secondPreserves
  apply AeneasSpec.consequence (LifecycleRetirement.reserved_spec
    (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource firstOp secondOp)
    owner state resource ⟨.First first second⟩ (fun result => invariant result.2) sequencePreserves)
  rintro ⟨result, back, slot⟩ verified
  cases result with
  | Released returned => exact verified.2.1
  | Retryable returned pending =>
      change invariant (back (.Retryable returned pending)).resource
      rw [verified.2.2.1]
      exact verified.2.1
  | Uncertain returned pending =>
      change invariant (back (.Uncertain returned pending)).resource
      rw [verified.2.2.1]
      exact verified.2.1
  | ReservationMismatch _ _ => exact False.elim verified

attribute [local irreducible]
  Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release

theorem finish_readiness_pair_state {S : Type}
    (owner : U32) (state : S) (target : U32) (ready : Bool) :
    WP.spec (borrowed.finish
      (Then.Insts.Issy_lifecycleReleaseBorrowedReleaseResource
        Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
        Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32)
      (.Retiring owner) owner state ⟨target, ⟨.First ⟨true⟩ ⟨ready⟩⟩⟩)
      (fun (result, back, _) => (back result).resource = 0#u32) := by
  have firstValid := AeneasSpec.consequence
    (AeneasSpec.of_eq_ok (LifecycleResource.readiness_ready target))
    (fun result same => congrArg Prod.snd same)
  have secondValid (value : U32) (cleared : value = 0#u32) :
      WP.spec
        (Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release ⟨ready⟩ value)
        (fun result => result.2 = 0#u32) := by
    exact match ready with
    | false => AeneasSpec.consequence
        (AeneasSpec.of_eq_ok (LifecycleResource.readiness_retry value))
        (fun result same => (congrArg Prod.snd same).trans cleared)
    | true => AeneasSpec.consequence
        (AeneasSpec.of_eq_ok (LifecycleResource.readiness_ready value))
        (fun result same => congrArg Prod.snd same)
  exact finish_pair_state_spec
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
    owner state ⟨true⟩ ⟨ready⟩ target (fun value => value = 0#u32) firstValid secondValid

end Minerva.Verification.Issy.LifecycleResourceSequence

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.second_released' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.second_released

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.second_retry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.second_retry

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.second_uncertain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.second_uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.second_backend_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.second_backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.second_divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.second_divergence

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_released' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_released

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_retry

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_uncertain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_backend_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_divergence

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.resume_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.resume_eq

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_retry

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_uncertain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_uncertain

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_resume

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_backend_failure

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_divergence

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.second_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.second_spec

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_spec

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.resume_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.resume_spec

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.first_state_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.first_state_spec

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_state_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_pair_state_spec

/-- info: 'Minerva.Verification.Issy.LifecycleResourceSequence.finish_readiness_pair_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleResourceSequence.finish_readiness_pair_state
