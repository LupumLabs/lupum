import Issy.Lifecycle.Bounds
import Minerva.Verification.Issy.LifecycleResource

/-! Complete generated bounds returns. Native loans remain Rust's protection boundary. -/

namespace Minerva.Verification.Issy.BoundsObservation

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed

def Valid (resource : Bounds) : Prop := resource.pair.left ≤ resource.pair.right

def Ordered (value : BoundsSnapshot) : Prop := value.lower ≤ value.upper

def snapshot (resource : Bounds) : BoundsSnapshot :=
  ⟨resource.pair.left, resource.pair.right⟩

def next (resource : Bounds) (lower upper : U32) (policy : Bool) : Bounds :=
  if policy then
    if lower ≤ upper then ⟨⟨lower, upper⟩⟩ else resource
  else resource

def outcome (resource : Bounds) (lower upper : U32) (policy : Bool) :
    core.result.Result U32 BoundsRefusal :=
  if policy then
    if lower ≤ upper then .Ok resource.pair.left else .Err ⟨resource.pair.left⟩
  else .Err ⟨resource.pair.left⟩

def renewal (resource : Bounds) (lower upper : U32) (policy : Bool) : BoundsRenewal :=
  ⟨snapshot resource, outcome resource lower upper policy,
    snapshot (next resource lower upper policy)⟩

def restore {X : Type} (owner : Borrowed Bounds X) : Borrowed Bounds X → Borrowed Bounds X :=
  fun returned => ⟨returned.resource, owner.capability⟩

abbrev Returned (X : Type) :=
  BoundsRenewal × Borrowed Bounds X × (Borrowed Bounds X → Borrowed Bounds X)

def complete {X : Type} (owner : Borrowed Bounds X) (lower upper : U32) (policy : Bool) :
    Returned X :=
  ⟨renewal owner.resource lower upper policy,
    ⟨next owner.resource lower upper policy, owner.capability⟩, restore owner⟩

theorem lower_exact (resource : Bounds) :
    Bounds.lower resource = .ok resource.pair.left := rfl

theorem upper_exact (resource : Bounds) :
    Bounds.upper resource = .ok resource.pair.right := rfl

theorem constructor_exact (lower upper : U32) :
    Bounds.new lower upper = .ok
      (if lower ≤ upper then .Ok ⟨⟨lower, upper⟩⟩ else .Err ⟨lower, upper⟩) := by
  by_cases ordered : lower ≤ upper <;>
    simp [Bounds.new, bounds_contract.try_bounds, ordered]

theorem constructed_valid (lower upper : U32) (resource : Bounds)
    (returned : Bounds.new lower upper = .ok (.Ok resource)) : Valid resource := by
  rw [constructor_exact] at returned
  by_cases ordered : lower ≤ upper
  · simp [ordered] at returned
    subst resource
    exact ordered
  · simp [ordered] at returned

theorem observe_exact {X : Type} (owner : Borrowed Bounds X) :
    observe owner = .ok (owner.resource, owner, restore owner) := by
  cases owner
  rfl

theorem try_update_exact (resource : Bounds) (lower upper : U32) (policy : Bool) :
    Bounds.try_update resource lower upper policy =
      .ok (outcome resource lower upper policy, next resource lower upper policy) := by
  cases policy <;> by_cases ordered : lower ≤ upper <;>
    simp [Bounds.try_update, bounds_contract.try_bounds, outcome, next, ordered]

theorem update_exact {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) :
    update owner lower upper policy = .ok
      (outcome owner.resource lower upper policy,
        ⟨next owner.resource lower upper policy, owner.capability⟩, restore owner) := by
  cases owner
  simp [update, LifecycleResource.resource_mut_exact, try_update_exact]
  rfl

theorem caller_exact {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) :
    observe_update_observe owner lower upper policy = .ok (complete owner lower upper policy) := by
  simp only [observe_update_observe, observe_exact, lower_exact, upper_exact,
    update_exact]
  rfl

theorem returned_exact {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) (returned : Returned X)
    (actual : observe_update_observe owner lower upper policy = .ok returned) :
    returned = complete owner lower upper policy := by
  rw [caller_exact] at actual
  exact Result.ok.inj actual.symm

theorem next_valid (resource : Bounds) (valid : Valid resource)
    (lower upper : U32) (policy : Bool) : Valid (next resource lower upper policy) := by
  cases policy <;> by_cases ordered : lower ≤ upper <;>
    simp [next, Valid, ordered] <;> assumption

theorem renewed_ordered {X : Type} (owner : Borrowed Bounds X) (valid : Valid owner.resource)
    (lower upper : U32) (policy : Bool) (returned : Returned X)
    (actual : observe_update_observe owner lower upper policy = .ok returned) :
    Ordered returned.1.before ∧ Ordered returned.1.after := by
  rw [returned_exact owner lower upper policy returned actual]
  exact ⟨valid, next_valid owner.resource valid lower upper policy⟩

theorem returned_readback {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) (returned : Returned X)
    (actual : observe_update_observe owner lower upper policy = .ok returned) :
    returned.1.after = snapshot returned.2.1.resource ∧
      returned.2.1.capability = owner.capability ∧
      returned.2.2 returned.2.1 = returned.2.1 := by
  rw [returned_exact owner lower upper policy returned actual]
  exact ⟨rfl, rfl, rfl⟩

theorem restoration_exact {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) (returned : Returned X)
    (actual : observe_update_observe owner lower upper policy = .ok returned)
    (later : Borrowed Bounds X) :
    returned.2.2 later = ⟨later.resource, owner.capability⟩ := by
  rw [returned_exact owner lower upper policy returned actual]
  rfl

theorem accepted_exact {X : Type} (owner : Borrowed Bounds X) (lower upper : U32)
    (ordered : lower ≤ upper) :
    observe_update_observe owner lower upper true = .ok
      (⟨snapshot owner.resource, .Ok owner.resource.pair.left, ⟨lower, upper⟩⟩,
        ⟨⟨⟨lower, upper⟩⟩, owner.capability⟩, restore owner) := by
  rw [caller_exact]
  simp [complete, renewal, outcome, next, snapshot, ordered]

theorem policy_refusal_exact {X : Type} (owner : Borrowed Bounds X) (lower upper : U32) :
    observe_update_observe owner lower upper false = .ok
      (⟨snapshot owner.resource, .Err ⟨owner.resource.pair.left⟩, snapshot owner.resource⟩,
        owner, restore owner) := by
  rw [caller_exact]
  rfl

theorem unordered_refusal_exact {X : Type} (owner : Borrowed Bounds X) (lower upper : U32)
    (unordered : ¬ lower ≤ upper) :
    observe_update_observe owner lower upper true = .ok
      (⟨snapshot owner.resource, .Err ⟨owner.resource.pair.left⟩, snapshot owner.resource⟩,
        owner, restore owner) := by
  rw [caller_exact]
  simp [complete, renewal, outcome, next, unordered]

theorem normal_total {X : Type} (owner : Borrowed Bounds X) (lower upper : U32) (policy : Bool) :
    ∃ returned, observe_update_observe owner lower upper policy = .ok returned :=
  ⟨complete owner lower upper policy, caller_exact owner lower upper policy⟩

/-- Refinement retains this actual return, including its owner and restoration function. -/
theorem refined_return {X : Type} (owner : Borrowed Bounds X) (valid : Valid owner.resource)
    (lower upper : U32) (policy : Bool) (returned : Returned X)
    (actual : observe_update_observe owner lower upper policy = .ok returned) :
    ∃ certified : {value : Returned X // value = complete owner lower upper policy ∧
        Ordered value.1.before ∧ Ordered value.1.after}, certified.val = returned :=
  ⟨⟨returned, returned_exact owner lower upper policy returned actual,
    renewed_ordered owner valid lower upper policy returned actual⟩, rfl⟩

theorem no_backend_failure {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) (error : Error) :
    observe_update_observe owner lower upper policy ≠ .fail error := by
  rw [caller_exact]
  intro impossible
  cases impossible

theorem no_divergence {X : Type} (owner : Borrowed Bounds X)
    (lower upper : U32) (policy : Bool) :
    observe_update_observe owner lower upper policy ≠ .div := by
  rw [caller_exact]
  intro impossible
  cases impossible

end Minerva.Verification.Issy.BoundsObservation

/-- info: 'Minerva.Verification.Issy.BoundsObservation.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.Valid

/-- info: 'Minerva.Verification.Issy.BoundsObservation.Ordered' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.Ordered

/-- info: 'Minerva.Verification.Issy.BoundsObservation.snapshot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.snapshot

/-- info: 'Minerva.Verification.Issy.BoundsObservation.next' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.next

/-- info: 'Minerva.Verification.Issy.BoundsObservation.outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.outcome

/-- info: 'Minerva.Verification.Issy.BoundsObservation.renewal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.renewal

/-- info: 'Minerva.Verification.Issy.BoundsObservation.restore' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.restore

/-- info: 'Minerva.Verification.Issy.BoundsObservation.Returned' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.Returned

/-- info: 'Minerva.Verification.Issy.BoundsObservation.complete' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.complete

/-- info: 'Minerva.Verification.Issy.BoundsObservation.lower_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.lower_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.upper_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.upper_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.constructor_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.constructor_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.constructed_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.constructed_valid

/-- info: 'Minerva.Verification.Issy.BoundsObservation.observe_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.observe_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.try_update_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.try_update_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.update_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.update_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.caller_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.caller_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.returned_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.returned_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.next_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.next_valid

/-- info: 'Minerva.Verification.Issy.BoundsObservation.renewed_ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.renewed_ordered

/-- info: 'Minerva.Verification.Issy.BoundsObservation.returned_readback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.returned_readback

/-- info: 'Minerva.Verification.Issy.BoundsObservation.restoration_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.restoration_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.accepted_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.accepted_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.policy_refusal_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.policy_refusal_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.unordered_refusal_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.unordered_refusal_exact

/-- info: 'Minerva.Verification.Issy.BoundsObservation.normal_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.normal_total

/-- info: 'Minerva.Verification.Issy.BoundsObservation.refined_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.refined_return

/-- info: 'Minerva.Verification.Issy.BoundsObservation.no_backend_failure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.no_backend_failure

/-- info: 'Minerva.Verification.Issy.BoundsObservation.no_divergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservation.no_divergence
