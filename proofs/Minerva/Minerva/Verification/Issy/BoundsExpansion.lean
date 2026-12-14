import Minerva.Verification.Issy.BoundsObservation

/-! Membership preservation for the actual closed Unit-capability expansion caller. -/

namespace Minerva.Verification.Issy.BoundsExpansion

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed

def Member (resource : Bounds) (index : U32) : Prop :=
  resource.pair.left ≤ index ∧ index ≤ resource.pair.right

def expansionPolicy (resource : Bounds) (lower upper : U32) (policy : Bool) : Bool :=
  if policy then
    if lower ≤ resource.pair.left then decide (resource.pair.right ≤ upper) else false
  else false

theorem policy_true_iff (resource : Bounds) (lower upper : U32) (policy : Bool) :
    expansionPolicy resource lower upper policy = true ↔
      policy = true ∧ lower ≤ resource.pair.left ∧ resource.pair.right ≤ upper := by
  cases policy <;> by_cases lo : lower ≤ resource.pair.left <;>
    by_cases hi : resource.pair.right ≤ upper <;> simp [expansionPolicy, lo, hi]

/-- The complete generated result includes the actual owner and restoration function. -/
theorem caller_exact (owner : Borrowed Bounds Unit) (lower upper : U32) (policy : Bool) :
    expand_observe owner lower upper policy =
      .ok (BoundsObservation.complete owner lower upper
        (expansionPolicy owner.resource lower upper policy)) := by
  rcases owner with ⟨resource, capability⟩
  cases capability
  cases policy <;> by_cases lo : lower ≤ resource.pair.left <;>
    by_cases hi : resource.pair.right ≤ upper
  all_goals
    simp only [UScalar.le_equiv] at lo hi
    simp [expand_observe, BoundsObservation.observe_exact, BoundsObservation.lower_exact,
      BoundsObservation.upper_exact, BoundsObservation.caller_exact, expansionPolicy,
      BoundsObservation.complete, BoundsObservation.restore, lo, hi]
    rfl

theorem returned_exact (owner : Borrowed Bounds Unit) (lower upper : U32) (policy : Bool)
    (returned : BoundsObservation.Returned Unit)
    (actual : expand_observe owner lower upper policy = .ok returned) :
    returned = BoundsObservation.complete owner lower upper
      (expansionPolicy owner.resource lower upper policy) := by
  rw [caller_exact] at actual
  exact Result.ok.inj actual.symm

theorem member_next (resource : Bounds) (index lower upper : U32) (policy : Bool)
    (before : Member resource index) :
    Member (BoundsObservation.next resource lower upper
      (expansionPolicy resource lower upper policy)) index := by
  by_cases allowed : expansionPolicy resource lower upper policy = true
  · rcases (policy_true_iff resource lower upper policy).mp allowed with ⟨_, lo, hi⟩
    have newLo : lower ≤ index := le_trans lo before.1
    have newHi : index ≤ upper := le_trans before.2 hi
    have ordered : lower ≤ upper := le_trans newLo newHi
    simpa [BoundsObservation.next, allowed, ordered, Member] using And.intro newLo newHi
  · simpa [BoundsObservation.next, allowed] using before

/-- Membership concerns the resource in this actual return, rather than a receipt supplied apart. -/
theorem member_preserved (owner : Borrowed Bounds Unit) (index lower upper : U32)
    (policy : Bool) (before : Member owner.resource index)
    (returned : BoundsObservation.Returned Unit)
    (actual : expand_observe owner lower upper policy = .ok returned) :
    Member returned.2.1.resource index := by
  rw [returned_exact owner lower upper policy returned actual]
  exact member_next owner.resource index lower upper policy before

theorem renewed_ordered (owner : Borrowed Bounds Unit)
    (valid : BoundsObservation.Valid owner.resource) (lower upper : U32) (policy : Bool)
    (returned : BoundsObservation.Returned Unit)
    (actual : expand_observe owner lower upper policy = .ok returned) :
    BoundsObservation.Ordered returned.1.before ∧
      BoundsObservation.Ordered returned.1.after := by
  rw [returned_exact owner lower upper policy returned actual]
  exact ⟨valid, BoundsObservation.next_valid owner.resource valid lower upper
    (expansionPolicy owner.resource lower upper policy)⟩

theorem returned_readback (owner : Borrowed Bounds Unit) (lower upper : U32) (policy : Bool)
    (returned : BoundsObservation.Returned Unit)
    (actual : expand_observe owner lower upper policy = .ok returned) :
    returned.1.after = BoundsObservation.snapshot returned.2.1.resource ∧
      returned.2.1.capability = owner.capability ∧
      returned.2.2 returned.2.1 = returned.2.1 := by
  rw [returned_exact owner lower upper policy returned actual]
  exact ⟨rfl, rfl, rfl⟩

theorem restoration_exact (owner : Borrowed Bounds Unit) (lower upper : U32) (policy : Bool)
    (returned : BoundsObservation.Returned Unit)
    (actual : expand_observe owner lower upper policy = .ok returned)
    (later : Borrowed Bounds Unit) :
    returned.2.2 later = ⟨later.resource, owner.capability⟩ := by
  rw [returned_exact owner lower upper policy returned actual]
  rfl

theorem policy_refusal_exact (owner : Borrowed Bounds Unit) (lower upper : U32) :
    expand_observe owner lower upper false = .ok
      (⟨BoundsObservation.snapshot owner.resource, .Err ⟨owner.resource.pair.left⟩,
        BoundsObservation.snapshot owner.resource⟩, owner, BoundsObservation.restore owner) := by
  rw [caller_exact]
  rfl

theorem nonexpansion_refusal_exact (owner : Borrowed Bounds Unit) (lower upper : U32)
    (policy : Bool)
    (refused : ¬ (lower ≤ owner.resource.pair.left ∧ owner.resource.pair.right ≤ upper)) :
    expand_observe owner lower upper policy = .ok
      (⟨BoundsObservation.snapshot owner.resource, .Err ⟨owner.resource.pair.left⟩,
        BoundsObservation.snapshot owner.resource⟩, owner, BoundsObservation.restore owner) := by
  rw [caller_exact]
  have denied : expansionPolicy owner.resource lower upper policy = false := by
    cases policy <;> by_cases lo : lower ≤ owner.resource.pair.left <;>
      by_cases hi : owner.resource.pair.right ≤ upper <;>
      simp_all [expansionPolicy]
  rw [denied]
  rfl

theorem accepted_exact (owner : Borrowed Bounds Unit)
    (valid : BoundsObservation.Valid owner.resource) (lower upper : U32)
    (lo : lower ≤ owner.resource.pair.left) (hi : owner.resource.pair.right ≤ upper) :
    expand_observe owner lower upper true = .ok
      (⟨BoundsObservation.snapshot owner.resource, .Ok owner.resource.pair.left, ⟨lower, upper⟩⟩,
        ⟨⟨⟨lower, upper⟩⟩, owner.capability⟩, BoundsObservation.restore owner) := by
  have ordered : lower ≤ upper := le_trans (le_trans lo valid) hi
  rw [caller_exact]
  simp [expansionPolicy, lo, hi, BoundsObservation.complete, BoundsObservation.renewal,
    BoundsObservation.outcome, BoundsObservation.next, BoundsObservation.snapshot, ordered]

/-- Ordered closed intervals admit all old members exactly when they contain both old endpoints. -/
theorem all_members_iff (resource : Bounds) (valid : BoundsObservation.Valid resource)
    (lower upper : U32) :
    (∀ index, Member resource index → lower ≤ index ∧ index ≤ upper) ↔
      lower ≤ resource.pair.left ∧ resource.pair.right ≤ upper := by
  constructor
  · intro preserves
    exact ⟨(preserves resource.pair.left ⟨le_refl _, valid⟩).1,
      (preserves resource.pair.right ⟨valid, le_refl _⟩).2⟩
  · rintro ⟨lo, hi⟩ index member
    exact ⟨le_trans lo member.1, le_trans member.2 hi⟩

/-- The second invocation starts from the first invocation's actual returned owner. -/
theorem successive_membership (owner : Borrowed Bounds Unit) (index : U32)
    (before : Member owner.resource index) (lower₁ upper₁ lower₂ upper₂ : U32)
    (policy₁ policy₂ : Bool) (first second : BoundsObservation.Returned Unit)
    (firstCall : expand_observe owner lower₁ upper₁ policy₁ = .ok first)
    (secondCall : expand_observe first.2.1 lower₂ upper₂ policy₂ = .ok second) :
    Member first.2.1.resource index ∧ Member second.2.1.resource index := by
  have retained := member_preserved owner index lower₁ upper₁ policy₁ before first firstCall
  exact ⟨retained,
    member_preserved first.2.1 index lower₂ upper₂ policy₂ retained second secondCall⟩

theorem normal_total (owner : Borrowed Bounds Unit) (lower upper : U32) (policy : Bool) :
    ∃ returned, expand_observe owner lower upper policy = .ok returned :=
  ⟨BoundsObservation.complete owner lower upper
    (expansionPolicy owner.resource lower upper policy), caller_exact owner lower upper policy⟩

theorem no_backend_failure (owner : Borrowed Bounds Unit) (lower upper : U32)
    (policy : Bool) (error : Error) : expand_observe owner lower upper policy ≠ .fail error := by
  rw [caller_exact]
  intro impossible
  cases impossible

theorem no_divergence (owner : Borrowed Bounds Unit) (lower upper : U32) (policy : Bool) :
    expand_observe owner lower upper policy ≠ .div := by
  rw [caller_exact]
  intro impossible
  cases impossible

end Minerva.Verification.Issy.BoundsExpansion

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.Member' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.Member

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.expansionPolicy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.expansionPolicy

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.policy_true_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.policy_true_iff

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.caller_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.caller_exact

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.returned_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.returned_exact

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.member_next' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.member_next

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.member_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.member_preserved

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.renewed_ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.renewed_ordered

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.returned_readback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.returned_readback

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.restoration_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.restoration_exact

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.policy_refusal_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.policy_refusal_exact

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.nonexpansion_refusal_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.nonexpansion_refusal_exact

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.accepted_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.accepted_exact

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.all_members_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.all_members_iff

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.successive_membership' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.successive_membership

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.normal_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.normal_total

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.no_backend_failure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.no_backend_failure

/-- info: 'Minerva.Verification.Issy.BoundsExpansion.no_divergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansion.no_divergence
