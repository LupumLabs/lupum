import Minerva.Verification.Issy.BoundsFiniteObserver

/-! Complete scalar admission returns; native branding and owner identity remain separate. -/

namespace Minerva.Verification.Issy.BoundsScopeAdmission

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed

private instance (resource : Bounds) (index : U32) :
    Decidable (BoundsExpansion.Member resource index) :=
  inferInstanceAs (Decidable (resource.pair.left ≤ index ∧ index ≤ resource.pair.right))

abbrev Returned :=
  Option U32 × Borrowed Bounds Unit × (Borrowed Bounds Unit → Borrowed Bounds Unit)

def complete (owner : Borrowed Bounds Unit) (index : U32) : Returned :=
  ⟨if BoundsExpansion.Member owner.resource index then some index else none,
    owner, BoundsObservation.restore owner⟩

theorem member_index_complete (owner : Borrowed Bounds Unit) (index : U32) :
    member_index owner index = .ok (complete owner index) := by
  rcases owner with ⟨resource, capability⟩
  cases capability
  simp only [member_index, BoundsObservation.observe_exact,
    BoundsFiniteObserver.contains_index_exact, bind_tc_ok]
  by_cases member : BoundsExpansion.Member resource index <;>
    simp [complete, BoundsObservation.restore, member] <;> exact Eq.refl _

theorem returned_exact (owner : Borrowed Bounds Unit) (index : U32) (returned : Returned)
    (actual : member_index owner index = .ok returned) :
    returned = complete owner index := by
  rw [member_index_complete] at actual
  exact Result.ok.inj actual.symm

theorem some_return_iff (owner : Borrowed Bounds Unit) (index : U32) (returned : Returned)
    (payload : U32) (actual : member_index owner index = .ok returned) :
    returned.1 = some payload ↔ payload = index ∧ BoundsExpansion.Member owner.resource index := by
  rw [returned_exact owner index returned actual]
  by_cases member : BoundsExpansion.Member owner.resource index <;>
    simp [complete, member, eq_comm]

theorem none_return_iff (owner : Borrowed Bounds Unit) (index : U32) (returned : Returned)
    (actual : member_index owner index = .ok returned) :
    returned.1 = none ↔ ¬ BoundsExpansion.Member owner.resource index := by
  rw [returned_exact owner index returned actual]
  by_cases member : BoundsExpansion.Member owner.resource index <;>
    simp [complete, member]

theorem some_exact (owner : Borrowed Bounds Unit) (index : U32)
    (member : BoundsExpansion.Member owner.resource index) :
    member_index owner index = .ok (some index, owner, BoundsObservation.restore owner) := by
  rw [member_index_complete]
  simp [complete, member]

theorem none_exact (owner : Borrowed Bounds Unit) (index : U32)
    (absent : ¬ BoundsExpansion.Member owner.resource index) :
    member_index owner index = .ok (none, owner, BoundsObservation.restore owner) := by
  rw [member_index_complete]
  simp [complete, absent]

theorem returned_channels (owner : Borrowed Bounds Unit) (index : U32) (returned : Returned)
    (actual : member_index owner index = .ok returned) :
    returned.2.1 = owner ∧ returned.2.1.capability = owner.capability ∧
      returned.2.2 = BoundsObservation.restore owner ∧
      (∀ later, returned.2.2 later = ⟨later.resource, owner.capability⟩) ∧
      returned.2.2 returned.2.1 = returned.2.1 := by
  rw [returned_exact owner index returned actual]
  exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem normal_total (owner : Borrowed Bounds Unit) (index : U32) :
    ∃ returned, member_index owner index = .ok returned :=
  ⟨complete owner index, member_index_complete owner index⟩

theorem no_backend_failure (owner : Borrowed Bounds Unit) (index : U32) (error : Error) :
    member_index owner index ≠ .fail error := by
  rw [member_index_complete]
  intro impossible
  cases impossible

theorem no_divergence (owner : Borrowed Bounds Unit) (index : U32) :
    member_index owner index ≠ .div := by
  rw [member_index_complete]
  intro impossible
  cases impossible

/-- Expansion starts with the admission's actual owner; refusals retain admission too. -/
theorem admission_after_expansion (owner : Borrowed Bounds Unit) (index : U32)
    (admitted : Returned) (admission : member_index owner index = .ok admitted)
    (accepted : admitted.1 = some index) (lower upper : U32) (policy : Bool)
    (expanded : BoundsObservation.Returned Unit)
    (actual : expand_observe admitted.2.1 lower upper policy = .ok expanded) :
    member_index expanded.2.1 index =
      .ok (some index, expanded.2.1, BoundsObservation.restore expanded.2.1) := by
  have issued := ((some_return_iff owner index admitted index admission).mp accepted).2
  have ownerEqual := (returned_channels owner index admitted admission).1
  have retained : BoundsExpansion.Member admitted.2.1.resource index := by
    simpa only [ownerEqual] using issued
  exact some_exact expanded.2.1 index
    (BoundsExpansion.member_preserved admitted.2.1 index lower upper policy retained expanded actual)

/-- The second expansion uses the first expansion's returned owner, including on refusal. -/
theorem successive_admission (owner : Borrowed Bounds Unit) (index : U32)
    (admitted : Returned) (admission : member_index owner index = .ok admitted)
    (accepted : admitted.1 = some index) (lower₁ upper₁ lower₂ upper₂ : U32)
    (policy₁ policy₂ : Bool) (first second : BoundsObservation.Returned Unit)
    (firstCall : expand_observe admitted.2.1 lower₁ upper₁ policy₁ = .ok first)
    (secondCall : expand_observe first.2.1 lower₂ upper₂ policy₂ = .ok second) :
    member_index first.2.1 index =
      .ok (some index, first.2.1, BoundsObservation.restore first.2.1) ∧
      member_index second.2.1 index =
        .ok (some index, second.2.1, BoundsObservation.restore second.2.1) := by
  have issued := ((some_return_iff owner index admitted index admission).mp accepted).2
  have ownerEqual := (returned_channels owner index admitted admission).1
  have retained : BoundsExpansion.Member admitted.2.1.resource index := by
    simpa only [ownerEqual] using issued
  obtain ⟨firstMember, secondMember⟩ := BoundsExpansion.successive_membership admitted.2.1 index
    retained lower₁ upper₁ lower₂ upper₂ policy₁ policy₂ first second firstCall secondCall
  exact ⟨some_exact first.2.1 index firstMember, some_exact second.2.1 index secondMember⟩

theorem admission_atom_iff (owner : Borrowed Bounds Unit) (index : U32) (returned : Returned)
    (actual : member_index owner index = .ok returned) :
    returned.1 = some index ↔
      BoundsExpansionIntuit.model.Forces ⟨returned.2.1⟩ (.atom index) := by
  rw [(returned_channels owner index returned actual).1, BoundsExpansionIntuit.atom_iff]
  constructor
  · intro accepted
    exact ((some_return_iff owner index returned index actual).mp accepted).2
  · intro member
    exact (some_return_iff owner index returned index actual).mpr ⟨rfl, member⟩

/-- A reusable logical fact travels along actual returns; no native endpoint is constructed. -/
theorem admission_path_endpoint (owner : Borrowed Bounds Unit) (index : U32)
    (admitted : Returned) (admission : member_index owner index = .ok admitted)
    (accepted : admitted.1 = some index) {events : List BoundsExpansionIntuit.Label}
    {target : Borrowed Bounds Unit}
    (path : BoundsExpansionIntuit.calls.Path events admitted.2.1 target) :
    BoundsExpansionIntuit.model.Forces ⟨target⟩ (.atom index) ∧
      member_index target index = .ok (some index, target, BoundsObservation.restore target) := by
  have issued := ((some_return_iff owner index admitted index admission).mp accepted).2
  have ownerEqual := (returned_channels owner index admitted admission).1
  have retained : BoundsExpansion.Member admitted.2.1.resource index := by
    simpa only [ownerEqual] using issued
  have current := BoundsExpansionIntuit.path_member path index retained
  exact ⟨(BoundsExpansionIntuit.atom_iff target index).mpr current, some_exact target index current⟩

end Minerva.Verification.Issy.BoundsScopeAdmission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.Returned' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.Returned

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.complete' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.complete

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.member_index_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.member_index_complete

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.returned_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.returned_exact

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.some_return_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.some_return_iff

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.none_return_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.none_return_iff

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.some_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.some_exact

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.none_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.none_exact

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.returned_channels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.returned_channels

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.normal_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.normal_total

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.no_backend_failure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.no_backend_failure

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.no_divergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.no_divergence

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.admission_after_expansion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.admission_after_expansion

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.successive_admission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.successive_admission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.admission_atom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.admission_atom_iff

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmission.admission_path_endpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmission.admission_path_endpoint
