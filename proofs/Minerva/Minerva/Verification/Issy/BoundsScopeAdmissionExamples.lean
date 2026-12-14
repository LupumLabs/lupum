import Minerva.Verification.Issy.BoundsScopeAdmission

/-! Exact scalar payloads, actual expansion returns and renewed admission. -/

namespace Minerva.Verification.Issy.BoundsScopeAdmissionExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed BoundsScopeAdmission

private def owner : Borrowed Bounds Unit := ⟨⟨⟨3#u32, 5#u32⟩⟩, ()⟩

private def admitted : Returned := (some 3#u32, owner, BoundsObservation.restore owner)

theorem initial_constructed : Bounds.new 3#u32 5#u32 = .ok (.Ok owner.resource) := by
  simpa [owner] using BoundsObservation.constructor_exact 3#u32 5#u32

theorem lower_endpoint :
    member_index owner 3#u32 = .ok (some 3#u32, owner, BoundsObservation.restore owner) :=
  some_exact owner 3#u32 (by unfold BoundsExpansion.Member; decide)

theorem upper_endpoint :
    member_index owner 5#u32 = .ok (some 5#u32, owner, BoundsObservation.restore owner) :=
  some_exact owner 5#u32 (by unfold BoundsExpansion.Member; decide)

theorem below_absent :
    member_index owner 2#u32 = .ok (none, owner, BoundsObservation.restore owner) :=
  none_exact owner 2#u32 (by unfold BoundsExpansion.Member; decide)

theorem above_absent :
    member_index owner 6#u32 = .ok (none, owner, BoundsObservation.restore owner) :=
  none_exact owner 6#u32 (by unfold BoundsExpansion.Member; decide)

theorem singleton_admitted :
    let singleton : Borrowed Bounds Unit := ⟨⟨⟨7#u32, 7#u32⟩⟩, ()⟩
    member_index singleton 7#u32 = .ok (some 7#u32, singleton, BoundsObservation.restore singleton) := by
  exact some_exact _ _ (by unfold BoundsExpansion.Member; decide)

theorem extreme_endpoints :
    let extremes : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 4294967295#u32⟩⟩, ()⟩
    member_index extremes 0#u32 = .ok (some 0#u32, extremes, BoundsObservation.restore extremes) ∧
      member_index extremes 4294967295#u32 =
        .ok (some 4294967295#u32, extremes, BoundsObservation.restore extremes) := by
  exact ⟨some_exact _ _ (by unfold BoundsExpansion.Member; decide),
    some_exact _ _ (by unfold BoundsExpansion.Member; decide)⟩

private def first : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 2#u32 8#u32 true

private theorem first_actual : expand_observe admitted.2.1 2#u32 8#u32 true = .ok first := by
  simpa [admitted, first, BoundsExpansion.expansionPolicy, owner] using
    BoundsExpansion.caller_exact owner 2#u32 8#u32 true

theorem accepted_expansion_and_renewed_admission :
    expand_observe admitted.2.1 2#u32 8#u32 true = .ok first ∧
      member_index first.2.1 3#u32 =
        .ok (some 3#u32, first.2.1, BoundsObservation.restore first.2.1) ∧
      member_index first.2.1 8#u32 =
        .ok (some 8#u32, first.2.1, BoundsObservation.restore first.2.1) := by
  exact ⟨first_actual,
    admission_after_expansion owner 3#u32 admitted lower_endpoint rfl _ _ _ first first_actual,
    some_exact _ _ (by unfold BoundsExpansion.Member; decide)⟩

private def refused : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 0#u32 9#u32 false

theorem policy_refusal_and_renewed_admission :
    expand_observe admitted.2.1 0#u32 9#u32 false = .ok refused ∧
      refused.1.outcome = .Err ⟨3#u32⟩ ∧
      member_index refused.2.1 3#u32 =
        .ok (some 3#u32, refused.2.1, BoundsObservation.restore refused.2.1) := by
  have actual : expand_observe admitted.2.1 0#u32 9#u32 false = .ok refused :=
    BoundsExpansion.policy_refusal_exact owner _ _
  exact ⟨actual, rfl,
    admission_after_expansion owner 3#u32 admitted lower_endpoint rfl _ _ _ refused actual⟩

theorem shrinking_refusal_and_renewed_admission :
    expand_observe admitted.2.1 4#u32 5#u32 true = .ok refused ∧
      refused.1.outcome = .Err ⟨3#u32⟩ ∧
      member_index refused.2.1 3#u32 =
        .ok (some 3#u32, refused.2.1, BoundsObservation.restore refused.2.1) := by
  have actual : expand_observe admitted.2.1 4#u32 5#u32 true = .ok refused :=
    BoundsExpansion.nonexpansion_refusal_exact owner _ _ _ (by decide)
  exact ⟨actual, rfl,
    admission_after_expansion owner 3#u32 admitted lower_endpoint rfl _ _ _ refused actual⟩

private def second : BoundsObservation.Returned Unit :=
  BoundsObservation.complete first.2.1 3#u32 7#u32 false

private theorem second_actual : expand_observe first.2.1 3#u32 7#u32 true = .ok second :=
  BoundsExpansion.nonexpansion_refusal_exact first.2.1 _ _ _ (by decide)

theorem successive_actual_returns_renew_admission :
    expand_observe admitted.2.1 2#u32 8#u32 true = .ok first ∧
      expand_observe first.2.1 3#u32 7#u32 true = .ok second ∧
      second.1.outcome = .Err ⟨2#u32⟩ ∧
      member_index first.2.1 3#u32 =
        .ok (some 3#u32, first.2.1, BoundsObservation.restore first.2.1) ∧
      member_index second.2.1 3#u32 =
        .ok (some 3#u32, second.2.1, BoundsObservation.restore second.2.1) := by
  exact ⟨first_actual, second_actual, rfl,
    successive_admission owner 3#u32 admitted lower_endpoint rfl _ _ _ _ _ _ first second
      first_actual second_actual⟩

theorem absence_requires_renewed_admission :
    member_index owner 2#u32 = .ok (none, owner, BoundsObservation.restore owner) ∧
      expand_observe admitted.2.1 2#u32 8#u32 true = .ok first ∧
      member_index first.2.1 2#u32 =
        .ok (some 2#u32, first.2.1, BoundsObservation.restore first.2.1) :=
  ⟨below_absent, first_actual, some_exact _ _ (by unfold BoundsExpansion.Member; decide)⟩

theorem actual_admission_forces_atom :
    BoundsExpansionIntuit.model.Forces ⟨admitted.2.1⟩ (.atom 3#u32) :=
  (admission_atom_iff owner 3#u32 admitted lower_endpoint).mp rfl

theorem successive_path_forces_atom :
    BoundsExpansionIntuit.calls.Path
      [((2#u32, 8#u32, true), first), ((3#u32, 7#u32, true), second)] admitted.2.1 second.2.1 ∧
      BoundsExpansionIntuit.model.Forces ⟨second.2.1⟩ (.atom 3#u32) ∧
      member_index second.2.1 3#u32 =
        .ok (some 3#u32, second.2.1, BoundsObservation.restore second.2.1) := by
  have path : BoundsExpansionIntuit.calls.Path
      [((2#u32, 8#u32, true), first), ((3#u32, 7#u32, true), second)] admitted.2.1 second.2.1 :=
    .cons (BoundsExpansionIntuit.step_of_return admitted.2.1 _ _ _ first first_actual)
      (.cons (BoundsExpansionIntuit.step_of_return first.2.1 _ _ _ second second_actual) (.nil _))
  exact ⟨path, admission_path_endpoint owner 3#u32 admitted lower_endpoint rfl path⟩

theorem wrong_payload_rejected :
    member_index owner 3#u32 ≠ .ok (some 5#u32, owner, BoundsObservation.restore owner) := by
  intro actual
  have payload := (some_return_iff owner 3#u32 _ 5#u32 actual).mp rfl
  exact (by decide : (5#u32 : U32) ≠ 3#u32) payload.1

end Minerva.Verification.Issy.BoundsScopeAdmissionExamples

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.initial_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.initial_constructed

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.lower_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.lower_endpoint

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.upper_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.upper_endpoint

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.below_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.below_absent

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.above_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.above_absent

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.singleton_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.singleton_admitted

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.extreme_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.extreme_endpoints

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.accepted_expansion_and_renewed_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.accepted_expansion_and_renewed_admission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.policy_refusal_and_renewed_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.policy_refusal_and_renewed_admission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.shrinking_refusal_and_renewed_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.shrinking_refusal_and_renewed_admission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.successive_actual_returns_renew_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.successive_actual_returns_renew_admission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.absence_requires_renewed_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.absence_requires_renewed_admission

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.actual_admission_forces_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.actual_admission_forces_atom

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.successive_path_forces_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.successive_path_forces_atom

/-- info: 'Minerva.Verification.Issy.BoundsScopeAdmissionExamples.wrong_payload_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsScopeAdmissionExamples.wrong_payload_rejected
