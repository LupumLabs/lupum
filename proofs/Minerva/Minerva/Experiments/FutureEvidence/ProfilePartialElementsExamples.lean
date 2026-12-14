import Minerva.Experiments.FutureEvidence.ProfileClassifier

/-!
# Current, delayed, and binary-future controls

These use the existing two-world injection: the early unit maps to `false`,
while `true` may be born only after the nonidentity arrow. In particular the
delayed control is not an ordinary current maybe value.
-/

namespace Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.RestrictedEvidence.Examples (World step)
open ProfilePartialElements ProfileClassifier

noncomputable def returned : ThinProfile DiscardChart.injection 0 :=
  ⟨DiscardChart.p1, DiscardChart.p1_thin⟩

noncomputable def delayed : ThinProfile DiscardChart.injection 0 :=
  ⟨DiscardChart.p3, DiscardChart.p3_thin⟩

theorem binary_future_rejected :
    ¬ ∃ R : ThinProfile DiscardChart.injection 0, R.1 = DiscardChart.p2 := by
  rintro ⟨R, same⟩
  exact DiscardChart.p2_not_thin (same ▸ R.2)

theorem returned_domain : support returned.1 = Cosieve.top 0 :=
  support_pure (A := DiscardChart.injection) (c := 0) ()

theorem delayed_no_current : delayed.1.app (𝟙 (0 : World)) = ∅ :=
  DiscardChart.late_current true

theorem delayed_at_birth : delayed.1.app step = {true} :=
  DiscardChart.late_step true

theorem delayed_not_return : ¬ ∃ a, delayed = ProfilePartialElements.pure a := by
  rintro ⟨a, same⟩
  exact DiscardChart.p3_not_return ⟨a, congrArg Subtype.val same⟩

theorem delayed_domain :
    ¬ (support delayed.1).arrows (𝟙 (0 : World)) ∧ (support delayed.1).arrows step := by
  constructor
  · rintro ⟨a, ha⟩
    rw [delayed_no_current] at ha
    exact Finset.notMem_empty _ ha
  · exact ⟨true, by rw [delayed_at_birth]; exact Finset.mem_singleton_self _⟩

theorem delayed_partial_value (h : (toPartial delayed).domain.arrows step) :
    (toPartial delayed).value step h = true := by
  exact Finset.card_le_one.mp (delayed.2 _ step) _ h.choose_spec true
    (by rw [delayed_at_birth]; exact Finset.mem_singleton_self _)

/-- A current inner delayed profile contributes no current value to multiplication. -/
theorem flatten_reads_current :
    (join (ProfilePartialElements.pure delayed)).1.app (𝟙 (0 : World)) = ∅ ∧
      (join (ProfilePartialElements.pure delayed)).1.app step = {true} := by
  rw [ProfilePartialElements.join_pure]
  exact ⟨delayed_no_current, delayed_at_birth⟩

/-- Truth can itself be genuinely delayed in the free full algebra on one. -/
theorem free_one_delayed_truth :
    (cosieveProfile (support delayed.1)).app (𝟙 (0 : World)) = ∅ ∧
      (cosieveProfile (support delayed.1)).app step = {PUnit.unit} := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact delayed_domain.1 ((mem_cosieveProfile _ _ x).mp hx)
  · apply Finset.ext
    intro x
    rw [mem_cosieveProfile]
    constructor
    · intro _
      cases x
      exact Finset.mem_singleton_self _
    · intro _
      exact delayed_domain.2

end Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.returned

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.binary_future_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.binary_future_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.returned_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.returned_domain

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_no_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_no_current

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_at_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_at_birth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_not_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_not_return

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_domain

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_partial_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.delayed_partial_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.flatten_reads_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.flatten_reads_current

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.free_one_delayed_truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElementsExamples.free_one_delayed_truth
