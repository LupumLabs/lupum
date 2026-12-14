import Minerva.Experiments.RunKoszul.CreditSummary

/-!
# A concatenation control for the helper total

Two helpers have the same peak and the same single retained prefix. Appending
one release makes their credit answers differ for two jobs of footprint two
at cap two. The second resource is zero throughout.
-/

namespace Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples

def returning : List Load := [(-1, 0), (1, 0)]
def holding : List Load := [(-1, 0), (0, 0)]
def release : List Load := [(-1, 0)]

private def lowPrefix : RetainedPrefix := ⟨1, ⟨0, (-1, 0)⟩⟩

def singlePointCover (total : Load) : CreditSummary := ⟨2, total, 0, [lowPrefix]⟩

theorem covers_are_real :
    (singlePointCover 0).ValidFor returning ∧
      (singlePointCover (-1, 0)).ValidFor holding := by
  constructor
  all_goals
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro witness member
      have same : witness = lowPrefix := List.mem_singleton.mp member
      subst witness
      exact ⟨by decide, rfl⟩
    · intro i bound
      change i ≤ 2 at bound
      have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases positions with rfl | rfl | rfl <;> exact ⟨lowPrefix, by simp [singlePointCover], by decide⟩

theorem same_decision_different_total :
    (singlePointCover 0).DecisionEquivalent (singlePointCover (-1, 0)) ∧
      (singlePointCover 0).total ≠ (singlePointCover (-1, 0)).total := by
  exact ⟨⟨rfl, fun _ _ => Iff.rfl⟩, by decide⟩

theorem concatenated_checker_results :
    ((singlePointCover 0).concat (CreditSummary.ofCharges release)).findCredit? 0 (-2, 0) = none ∧
      ((singlePointCover (-1, 0)).concat (CreditSummary.ofCharges release)).findCredit? 0 (-2, 0) =
        some ⟨3, ⟨0, (-2, 0)⟩⟩ := by decide

theorem twoJobCredit_distinguishes_concatenations :
    peak (returning ++ release) ≤ (2, 0) ∧ peak (holding ++ release) ≤ (2, 0) ∧
      ¬ TwoJobCredit (returning ++ release) (2, 0) (2, 0) (2, 0) ∧
      TwoJobCredit (holding ++ release) (2, 0) (2, 0) (2, 0) := by
  have releaseValid := CreditSummary.ofCharges_valid release
  have returningQuery := (covers_are_real.1.concat releaseValid).findCredit_isSome_iff 0 (-2, 0)
  have holdingQuery := (covers_are_real.2.concat releaseValid).findCredit_isSome_iff 0 (-2, 0)
  change _ ∧ _ ∧ ¬ PrefixCredit (returning ++ release) 0 (-2, 0) ∧
    PrefixCredit (holding ++ release) 0 (-2, 0)
  rw [← returningQuery, ← holdingQuery, concatenated_checker_results.1, concatenated_checker_results.2]
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem decision_equivalence_fails_after_concat :
    ¬ ((singlePointCover 0).concat (CreditSummary.ofCharges release)).DecisionEquivalent
      ((singlePointCover (-1, 0)).concat (CreditSummary.ofCharges release)) := by
  intro equivalent
  have releaseValid := CreditSummary.ofCharges_valid release
  have returningQuery := (covers_are_real.1.concat releaseValid).hasCredit_iff 0 (-2, 0)
  have holdingQuery := (covers_are_real.2.concat releaseValid).hasCredit_iff 0 (-2, 0)
  have agrees := returningQuery.symm.trans ((equivalent.2 0 (-2, 0)).trans holdingQuery)
  exact twoJobCredit_distinguishes_concatenations.2.2.1
    (agrees.mpr twoJobCredit_distinguishes_concatenations.2.2.2)

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples.covers_are_real' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms covers_are_real

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples.same_decision_different_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms same_decision_different_total

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples.concatenated_checker_results' depends on axioms: [propext] -/
#guard_msgs in
#print axioms concatenated_checker_results

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples.twoJobCredit_distinguishes_concatenations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoJobCredit_distinguishes_concatenations

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples.decision_equivalence_fails_after_concat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decision_equivalence_fails_after_concat

end Minerva.Experiments.RunKoszul.ResourceCredit.CreditSummaryExamples
