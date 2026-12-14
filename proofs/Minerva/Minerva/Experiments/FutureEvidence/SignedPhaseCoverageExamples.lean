import Minerva.Experiments.FutureEvidence.SignedGateCoverageExamples
import Minerva.Experiments.FutureEvidence.SignedPhaseCoverage

/-! A declared tick deadline reaches the delayed competitor before its distinction disappears. -/

namespace Minerva.Experiments.FutureEvidence.SignedPhaseCoverageExamples

open CategoryTheory MinervaOrder.FutureEvidence
open SignedGateCoverageExamples (allCuts birth birth_bad original producer)
open SignedPhaseCoverage (BoundedPhaseComparison comparesAt)

private noncomputable def traceTicks : Nat →o allCuts.cuts :=
  ⟨fun tick => ⟨min tick 2, Set.mem_univ _, (min_le_right tick 2).trans_lt (by decide)⟩,
    fun _ _ ordered => min_le_min_right 2 ordered⟩

private theorem compares_at_birth : comparesAt allCuts original birth true (traceTicks 1) :=
  ⟨⟨by decide, rfl⟩, 𝟙 1, Ne.symm Bool.false_ne_true⟩

/-- The original use is pending for one tick, with rank zero and service delay one. -/
noncomputable def birthPhase : BoundedPhaseComparison allCuts original birth true where
  ticks := traceTicks
  entry := 0
  used := Finset.mem_singleton_self _
  pending tick := tick = 0
  initial := rfl
  preserves := by
    rintro _ rfl
    exact Or.inr compares_at_birth
  rank _ := 0
  delay := 1
  progress := by
    rintro _ rfl
    exact ⟨1, by decide, le_rfl, Or.inl compares_at_birth⟩

/-- At the deadline the check observes the full row at the delayed competitor's birth. -/
theorem delayed_competitor_detected_by_cutoff :
    ∃ tick : Nat, tick = 1 ∧
      birthPhase.ticks 0 ≤ birthPhase.ticks tick ∧ birthPhase.ticks tick ≤ birthPhase.ticks 1 ∧
      allCuts.world (birthPhase.ticks tick) = 1 ∧ allCuts.checked (birthPhase.ticks tick) original ∧
      1 < (producer.app birth).card := by
  obtain ⟨tick, _, within, afterUse, beforeCutoff, checked, wide⟩ := birthPhase.failedCheckWithin birth_bad
  change tick ≤ 1 at within
  have nonzero : tick ≠ 0 := by
    intro zero
    subst tick
    exact checked.1 rfl
  have atDeadline := Nat.le_antisymm within (Nat.pos_of_ne_zero nonzero)
  subst tick
  exact ⟨1, rfl, afterUse, beforeCutoff, rfl, checked, wide⟩

end Minerva.Experiments.FutureEvidence.SignedPhaseCoverageExamples

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverageExamples.birthPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverageExamples.birthPhase

/-- info: 'Minerva.Experiments.FutureEvidence.SignedPhaseCoverageExamples.delayed_competitor_detected_by_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedPhaseCoverageExamples.delayed_competitor_detected_by_cutoff
