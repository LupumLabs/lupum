import Minerva.Experiments.WeightedFrames.RelativePair

/-! # Controls for the relative-pair obstruction

The repeated-weight six-atom frame has a unique unit comparison at 20 and 21.
The relative and ordinary second disjunctions differ at empty potential 21.
Two smaller frames test the lower threshold: a lower threshold of one still
gives the three-element unary bound, whereas a lower threshold of zero lets
one ordinary observation generate infinitely many truth sets.
-/

namespace Minerva.Experiments.WeightedFrames.RelativePair.Examples

open MinervaOrder.Intuitionistic
open Minerva.Intuit.WeightedObserver (Cost)
open Minerva.Intuit.WeightedObserver.GlobalMenuExamples (one spendTwoThree policy uniform)
open DelayedLedger (menuExecution menuModel emptyWorld controlCost)
open ResidualObservation (instantiate forces_instantiate_iff)

def repeatedLower : Finset (Fin 6) := {0, 1, 2}
def repeatedUpper : Finset (Fin 6) := {3, 4, 5}

private def unitComparisons : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  ((Finset.univ : Finset (Finset (Fin 6))).product Finset.univ).filter
    (fun masks => controlCost.sum masks.2 = controlCost.sum masks.1 + 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem unitComparisons_eq : unitComparisons = {(repeatedLower, repeatedUpper)} := by
  decide

/-- The totals at the named complementary triples and the complete test for unit differences. -/
theorem repeated_unique_unit_comparison :
    controlCost.sum repeatedLower = 20 ∧ controlCost.sum repeatedUpper = 21 ∧
    repeatedLower.card = 3 ∧ repeatedUpper.card = 3 ∧ Disjoint repeatedLower repeatedUpper ∧
    repeatedLower ∪ repeatedUpper = Finset.univ ∧
    ∀ S T, controlCost.sum T = controlCost.sum S + 1 ↔ S = repeatedLower ∧ T = repeatedUpper := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro S T
  have comparison : (S, T) ∈ unitComparisons ↔ controlCost.sum T = controlCost.sum S + 1 := by
    simp [unitComparisons]
  rw [← comparison, unitComparisons_eq, Finset.mem_singleton, Prod.mk.injEq]

/-- No proper set of atom names contains a unit comparison. -/
theorem repeated_no_unit_comparison_on_proper_mask {R S T : Finset (Fin 6)}
    (proper : R ≠ Finset.univ) (lower : S ⊆ R) (upper : T ⊆ R) :
    controlCost.sum T ≠ controlCost.sum S + 1 := by
  intro gap
  obtain ⟨_, _, _, _, _, covers, unique⟩ := repeated_unique_unit_comparison
  obtain ⟨rfl, rfl⟩ := (unique S T).mp gap
  apply proper
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  rw [← covers]
  exact Finset.union_subset lower upper

/-- The repeated-weight pair is jointly infinite and has the unary bound for
each member. The second ladder terms with the two choices of bottom differ
at the original empty world of potential 21. -/
theorem repeated_pair_control :
    (generated (menuModel controlCost) (pair repeatedLower repeatedUpper)).Infinite ∧
    (∀ d : Formula (Fin 6),
      (menuModel controlCost).denote d ∈ generated (menuModel controlCost)
        (pair repeatedLower repeatedUpper) →
      (generated (menuModel controlCost) (fun _ : Unit => d)).encard ≤ 3) ∧
    (menuModel controlCost).Forces (emptyWorld controlCost 21)
      (substitute (pair repeatedLower repeatedUpper) (pairLadder 1)) ∧
    ¬ (menuModel controlCost).Forces (emptyWorld controlCost 21)
      (instantiate (gapFirst repeatedLower repeatedUpper) (rnAt () 2).2) := by
  have gap : controlCost.sum repeatedUpper = controlCost.sum repeatedLower + 1 := by decide
  have occupied : repeatedLower.Nonempty := by decide
  refine ⟨pair_generated_infinite _ _ _ gap, ?_, ?_⟩
  · exact (pair_unary_bound_iff _ _ _ gap).mpr occupied
  · have disagree := second_rungs_disagree controlCost (C := repeatedUpper) occupied gap
    have cutoff : controlCost.sum repeatedLower + 1 = 21 := by decide
    simpa only [cutoff, forces_instantiate_iff] using disagree

/-- The two named costs of the threshold-one control. -/
def thresholdOneCost : Cost (Fin 2) where
  weight a := a.val + 1
  positive _ := Nat.zero_lt_succ _

/-- On weights one and two, the lower mask has cost one. Its relative bottom
fails at empty potential one, is dense, and gives the same unary bound. -/
theorem threshold_one_pair_control :
    let B : Finset (Fin 2) := {0}
    let C : Finset (Fin 2) := {1}
    let M := menuModel thresholdOneCost
    Dense M (gapSecond B) ∧ ¬ M.Forces (emptyWorld thresholdOneCost 1) (gapSecond B) ∧
      (generated M (pair B C)).Infinite ∧
      ∀ d : Formula (Fin 2), M.denote d ∈ generated M (pair B C) →
        (generated M (fun _ : Unit => d)).encard ≤ 3 := by
  let B : Finset (Fin 2) := {0}
  let C : Finset (Fin 2) := {1}
  have occupied : B.Nonempty := by decide
  have gap : thresholdOneCost.sum C = thresholdOneCost.sum B + 1 := by decide
  refine ⟨dense_beta _ occupied, ?_, pair_generated_infinite _ _ _ gap,
    (pair_unary_bound_iff _ _ _ gap).mpr occupied⟩
  intro yes
  have outside := (forces_gapSecond_iff (menuExecution thresholdOneCost) thresholdOneCost spendTwoThree
    (policy _ _) (uniform _ _) (emptyWorld thresholdOneCost 1).state B).mp yes
  exact outside ⟨rfl, by decide⟩

/-- A single weight-one atom, with lower mask empty and upper mask the atom,
is a countermodel to the unary bound without its nonemptiness hypothesis. -/
theorem weight_one_empty_lower_control :
    ¬ Dense (menuModel one) (gapSecond (∅ : Finset Unit)) ∧
    (generated (menuModel one) (fun _ : Unit => gapSecond (∅ : Finset Unit))).Infinite := by
  refine ⟨fun dense => Finset.not_nonempty_empty ((dense_beta_iff one ∅).mp dense), ?_⟩
  exact empty_lower_unary_infinite one {()} (by decide)

end Minerva.Experiments.WeightedFrames.RelativePair.Examples

/-- info: 'Minerva.Experiments.WeightedFrames.RelativePair.Examples.repeated_unique_unit_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativePair.Examples.repeated_unique_unit_comparison

/-- info: 'Minerva.Experiments.WeightedFrames.RelativePair.Examples.repeated_no_unit_comparison_on_proper_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativePair.Examples.repeated_no_unit_comparison_on_proper_mask

/-- info: 'Minerva.Experiments.WeightedFrames.RelativePair.Examples.repeated_pair_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativePair.Examples.repeated_pair_control

/-- info: 'Minerva.Experiments.WeightedFrames.RelativePair.Examples.threshold_one_pair_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativePair.Examples.threshold_one_pair_control

/-- info: 'Minerva.Experiments.WeightedFrames.RelativePair.Examples.weight_one_empty_lower_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.RelativePair.Examples.weight_one_empty_lower_control
