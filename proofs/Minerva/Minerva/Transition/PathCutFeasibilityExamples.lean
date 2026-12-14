import Minerva.Transition.PathCutFeasibility

/-! # Controls for joint occurrence-cut inference

The source word below has a named erased occurrence between two retained
letters. Its exact occurrence coordinates distinguish the order, budget and
prefix-tag controls even when their target cuts repeat.
-/

namespace Minerva.Transition.PathCutFeasibilityExamples

open PathCutFeasibility

private inductive Letter where
  | a | e₁ | e₂ | b
  deriving DecidableEq

private def width : Letter → Nat
  | .a | .b => 1
  | .e₁ | .e₂ => 0

private def word : List Letter := [.a, .e₁, .b]

private def imageCuts : Cut 3 →o Cut 2 := prefixMap word width

private def fibre (target : Cut 2) : Domain 3 := Domain.pullback imageCuts (Domain.pin target)

private def unitBudget (cap : Nat) : Horizon 3 :=
  Horizon.budget (prefixWeight word fun _ => 1) cap

private def crossed : Request 3 :=
  ((((Request.first (fibre 0)).next (Horizon.unbounded 3)
    (Domain.inter (fibre 1) (Domain.pin 2))).next (Horizon.unbounded 3)
    (Domain.inter (fibre 1) (Domain.pin 1))).next (Horizon.unbounded 3) (fibre 2)).anchored

/-- The individual exact pins 2 and 1 occur in the same fibre. Their
requested order is infeasible, including the remaining edge after rejection. -/
theorem crossed_pins :
    Domain.Contains (fibre 1) 2 ∧ Domain.Contains (fibre 1) 1 ∧
      crossed.solve = none ∧ ¬ ∃ cuts, crossed.Valid cuts := by
  have rejected : crossed.solve = none := by decide
  exact ⟨by decide, by decide, rejected, (Request.solve_none_iff _).mp rejected⟩

private def positive : Request 3 :=
  ((((Request.first (fibre 0)).next (unitBudget 2) (fibre 1)).next (unitBudget 0)
      (Domain.inter (fibre 1) (Domain.between 2 3))).next (unitBudget 1) (fibre 2)).anchored

/-- The prefix has passed the erased letter at cut 2, the middle source
leg is actually empty, and the last leg uses the remaining occurrence. -/
theorem repeated_cut_with_budgets :
    positive.solve = some [0, 2, 2, 3] ∧ positive.Valid [0, 2, 2, 3] := by
  have result : positive.solve = some [0, 2, 2, 3] := by decide
  exact ⟨result, (Request.solve_greatest result).1⟩

private def laterBudget : Request 3 :=
  (((Request.first (fibre 0)).next (unitBudget 2) (fibre 1)).next
    (unitBudget 1) (fibre 2)).anchored

/-- Choosing the earliest legal cut on the first edge fails the next budget.
The forward interval retains cut 2 and reconstruction returns it. -/
theorem earliest_fails_later_budget :
    fibre 1 = Domain.between 1 2 ∧ (unitBudget 2).Allows 0 1 ∧
      ¬ (unitBudget 1).Allows 1 3 ∧ laterBudget.solve = some [0, 2, 3] := by decide

private def openPrefix : Request 3 :=
  (Request.first (fibre 0)).next (Horizon.unbounded 3) (fibre 1)

/-- A later pin forces reconstruction to take a predecessor below its saved
upper endpoint. Both repeated cuts are recovered at the earlier position. -/
theorem backward_respects_later_pin :
    openPrefix.forward.map (fun f => f.range.upper) = some 2 ∧
      ((openPrefix.next (Horizon.unbounded 3) (Domain.inter (fibre 1) (Domain.pin 1))).next
        (Horizon.unbounded 3) (fibre 2)).anchored.solve = some [0, 1, 1, 3] := by decide

private def splitCost : Cut 3 →o Nat := prefixWeight [2, 0, 2] id

private def splitBudget : Request 3 :=
  (((Request.first (fibre 0)).next (Horizon.budget splitCost 1) (fibre 1)).next
    (Horizon.budget splitCost 3) (fibre 2)).anchored

/-- Equal total weight and total budget leave the first leg over budget
at both possible exact cuts. -/
theorem total_budget_misses_segment :
    splitCost 3 = 1 + 3 ∧ splitCost 1 = 2 ∧ splitCost 2 = 2 ∧ splitBudget.solve = none := by
  decide

private def parityWord : List Letter := [.a, .e₁, .e₂, .b]

/-- The read-only checkpoint toggles once per erased occurrence in the
retained prefix. It accepts an even count at the exact target cut 1. -/
private def evenCheckpoint (x : Cut 4) : Prop :=
  prefixMap parityWord width x = 1 ∧
    ((parityWord.take x.val).filter fun c => width c == 0).length % 2 = 0

private instance (x : Cut 4) : Decidable (evenCheckpoint x) := by
  unfold evenCheckpoint
  infer_instance

/-- No interval can express this qualification on the exact fibre. -/
theorem prefix_tag_hole :
    evenCheckpoint 1 ∧ ¬ evenCheckpoint 2 ∧ evenCheckpoint 3 ∧
      ¬ ∃ d : Domain 4, ∀ x, Domain.Contains d x ↔ evenCheckpoint x := by
  have left : evenCheckpoint 1 := by decide
  have hole : ¬ evenCheckpoint 2 := by decide
  have right : evenCheckpoint 3 := by decide
  refine ⟨left, hole, right, ?_⟩
  rintro ⟨d, exact_domain⟩
  exact hole ((exact_domain 2).mp (Domain.contains_between_points ((exact_domain 1).mpr left)
    ((exact_domain 3).mpr right) (by decide) (by decide)))

private def erasedFibre : Domain 1 :=
  Domain.pullback (prefixMap [Letter.e₁] width) (Domain.pin 0)

/-- An erased nonempty word lifts the repeated output cut with a nonempty
source leg. One cut cannot satisfy both anchors over that same word. -/
theorem erased_word_anchors :
    ((Request.first erasedFibre).next (Horizon.unbounded 1) erasedFibre).anchored.solve =
        some [0, 1] ∧
      (Request.first erasedFibre).anchored.solve = none ∧
      (Request.first (Domain.full 1)).solve = some [1] ∧
      (Request.first (Domain.full 0)).anchored.solve = some [0] ∧
      (Request.first (none : Domain 0)).anchored.solve = none := by decide

/-- Endpoint pins are intersected with existing qualifications. -/
theorem endpoint_conflict :
    ((Request.first (Domain.pin 1) : Request 1).next
      (Horizon.unbounded 1) (Domain.full 1)).anchored.solve = none := by decide

private def expansion : Cut 2 →o Cut 3 := prefixMap [2, 1] id

private def finalCuts : Request 2 :=
  ((Request.first (Domain.pin 0)).next (Horizon.unbounded 2) (Domain.pin 1)).next
    (Horizon.unbounded 2) (Domain.pin 2)

/-- Widths (2,1) followed by (1,0,1) lift the middle target cut through
intermediate position 2. The competing exact intermediate cut 1 has no
source preimage under the first map. -/
theorem exact_stage_pullback :
    (Request.pullback expansion (Request.pullback imageCuts finalCuts)).anchored.solve =
        some [0, 1, 2] ∧
      ([0, 1, 2] : List (Cut 2)).map expansion = [0, 2, 3] ∧
      fibre 1 = Domain.between 1 2 ∧ Domain.pullback expansion (Domain.pin 1) = none := by decide

private def pinnedSeam (chosen : Cut 3) : Request 3 :=
  ((Request.first (fibre 0)).next (Horizon.unbounded 3)
    (Domain.inter (fibre 1) (Domain.pin chosen))).next (Horizon.unbounded 3) (fibre 2)

/-- Retaining the already selected intermediate occurrence changes the
answer on the same two substitutions and the same final target cuts. -/
theorem retained_seam_pin :
    (Request.pullback expansion (pinnedSeam 2)).anchored.solve = some [0, 1, 2] ∧
      (Request.pullback expansion (pinnedSeam 1)).anchored.solve = none := by decide

private def otherExpansion : Cut 2 →o Cut 3 := prefixMap [1, 2] id

/-- The same suffix request follows either a split after `a` or one after
`e₁`. Both full requests lift, but no intermediate cut works for both. -/
theorem no_suffix_only_seam :
    ([0, 1, 2] : List (Cut 2)).map otherExpansion = [0, 1, 3] ∧
      (Request.pullback otherExpansion (pinnedSeam 1)).anchored.solve = some [0, 1, 2] ∧
      (Request.pullback expansion (pinnedSeam 2)).anchored.solve = some [0, 1, 2] ∧
      ∀ b : Cut 3,
        (Request.pullback otherExpansion (pinnedSeam b)).anchored.solve = none ∨
        (Request.pullback expansion (pinnedSeam b)).anchored.solve = none := by decide

end Minerva.Transition.PathCutFeasibilityExamples

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.crossed_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.crossed_pins

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.repeated_cut_with_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.repeated_cut_with_budgets

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.earliest_fails_later_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.earliest_fails_later_budget

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.backward_respects_later_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.backward_respects_later_pin

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.total_budget_misses_segment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.total_budget_misses_segment

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.prefix_tag_hole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.prefix_tag_hole

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.erased_word_anchors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.erased_word_anchors

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.endpoint_conflict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.endpoint_conflict

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.exact_stage_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.exact_stage_pullback

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.retained_seam_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.retained_seam_pin

/-- info: 'Minerva.Transition.PathCutFeasibilityExamples.no_suffix_only_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibilityExamples.no_suffix_only_seam
