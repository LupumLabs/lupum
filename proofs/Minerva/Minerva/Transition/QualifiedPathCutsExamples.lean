import Minerva.Transition.QualifiedPathCuts

/-! # Controls for exact inference with holes

A fixed bit checkpoint rejects the middle of an erased fibre. A separate
selected-leg reset changes which run computes each leg's cost.
-/

namespace Minerva.Transition.QualifiedPathCutsExamples

open PathCutFeasibility (Cut Horizon prefixMap)
open QualifiedPathCuts

private inductive Letter where
  | retain | toggle | toll

private def width : Letter → Nat
  | .toggle => 0
  | _ => 1

private def step (bit : Bool) : Letter → Bool
  | .toggle => !bit
  | _ => bit

private def parityWord : List Letter := [.retain, .toggle, .toggle, .retain]

private def erasedFibre : Domain 4 :=
  Finset.univ.filter fun x => prefixMap parityWord width x = 1

private def qualifiedFibre : Domain 4 :=
  erasedFibre.filter fun x => (parityWord.take x.val).foldl step false = false

/-- All three source cuts have the same target cut. The original checkpoint
profile admits the two even cuts and excludes the intervening odd cut. -/
theorem erased_toggle_hole :
    erasedFibre = {1, 2, 3} ∧ qualifiedFibre = {1, 3} := by decide

private def openPrefix : Request 4 :=
  (Request.first Finset.univ).next (Horizon.unbounded 4) qualifiedFibre

private def permissive : Request 4 :=
  openPrefix.next (Horizon.unbounded 4) Finset.univ

/-- The greatest tuple uses the higher of two feasible source lifts. -/
theorem erased_toggle_greatest :
    permissive.anchored.solve = some [0, 3, 4] ∧
      permissive.Valid [0, 1, 4] ∧ permissive.Valid [0, 3, 4] ∧
      List.Forall₂ (· ≤ ·) ([0, 1, 4] : List (Cut 4)) [0, 3, 4] := by
  have lower : permissive.Valid [0, 1, 4] :=
    ⟨4, [1, 0], .next (.next (.first (by decide)) (by decide) (by decide))
      (by decide) (by decide), rfl⟩
  have solved : permissive.anchored.solve = some [0, 3, 4] := by decide
  obtain ⟨valid, greatest⟩ := Request.solve_greatest solved
  exact ⟨solved, lower, (Request.valid_anchored.mp valid).1,
    greatest _ (Request.valid_anchored.mpr ⟨lower, rfl, rfl⟩)⟩

private def thenPin (middle : Horizon 4) : Request 4 :=
  (openPrefix.next middle {2}).next (Horizon.unbounded 4) Finset.univ

/-- A later pin at the hole requires reconstruction to use the lower reachable
cut. A forward pass retaining only the maximum would lose that witness. -/
theorem reconstruction_across_hole :
    openPrefix.forward.reached = {1, 3} ∧
      predecessor openPrefix.forward.reached 2 = some 1 ∧
      (thenPin (Horizon.unbounded 4)).anchored.solve = some [0, 1, 2, 4] := by decide

private def stutter : Horizon 4 :=
  ⟨id, monotone_id, fun _ => le_rfl⟩

/-- An empty leg at 2 fits the horizon, but no reachable predecessor can use
that leg. Filling the hole would turn this refusal into a false success. -/
theorem hull_would_admit_invalid_leg :
    stutter.Allows 2 2 ∧
      (¬ ∃ x ∈ qualifiedFibre, stutter.Allows x 2) ∧
      (thenPin stutter).anchored.solve = none ∧
      ¬ ∃ cuts, (thenPin stutter).anchored.Valid cuts := by
  have solved : (thenPin stutter).anchored.solve = none := by decide
  exact ⟨by decide, by decide, solved, (Request.solve_none_iff _).mp solved⟩

private def twoPins (first last : Domain 1) : Request 1 :=
  (Request.first first).next (Horizon.unbounded 1) last

/-- Both supplied domains must qualify their respective endpoint pins. -/
theorem endpoints_keep_qualifications :
    (twoPins Finset.univ Finset.univ).anchored.solve = some [0, 1] ∧
      (twoPins {1} Finset.univ).anchored.solve = none ∧
      (twoPins Finset.univ {0}).anchored.solve = none := by decide

/-- Degree zero needs coincident endpoints and qualification of the one cut. -/
theorem degree_zero_keeps_qualification :
    (Request.first ({0} : Domain 0)).anchored.solve = some [0] ∧
      (Request.first (∅ : Domain 0)).anchored.solve = none ∧
      (Request.first (Finset.univ : Domain 1)).anchored.solve = none := by decide

private def resetWord : List Letter := [.toggle, .toll, .toll]

private def legStep (state : Bool × Nat) (letter : Letter) : Bool × Nat :=
  let weight := match letter with
    | .toll => if state.1 then 0 else 1
    | _ => 0
  (step state.1 letter, state.2 + weight)

private def resetCost (left right : Cut 3) : Nat :=
  (((resetWord.drop left.val).take (right.val - left.val)).foldl legStep (false, 0)).2

private def resetAllows (left right : Cut 3) : Prop :=
  left ≤ right ∧ resetCost left right = 0

private instance (left right : Cut 3) : Decidable (resetAllows left right) := by
  unfold resetAllows
  infer_instance

private def resetLimit (left : Cut 3) : Option (Cut 3) :=
  (Finset.univ.filter (resetAllows left)).max

/-- Resetting at the left cut makes the selected leg on `ett` cheaper from
0 than from 1. No monotone horizon represents its exact zero-cap relation. -/
theorem reset_decreases_horizon :
    ([0, 1, 2, 3] : List (Cut 3)).map resetLimit = [some 3, some 1, some 2, some 3] ∧
      ¬ ∃ edge : Horizon 3, ∀ x y, edge.Allows x y ↔ resetAllows x y := by
  refine ⟨by decide, ?_⟩
  rintro ⟨edge, exact_edge⟩
  have long : edge.Allows 0 3 := (exact_edge 0 3).mpr (by decide)
  have forced : edge.Allows 1 3 := ⟨by decide, long.2.trans (edge.monotone (by decide))⟩
  exact (by decide : ¬ resetAllows 1 3) ((exact_edge 1 3).mp forced)

-- The full tuples are (0, left, right, 3), with permissive outer legs.
private def resetFeasible (left right : Cut 3) : Prop :=
  (left = 0 ∨ left = 1) ∧ (right = 1 ∨ right = 3) ∧ resetAllows left right

private instance (left right : Cut 3) : Decidable (resetFeasible left right) := by
  unfold resetFeasible
  infer_instance

/-- The two feasible tuples with respective interior cuts (0, 3) and (1, 1)
have an infeasible coordinatewise maximum. There is no greatest tuple. -/
theorem reset_has_no_greatest_tuple :
    (∀ x y, resetFeasible x y ↔ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 1)) ∧
      ¬ ∃ x y, resetFeasible x y ∧ ∀ a b, resetFeasible a b → a ≤ x ∧ b ≤ y := by
  have feasible_cases :
      ∀ x y, resetFeasible x y ↔ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 1) := by
    decide
  refine ⟨feasible_cases, ?_⟩
  rintro ⟨x, y, legal, greatest⟩
  have hx := (greatest 1 1 (by decide)).1
  have hy := (greatest 0 3 (by decide)).2
  rcases (feasible_cases x y).mp legal with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact (by decide : ¬ (1 : Cut 3) ≤ 0) hx
  · exact (by decide : ¬ (1 : Cut 3) ≤ 0) hx
  · exact (by decide : ¬ (3 : Cut 3) ≤ 1) hy

end Minerva.Transition.QualifiedPathCutsExamples

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.erased_toggle_hole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.erased_toggle_hole

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.erased_toggle_greatest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.erased_toggle_greatest

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.reconstruction_across_hole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.reconstruction_across_hole

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.hull_would_admit_invalid_leg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.hull_would_admit_invalid_leg

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.endpoints_keep_qualifications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.endpoints_keep_qualifications

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.degree_zero_keeps_qualification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.degree_zero_keeps_qualification

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.reset_decreases_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.reset_decreases_horizon

/-- info: 'Minerva.Transition.QualifiedPathCutsExamples.reset_has_no_greatest_tuple' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCutsExamples.reset_has_no_greatest_tuple
