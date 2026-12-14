import Minerva.Process.Deadlock.SupersequenceClique

/-!
# Pins for the partitioned clique reduction

* `gap_pin`: the gaps of `0 1 0 0 1` are 1, 2, 0.
* `saturation_needed`: `0 0` is a subsequence of `0 1 0` with fewer ones, and its first
  gap is larger. `gap_le_of_sublist` needs the equal count of ones.
* `iw_pin`: the indicator word of the bits 1, 0, 1.
* `sizes_pin`: for two classes of two vertices, n = 4, R = 41, d = 83, Q = 82 and
  h = 87; the counts are 415 ones and 7471 zeros.
* `vword_pin`: for two classes of one vertex and the empty relation, the word of a
  vertex has a zero at the other vertex.
* `edge_stuck`, `no_edge_free`: for two classes of one vertex, the scripts over 11
  locks reach a stuck state when the two vertices are adjacent and are deadlock free
  when they are not. Both follow from `exists_scripts_clique`; neither is a search.
* `one_class`: with one class the instance always has a witness.

The pins fix shapes and constants. They add no theorem about the general reduction.
-/

namespace Minerva.Process.Deadlock.SupersequenceCliqueExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open Minerva.Process.Deadlock.SupersequenceClique
open scoped List

attribute [local instance 2000] instBEqOfDecidableEq

theorem gap_pin :
    (List.range 3).map (gap [false, true, false, false, true]) = [1, 2, 0] := by
  decide

theorem saturation_needed :
    [false, false] <+ [false, true, false] ∧
      ¬gap [false, false] 0 ≤ gap [false, true, false] 0 := by
  decide

theorem iw_pin : iw [true, false, true] = [true, false, true, true, false, true] := by
  decide

theorem sizes_pin :
    verts 2 1 = 4 ∧ reps 2 1 = 41 ∧ slots 2 1 = 83 ∧ slack 2 1 = 82 ∧ sepLen 2 1 = 87 ∧
      counts 2 1 true = 415 ∧ counts 2 1 false = 7471 := by
  decide

theorem vword_pin :
    vword (r := 2) (m := 0) (fun _ _ => False) (0, 0) = [true, true, false, true] ∧
      vword (r := 2) (m := 0) (fun _ _ => True) (0, 0) = [true, true, true] := by
  decide

/-- Two classes of one vertex, adjacent: the scripts reach a stuck state. -/
theorem edge_stuck :
    ∃ succ : Fin 3 ⊕ Bool → Fin 3 ⊕ Bool,
      system.closure (Stuck system Final)
        (root (scripts succ (strings (r := 2) (m := 0) fun _ _ => True) (counts 2 0))) := by
  obtain ⟨succ, h⟩ := exists_scripts_clique 2 0
  exact ⟨succ, (h fun _ _ => True).2.2.2.mpr ⟨fun _ => 0, fun _ _ _ => trivial⟩⟩

/-- Two classes of one vertex, not adjacent: the scripts are deadlock free. -/
theorem no_edge_free :
    ∃ succ : Fin 3 ⊕ Bool → Fin 3 ⊕ Bool,
      DeadlockFree system Final
        (root (scripts succ (strings (r := 2) (m := 0) fun _ _ => False) (counts 2 0))) := by
  obtain ⟨succ, h⟩ := exists_scripts_clique 2 0
  refine ⟨succ, deadlockFree_iff_not_closure_stuck.mpr fun hstuck => ?_⟩
  obtain ⟨f, hf⟩ := (h fun _ _ => False).2.2.2.mp hstuck
  exact hf 0 1 (by decide)

/-- One class: every instance has a witness. -/
theorem one_class (m : ℕ) (adj : Fin 1 × Fin (m + 1) → Fin 1 × Fin (m + 1) → Prop)
    [DecidableRel adj] :
    ∃ y : List Bool, (∀ a, y.count a = counts 1 m a) ∧ ∀ i, strings adj i <+ y :=
  (clique_iff_supersequence adj).mp
    ⟨fun _ => 0, fun i i' h => absurd (Subsingleton.elim i i') h⟩

end Minerva.Process.Deadlock.SupersequenceCliqueExamples

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.gap_pin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.gap_pin

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.saturation_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.saturation_needed

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.iw_pin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.iw_pin

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.sizes_pin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.sizes_pin

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.vword_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.vword_pin

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.edge_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.edge_stuck

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.no_edge_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.no_edge_free

/-- info: 'Minerva.Process.Deadlock.SupersequenceCliqueExamples.one_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceCliqueExamples.one_class
