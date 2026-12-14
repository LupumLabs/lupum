/-
Concrete positional splice controls at the standard consistency verifier.
-/
import Minerva.Experiments.HistoryTreeSpliceShape
import MinervaOrder.HistoryTreeComposition

namespace Minerva.Experiments.HistoryTreeSplice.Examples

open MinervaOrder.HistoryTree

/-- Clipping drops empty and reversed inputs and truncates an overlapping interval. -/
theorem restrictWord_boundary_cases :
    restrictWord 4 (3, 3) = none ∧ restrictWord 4 (3, 2) = none ∧
      restrictWord 4 (4, 7) = none ∧ restrictWord 4 (3, 7) = some (3, 4) := by
  decide

/-- At (1,3,4) the second vector supplies the two children of the one
missing word as its first two entries. All lists retain wire order. -/
theorem layouts_134 :
    subproofShape 0 3 1 true = [(1,2),(2,3)] ∧
    subproofShape 0 4 3 true = [(2,3),(3,4),(0,2)] ∧
    subproofShape 0 4 1 true = [(1,2),(2,4)] ∧
    newRootTrace 0 4 3 = [(2,3),(2,4),(0,4)] := by
  decide +kernel

/-- The absent parent requires the ordered canonical children [2,3)
and [3,4), both from the second leg alone. -/
theorem missing_join_134 {P : ℕ → ℕ → Prop} (join : CanonicalJoinClosed P)
    (second : ∀ I ∈ subproofShape 0 4 3 true, P I.1 I.2) :
    (2,4) ∉ subproofShape 0 3 1 true ∧ (2,4) ∉ subproofShape 0 4 3 true ∧ P 2 4 := by
  rcases layouts_134 with ⟨h₁, h₂, _, _⟩
  rw [h₁, h₂]
  rw [h₂] at second
  refine ⟨by decide, by decide, ?_⟩
  exact join (lo := 2) (hi := 4) (by decide)
    (second (2,3) (by decide)) (second (3,4) (by decide))

/-- On a four-leaf constant history the second vector contains the digest
of [2,4) under a different interval key. -/
theorem repeated_digest_distinct_key_134 :
    let L : List Unit := [(),(),(),()]
    let root := fun I : ℕ × ℕ => head () (fun _ _ => ()) (segment L I.1 I.2)
    root (2,4) ∈ (subproofShape 0 4 3 true).map root ∧
      (2,4) ∉ subproofShape 0 4 3 true := by
  dsimp only
  rw [layouts_134.2.1]
  exact ⟨List.mem_map.mpr ⟨(2,3), by decide, Subsingleton.elim ..⟩, by decide⟩

/-- The honest constant-digest transcripts at (1,3,4) pass both legs
and the generated direct proof. Literal concatenation fails the same verifier. -/
theorem accepted_legs_reject_concatenation_134 :
    let node := fun (_ _ : Unit) => ()
    let A := subproof () node [(),(),()] 1 true
    let B := subproof () node [(),(),(),()] 3 true
    let C := subproof () node [(),(),(),()] 1 true
    verify node 1 3 () () A ∧ verify node 3 4 () () B ∧ verify node 1 4 () () C ∧
      ¬verify node 1 4 () () (A ++ B) := by
  let node := fun (_ _ : Unit) => ()
  have hA := verify_subproof () node [(),(),()] 1 (by decide) (by decide)
  have hB := verify_subproof () node [(),(),(),()] 3 (by decide) (by decide)
  have hC := verify_subproof () node [(),(),(),()] 1 (by decide) (by decide)
  refine ⟨hA, hB, hC, ?_⟩
  exact verify_append_not_pow2 node (m := 1) (n := 3) (p := 4)
    (by decide) (by decide) (by decide) (by decide +kernel) hA hB () ()

/-- At (1,7,8) the second verifier reaches [6,8) before [4,8).
The first proof supplies the different truncated right boundary [4,7). -/
theorem two_join_trace_178 :
    subproofShape 0 7 1 true = [(1,2),(2,4),(4,7)] ∧
    subproofShape 0 8 7 true = [(6,7),(7,8),(4,6),(0,4)] ∧
    subproofShape 0 8 1 true = [(1,2),(2,4),(4,8)] ∧
    newRootTrace 0 8 7 = [(6,7),(6,8),(4,8),(0,8)] := by
  decide +kernel

/-- At (5,6,7) the direct suffix already has a boundary at 6, giving a
non-power-of-two middle size with zero synthesized words. -/
theorem nonaligned_without_missing_567 :
    ¬pow2 6 ∧ subproofShape 0 7 5 true = [(4,5),(5,6),(6,7),(0,4)] ∧
      ((subproofShape 0 7 5 true).filter (fun I =>
        decide (I ∉ subproofShape 0 6 5 true ∧ I ∉ subproofShape 0 7 6 true))) = [] := by
  decide +kernel

end Minerva.Experiments.HistoryTreeSplice.Examples

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.restrictWord_boundary_cases' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.restrictWord_boundary_cases

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.layouts_134' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.layouts_134

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.missing_join_134' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.missing_join_134

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.repeated_digest_distinct_key_134' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.repeated_digest_distinct_key_134

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.accepted_legs_reject_concatenation_134' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.accepted_legs_reject_concatenation_134

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.two_join_trace_178' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.two_join_trace_178

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.nonaligned_without_missing_567' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.nonaligned_without_missing_567
