import Minerva.Experiments.RunKoszul.TwoHillPlacement

namespace Minerva.Experiments.RunKoszul.TwoHillPlacement.Examples

open Relation

private def fits (gap : Nat) : Prop := gap ≤ 2

private def source : Placement fits fits :=
  ⟨0, 2, .leftFirst, by simp [fits], by simp [fits], by simp [MarkerOrder.ordered]⟩

private def target : Placement fits fits :=
  ⟨2, 0, .rightFirst, by simp [fits], by simp [fits], by simp [MarkerOrder.ordered]⟩

theorem gate_allows_reversal : ReflTransGen (Move (· = 1)) source target := by
  apply reachable_iff.mpr
  refine ⟨fun k _ high => ?_, fun k _ high => ?_, Or.inr ⟨1, ?_, ?_, rfl⟩⟩
  · exact high
  · exact high
  · intro k _ high
    exact Nat.le_trans high (by decide)
  · intro k _ high
    exact high

theorem overlap_without_gate_refuses : ¬ ReflTransGen (Move (fun _ => False)) source target := by
  intro route
  rcases (reachable_iff.mp route).2.2 with same | ⟨_, _, _, forbidden⟩
  · cases same
  · exact forbidden

private def hurdle (gap : Nat) : Prop := gap ≤ 2 ∧ gap ≠ 1

private def beforeHurdle : Placement hurdle fits :=
  ⟨0, 2, .leftFirst, by simp [hurdle], by simp [fits], by simp [MarkerOrder.ordered]⟩

private def afterHurdle : Placement hurdle fits :=
  ⟨2, 2, .leftFirst, by simp [hurdle], by simp [fits], by simp [MarkerOrder.ordered]⟩

/-- A permitted exchange somewhere cannot carry a token across a forbidden gap. -/
theorem equal_order_across_missing_gap_refuses :
    ¬ ReflTransGen (Move (fun _ => True)) beforeHurdle afterHurdle := by
  intro route
  have middle := (reachable_iff.mp route).1 1 (by decide) (by decide)
  exact middle.2 rfl

/--
info: 'Minerva.Experiments.RunKoszul.TwoHillPlacement.Examples.gate_allows_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gate_allows_reversal

/--
info: 'Minerva.Experiments.RunKoszul.TwoHillPlacement.Examples.overlap_without_gate_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overlap_without_gate_refuses

/--
info: 'Minerva.Experiments.RunKoszul.TwoHillPlacement.Examples.equal_order_across_missing_gap_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equal_order_across_missing_gap_refuses

end Minerva.Experiments.RunKoszul.TwoHillPlacement.Examples
