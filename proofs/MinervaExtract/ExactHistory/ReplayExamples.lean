import ExactHistory.ReplayRefinement
import ExactHistory.CausalityExamples

namespace ExactHistory.Replay.Examples

open Aeneas Aeneas.Std Result exact_history physical replay

private abbrev tables := Physical.Examples.tables
private abbrev configuration : physical.Configuration := ⟨tables⟩

def forward : Slice Std.Usize := ⟨[0#usize, 1#usize], by scalar_tac⟩
def backward : Slice Std.Usize := ⟨[1#usize, 0#usize], by scalar_tac⟩

private theorem forward_legal : Legal tables forward.val := by
  intro position inside
  have bound : position < 2 := inside
  have cases : position = 0 ∨ position = 1 := by omega
  rcases cases with rfl | rfl <;>
    simp [LegalStep, forward, tables, Physical.Examples.tables, SelectedBorn, Born]

private theorem backward_legal : Legal tables backward.val := by
  intro position inside
  have bound : position < 2 := inside
  have cases : position = 0 ∨ position = 1 := by omega
  rcases cases with rfl | rfl <;>
    simp [LegalStep, backward, tables, Physical.Examples.tables, SelectedBorn, Born]

private theorem exact_check (word : Slice Std.Usize) (legal : Legal tables word.val)
    (cost : work tables word.val = 7) :
    CheckedReplay.check configuration word 7#usize = ok (.Ok (⟨word⟩, 0#usize)) := by
  obtain ⟨r, hr, hp⟩ := check configuration Physical.Examples.valid word 7#usize
  cases r with
  | Err error => exact False.elim (hp ⟨legal, by change work tables word.val ≤ 7; omega⟩)
  | Ok pair =>
      obtain ⟨checked, remaining⟩ := pair
      have balance : 7 + remaining.val = 7 := by simpa only [cost, show (7#usize).val = 7 from rfl] using hp.2.2
      have zero : remaining = 0#usize := UScalar.eq_of_val_eq (by change remaining.val = 0; omega)
      have same : checked = ⟨word⟩ := by cases checked; cases hp.1; rfl
      simpa only [zero, same] using hr

theorem both_orders :
    CheckedReplay.check configuration forward 7#usize = ok (.Ok (⟨forward⟩, 0#usize)) ∧
      CheckedReplay.check configuration backward 7#usize = ok (.Ok (⟨backward⟩, 0#usize)) :=
  ⟨exact_check forward forward_legal (by decide), exact_check backward backward_legal (by decide)⟩

theorem insufficient_work :
    ¬∃ checked remaining, CheckedReplay.check configuration forward 6#usize = ok (.Ok (checked, remaining)) := by
  rw [check_iff configuration Physical.Examples.valid]
  have cost : work tables forward.val = 7 := by decide
  simp only [cost, show (6#usize).val = 6 from rfl, show ¬7 ≤ 6 by omega, and_false, not_false_eq_true]

def repeated : Slice Std.Usize := ⟨[0#usize, 0#usize], by scalar_tac⟩

theorem repeated_refused (budget : Std.Usize) :
    ¬∃ checked remaining, CheckedReplay.check configuration repeated budget = ok (.Ok (checked, remaining)) := by
  rw [check_iff configuration Physical.Examples.valid]
  rintro ⟨legal, _⟩
  have step := legal 1 (by decide)
  exact step.2.1 (by simp [repeated])

end ExactHistory.Replay.Examples

/-- info: 'ExactHistory.Replay.Examples.both_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.Examples.both_orders

/-- info: 'ExactHistory.Replay.Examples.insufficient_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.Examples.insufficient_work

/-- info: 'ExactHistory.Replay.Examples.repeated_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.Examples.repeated_refused
