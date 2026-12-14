import Lupum.Order.CheckpointFour
import Lupum.Order.CheckpointWord

/-! # Sharp four-block refusal witnesses -/

namespace Lupum.Order.Checkpoint

/-- For every exceptional allowance, some four-block refusal needs all
`4 + h + ⌊h²/4⌋` axes, with both terminals ordinary and exactly `h` exceptions. -/
theorem four_sharp (h : ℕ) :
    ∃ (n : ℕ) (O : Fin (n + 1) → Prop)
      (F : Fin (4 + h + h ^ 2 / 4) → Fin (n + 1) → Fin (n + 1) → Prop),
      O 0 ∧ O (Fin.last n) ∧ Nat.card {v // ¬ O v} = h ∧ (∀ a, Legal O (F a)) ∧
      Refuses (joint F Finset.univ) 0 (Fin.last n) 4 ∧
      ∀ S, Refuses (joint F S) 0 (Fin.last n) 4 → S = Finset.univ := by
  obtain ⟨n, O, d, bot, top, count, word, lower⟩ := balanced_word (b := 4) (by decide) h
  have upper := (word.maximal O).fourRoles bot top |>.bound
  rw [count] at upper
  obtain ⟨F, legal, law⟩ := (word.maximal O).realize (le_antisymm upper lower)
  exact ⟨n, O, F, bot, top, count, legal, (law _).mpr rfl, fun S => (law S).mp⟩

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.four_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.four_sharp
