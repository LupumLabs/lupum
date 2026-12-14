import Minerva.Verification.Intuit.SymbolicForcing.Arithmetic
import Minerva.Verification.Intuit.SymbolicForcing.Gcd

/-! Word-boundary and exact-work controls for the actual generated helpers.
No computation trusts a native evaluator, checker success, or semantic oracle. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples

open Aeneas Aeneas.Std Result intuit
open Arithmetic

private abbrev maximumWord : Std.Usize := core.num.Usize.MAX
private abbrev penultimateWord : Std.Usize :=
  Usize.ofNatCore (Usize.max - 1) (by
    have positive : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
    simp [Usize.max, Usize.numBits]
    omega)

private theorem two_inside : 2 < Usize.numBits := by
  rw [Usize.numBits_eq]
  have width := System.Platform.numBits_eq
  omega

theorem contains_empty_mask : symbolic.arithmetic.contains 0#usize 0#usize = ok false := by
  simpa using Arithmetic.contains 0#usize 0#usize (by have := two_inside; scalar_tac)

theorem contains_little_endian : symbolic.arithmetic.contains 5#usize 2#usize = ok true := by
  have bit : Nat.testBit 5 2 = true := by decide
  simpa [bit] using Arithmetic.contains 5#usize 2#usize (by simpa using two_inside)

theorem zero_width_has_no_atom : ∀ _ : Fin 0, False := fun atom => Fin.elim0 atom

theorem finite_maximum_distinct_infinity : decodeCutoff (.Finite maximumWord) ≠ decodeCutoff .Infinity := by
  simp [decodeCutoff]

theorem finite_maximum_less_infinity :
    symbolic.arithmetic.less (.Finite maximumWord) .Infinity = ok true := rfl

theorem infinity_not_less_finite :
    symbolic.arithmetic.less .Infinity (.Finite maximumWord) = ok false := rfl

theorem equality_not_less :
    symbolic.arithmetic.less (.Finite maximumWord) (.Finite maximumWord) = ok false := by
  rw [Arithmetic.less]
  simp

theorem minimum_finite_infinity :
    symbolic.arithmetic.minimum (.Finite maximumWord) .Infinity = ok (.Finite maximumWord) := rfl

theorem maximum_finite_infinity :
    symbolic.arithmetic.maximum (.Finite maximumWord) .Infinity = ok .Infinity := rfl

theorem infinity_increase_maximum :
    symbolic.arithmetic.increase .Infinity maximumWord = ok (.Ok .Infinity) :=
  Arithmetic.increase_infinity maximumWord

theorem finite_maximum_increase_zero :
    ∃ value, symbolic.arithmetic.increase (.Finite maximumWord) 0#usize = ok (.Ok (.Finite value)) ∧
      value.val = Usize.max := by
  obtain ⟨value, run, exactValue⟩ := Arithmetic.increase_finite_success maximumWord 0#usize (by scalar_tac)
  exact ⟨value, run, by simpa [maximumWord] using exactValue⟩

theorem finite_maximum_overflow :
    symbolic.arithmetic.increase (.Finite maximumWord) 1#usize = ok (.Err .Overflow) := by
  apply (Arithmetic.increase_refusal_iff _ _ _).mpr
  exact ⟨rfl, maximumWord, rfl, by scalar_tac⟩

theorem residue_wrap_two :
    ∃ value, symbolic.arithmetic.residue_add 1#usize 1#usize 2#usize = ok value ∧ value.val = 0 := by
  simpa using Arithmetic.residue_add 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac) (by scalar_tac)

/-- Modular addition does not require the ordinary word sum to fit. -/
theorem residue_add_maximum_without_sum_bound :
    Usize.max < penultimateWord.val + penultimateWord.val ∧
    ∃ value, symbolic.arithmetic.residue_add penultimateWord penultimateWord maximumWord = ok value ∧
      value.val = Usize.max - 2 := by
  have exactMaximum : maximumWord.val = Usize.max := by simp [maximumWord]
  have exactPenultimate : penultimateWord.val = Usize.max - 1 := by simp [penultimateWord]
  have maximumLarge : 2 < Usize.max := by scalar_tac
  refine ⟨by omega, ?_⟩
  obtain ⟨value, run, exactValue⟩ := Arithmetic.residue_add penultimateWord penultimateWord maximumWord
    (by scalar_tac) (by scalar_tac) (by scalar_tac)
  refine ⟨value, run, ?_⟩
  have split : penultimateWord.val + penultimateWord.val = (Usize.max - 2) + Usize.max := by omega
  rw [split, exactMaximum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at exactValue
  exact exactValue

theorem shift_wrap_two_three :
    ∃ value, symbolic.arithmetic.shift 0#usize 3#usize 2#usize = ok value ∧ value.val = 1 := by
  simpa using Arithmetic.shift 0#usize 3#usize 2#usize (by scalar_tac) (by scalar_tac)

theorem shift_zero_cost :
    ∃ value, symbolic.arithmetic.shift 1#usize 0#usize 2#usize = ok value ∧ value.val = 1 := by
  simpa using Arithmetic.shift 1#usize 0#usize 2#usize (by scalar_tac) (by scalar_tac)

theorem shift_modulus_one :
    ∃ value, symbolic.arithmetic.shift 0#usize maximumWord 1#usize = ok value ∧ value.val = 0 := by
  simpa only [show (0#usize).val = 0 by simp, show (1#usize).val = 1 by simp,
    Nat.mod_one] using Arithmetic.shift 0#usize maximumWord 1#usize (by scalar_tac) (by scalar_tac)

theorem shift_full_word_boundary :
    ∃ value, symbolic.arithmetic.shift 0#usize penultimateWord maximumWord = ok value ∧ value.val = 1 := by
  obtain ⟨value, run, exactValue⟩ := Arithmetic.shift 0#usize penultimateWord maximumWord
    (by scalar_tac) (by scalar_tac)
  refine ⟨value, run, ?_⟩
  rw [Nat.mod_eq_of_lt (show penultimateWord.val < maximumWord.val by scalar_tac)] at exactValue
  have eq : (0#usize).val + maximumWord.val - penultimateWord.val = 1 := by scalar_tac
  rw [eq, Nat.mod_eq_of_lt (show 1 < maximumWord.val by scalar_tac)] at exactValue
  exact exactValue

theorem singleton_normalization_level :
    ∃ value, symbolic.arithmetic.level maximumWord 0#usize 1#usize = ok (.Ok value) ∧
      value.val = Usize.max := by
  simpa [maximumWord] using Arithmetic.level maximumWord 0#usize 1#usize (by scalar_tac)

theorem zero_normalized_acquisition :
    (∃ source, symbolic.arithmetic.level 0#usize 1#usize 2#usize = ok (.Ok source) ∧ source.val = 0) ∧
    (∃ target, symbolic.arithmetic.level 1#usize 1#usize 2#usize = ok (.Ok target) ∧ target.val = 0) := by
  constructor
  · simpa using Arithmetic.level 0#usize 1#usize 2#usize (by scalar_tac)
  · simpa using Arithmetic.level 1#usize 1#usize 2#usize (by scalar_tac)

theorem level_ceiling_increment :
    ∃ value, symbolic.arithmetic.level 3#usize 0#usize 2#usize = ok (.Ok value) ∧ value.val = 2 := by
  simpa [Nat.ceilDiv_eq_add_pred_div] using Arithmetic.level 3#usize 0#usize 2#usize (by scalar_tac)

theorem level_phase_above_modulus :
    ∃ value, symbolic.arithmetic.level 3#usize 5#usize 2#usize = ok (.Ok value) ∧ value.val = 0 := by
  simpa using Arithmetic.level 3#usize 5#usize 2#usize (by scalar_tac)

theorem gcd_two_three_steps : Gcd.steps 2 3 = 3 := by
  rw [Gcd.steps_succ 2 3 (by decide), show 2 % 3 = 2 from rfl,
    Gcd.steps_succ 3 2 (by decide), show 3 % 2 = 1 from rfl,
    Gcd.steps_succ 2 1 (by decide), show 2 % 1 = 0 from rfl, Gcd.steps_zero]

theorem gcd_exact_work :
    ∃ pair, symbolic.arithmetic.gcd 2#usize 3#usize ⟨3#usize⟩ = ok (.Ok pair) ∧
      pair.1.val = 1 ∧ pair.2.remaining.val = 0 := by
  obtain ⟨result, run, outcome⟩ := Gcd.gcd 2#usize 3#usize ⟨3#usize⟩
  have count : Gcd.steps (2#usize).val (3#usize).val = 3 := by simpa using gcd_two_three_steps
  cases result with
  | Err refusal =>
    simp only [Gcd.Outcome] at outcome
    have budgetValue : (3#usize).val = 3 := by simp
    omega
  | Ok pair =>
    simp only [Gcd.Outcome] at outcome
    refine ⟨pair, run, ?_, ?_⟩
    · simpa using outcome.1
    · have budgetValue : (3#usize).val = 3 := by simp
      omega

theorem gcd_insufficient_work :
    symbolic.arithmetic.gcd 2#usize 3#usize ⟨2#usize⟩ = ok (.Err (.Budget .Work)) := by
  apply (Gcd.refusal_iff _ _ _ _).mpr
  exact ⟨rfl, by simpa using (show 2 < Gcd.steps 2 3 by rw [gcd_two_three_steps]; decide)⟩

theorem gcd_retains_spare_work :
    ∃ pair, symbolic.arithmetic.gcd 2#usize 3#usize ⟨5#usize⟩ = ok (.Ok pair) ∧
      pair.1.val = 1 ∧ pair.2.remaining.val = 2 := by
  obtain ⟨pair, run⟩ := (Gcd.success_iff 2#usize 3#usize ⟨5#usize⟩).mpr
    (by simp [gcd_two_three_steps])
  have exactValue := Gcd.success_value_budget _ _ _ pair run
  refine ⟨pair, run, by simpa using exactValue.1, ?_⟩
  have count : Gcd.steps (2#usize).val (3#usize).val = 3 := by simpa using gcd_two_three_steps
  have budgetValue : (5#usize).val = 5 := by simp
  have account := exactValue.2
  dsimp at account
  omega

theorem gcd_full_word_exact_one_iteration :
    ∃ pair, symbolic.arithmetic.gcd maximumWord maximumWord ⟨1#usize⟩ = ok (.Ok pair) ∧
      pair.1.val = Usize.max ∧ pair.2.remaining.val = 0 := by
  have count : Gcd.steps maximumWord.val maximumWord.val = 1 := by
    rw [Gcd.steps_succ _ _ (by scalar_tac), Nat.mod_self, Gcd.steps_zero]
  obtain ⟨pair, run⟩ := (Gcd.success_iff maximumWord maximumWord ⟨1#usize⟩).mpr (by rw [count]; simp)
  have exactValue := Gcd.success_value_budget _ _ _ pair run
  refine ⟨pair, run, by simpa [maximumWord] using exactValue.1, ?_⟩
  have budgetValue : (1#usize).val = 1 := by simp
  have account := exactValue.2
  dsimp at account
  omega

theorem gcd_zero_budget_nonzero_right :
    symbolic.arithmetic.gcd 0#usize 3#usize ⟨0#usize⟩ = ok (.Err (.Budget .Work)) := by
  apply (Gcd.refusal_iff _ _ _ _).mpr
  exact ⟨rfl, by simp [Gcd.steps_succ 0 3 (by decide)]⟩

theorem gcd_zero_right_no_work :
    symbolic.arithmetic.gcd maximumWord 0#usize ⟨0#usize⟩ = ok (.Ok (maximumWord, ⟨0#usize⟩)) :=
  Gcd.zero_right_no_charge maximumWord ⟨0#usize⟩

theorem gcd_both_zero_no_work :
    symbolic.arithmetic.gcd 0#usize 0#usize ⟨0#usize⟩ = ok (.Ok (0#usize, ⟨0#usize⟩)) :=
  Gcd.zero_right_no_charge 0#usize ⟨0#usize⟩

end Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.contains_empty_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.contains_empty_mask

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.contains_little_endian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.contains_little_endian

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.zero_width_has_no_atom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.zero_width_has_no_atom

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_distinct_infinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_distinct_infinity

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_less_infinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_less_infinity

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.infinity_not_less_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.infinity_not_less_finite

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.equality_not_less' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.equality_not_less

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.minimum_finite_infinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.minimum_finite_infinity

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.maximum_finite_infinity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.maximum_finite_infinity

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.infinity_increase_maximum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.infinity_increase_maximum

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_increase_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_increase_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.finite_maximum_overflow

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.residue_wrap_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.residue_wrap_two

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.residue_add_maximum_without_sum_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.residue_add_maximum_without_sum_bound

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_wrap_two_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_wrap_two_three

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_zero_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_zero_cost

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_modulus_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_modulus_one

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_full_word_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.shift_full_word_boundary

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.singleton_normalization_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.singleton_normalization_level

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.zero_normalized_acquisition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.zero_normalized_acquisition

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.level_ceiling_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.level_ceiling_increment

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.level_phase_above_modulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.level_phase_above_modulus

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_two_three_steps' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_two_three_steps

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_exact_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_exact_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_insufficient_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_insufficient_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_retains_spare_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_retains_spare_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_full_word_exact_one_iteration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_full_word_exact_one_iteration

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_zero_budget_nonzero_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_zero_budget_nonzero_right

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_zero_right_no_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_zero_right_no_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_both_zero_no_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ArithmeticExamples.gcd_both_zero_no_work
