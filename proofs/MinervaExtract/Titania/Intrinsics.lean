/- Exact intrinsic models selected by the Titania extraction. -/
import Titania.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open MinervaOrder.HistoryTree

namespace TitaniaExtract

theorem trailingZeros_model (value : Std.U64) (nonzero : value.val ≠ 0) :
    ∃ result : Std.U32,
      core.num.U64.trailing_zeros value = ok result ∧
        result.val = trailingZeros value.val := by
  simp only [core.num.U64.trailing_zeros, nonzero, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  exact Std.U32.ofNatCore_val_eq _

theorem trailingZeros_zero_model (value : Std.U64) (zero : value.val = 0) :
    ∃ result : Std.U32,
      core.num.U64.trailing_zeros value = ok result ∧ result.val = 64 := by
  simp only [core.num.U64.trailing_zeros, zero, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  exact Std.U32.ofNatCore_val_eq _

theorem trailingOnes_model (value : Std.U64) :
    ∃ result : Std.U32,
      core.num.U64.trailing_ones value = ok result ∧
        result.val = trailingOnes value.val := by
  refine ⟨_, rfl, ?_⟩
  exact Std.U32.ofNatCore_val_eq _

theorem ilog2_model {value : Std.Usize} (nonzero : value.val ≠ 0) :
    (do
      let result ← core.num.Usize.ilog2 value
      ok result.val) = ok (Nat.log 2 value.val) := by
  simp [core.num.Usize.ilog2, nonzero]

theorem ilog2_zero_refuses (value : Std.Usize) (zero : value.val = 0) :
    core.num.Usize.ilog2 value = fail panic := by
  simp [core.num.Usize.ilog2, zero]

@[step]
theorem ilog2_spec (value : Std.Usize) (nonzero : value.val ≠ 0) :
    core.num.Usize.ilog2 value
      ⦃ result => result.val = Nat.log 2 value.val ⦄ := by
  simp [core.num.Usize.ilog2, nonzero, WP.spec_ok]

theorem isPowerOfTwo_model (value : Std.U64) :
    core.num.U64.is_power_of_two value =
      ok (decide value.val.isPowerOfTwo) := rfl

end TitaniaExtract

/-- info: 'TitaniaExtract.trailingZeros_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.trailingZeros_model

/-- info: 'TitaniaExtract.trailingZeros_zero_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.trailingZeros_zero_model

/-- info: 'TitaniaExtract.trailingOnes_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.trailingOnes_model

/-- info: 'TitaniaExtract.ilog2_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.ilog2_model

/-- info: 'TitaniaExtract.ilog2_zero_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.ilog2_zero_refuses

/-- info: 'TitaniaExtract.ilog2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.ilog2_spec

/-- info: 'TitaniaExtract.isPowerOfTwo_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.isPowerOfTwo_model
