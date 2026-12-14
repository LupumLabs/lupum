import OptionModel

/-! Executable model of the query's external primitives. -/

open Aeneas Aeneas.Std Result

namespace or

@[rust_fun "core::num::{u64}::count_ones"]
def core.num.U64.count_ones (mask : Std.U64) : Result Std.U32 :=
  ok (Std.U32.ofNatCore ((List.range 64).filter mask.val.testBit).length (by
    apply lt_of_le_of_lt (List.length_filter_le _ _)
    rw [List.length_range]
    decide))

private theorem count_le_width (mask : Std.U64) : mask.bv.ctz.toNat ≤ 64 := by
  have h := BitVec.clz_le (x := mask.bv.reverse)
  rw [BitVec.le_def] at h
  exact h

@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros (mask : Std.U64) : Result Std.U32 :=
  ok (Std.U32.ofNatCore mask.bv.ctz.toNat
    (lt_of_le_of_lt (count_le_width mask) (by decide)))

end or

namespace Issy.Bisimulation.Writer

theorem count_ones_spec (mask : Std.U64) :
    ∃ n, or.core.num.U64.count_ones mask = ok n ∧
      n.val = ((List.range 64).filter mask.val.testBit).length :=
  ⟨_, rfl, Std.U32.ofNatCore_val_eq ..⟩

/-- info: 'Issy.Bisimulation.Writer.count_ones_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.count_ones_spec

/-- Rust counts the whole word on zero and returns the first set bit otherwise. -/
theorem trailing_zeros_spec (mask : Std.U64) :
    ∃ count, or.core.num.U64.trailing_zeros mask = ok count ∧
      (mask.val = 0 → count.val = 64) ∧
      (mask.val ≠ 0 → count.val < 64 ∧ mask.val.testBit count.val = true) ∧
      ∀ i, i < count.val → mask.val.testBit i = false := by
  refine ⟨_, rfl, ?_⟩
  rw [Std.U32.ofNatCore_val_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have zero : mask.bv = 0#64 := BitVec.eq_of_toNat_eq hz
    have eq := BitVec.clz_eq_iff_eq_zero.mpr (BitVec.reverse_eq_zero_iff.mpr zero)
    exact congrArg BitVec.toNat eq
  · intro hn
    have nz : mask.bv ≠ 0#64 := fun h => hn (congrArg BitVec.toNat h)
    have lt := BitVec.ctz_lt_iff_ne_zero.mpr nz
    rw [BitVec.lt_def] at lt
    exact ⟨lt, BitVec.getLsbD_true_ctz_of_ne_zero nz⟩
  · exact fun _ h => BitVec.getLsbD_false_of_lt_ctz h

/-- info: 'Issy.Bisimulation.Writer.trailing_zeros_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.trailing_zeros_spec

end Issy.Bisimulation.Writer
