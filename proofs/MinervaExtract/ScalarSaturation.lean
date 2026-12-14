/- Supported-target saturation laws shared by extracted proofs. -/
import Aeneas

open Aeneas Aeneas.Std Result

@[rust_fun "core::num::{u64}::saturating_mul"]
def core.num.U64.saturating_mul (left right : Std.U64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat _ (min Std.U64.max (left.val * right.val))⟩

namespace MinervaExtract.ScalarSaturation

/-- `usize` saturating addition exposes its mathematical minimum. -/
theorem usize_saturating_add_val (left right : Std.Usize) :
    (UScalar.saturating_add left right).val =
      min Std.Usize.max (left.val + right.val) := by
  have leftBound := left.hBounds
  have rightBound := right.hBounds
  simp only [UScalar.saturating_add, UScalar.max_def, UScalar.val,
    Std.Usize.max, Std.Usize.numBits] at *
  rw [BitVec.toNat_ofNat]
  simp only [UScalarTy.numBits] at *
  cases System.Platform.numBits_eq <;> simp_all

/-- Representable `usize` sums do not saturate. -/
theorem usize_saturating_add_exact (left right : Std.Usize)
    (within : left.val + right.val ≤ Std.Usize.max) :
    (core.num.Usize.saturating_add left right).val = left.val + right.val := by
  change (UScalar.saturating_add left right).val = _
  rw [usize_saturating_add_val]
  omega

/-- `u64` saturating addition exposes its mathematical minimum. -/
theorem u64_saturating_add_val (left right : Std.U64) :
    (core.num.U64.saturating_add left right).val =
      min (2 ^ 64 - 1) (left.val + right.val) := by
  have leftBound := left.hBounds
  have rightBound := right.hBounds
  change (UScalar.saturating_add left right).val = _
  simp only [UScalar.saturating_add, UScalar.max_def, UScalar.val] at *
  rw [BitVec.toNat_ofNat]
  simp only [UScalarTy.numBits] at *
  omega

/-- Representable `u64` sums do not saturate. -/
theorem u64_saturating_add_exact (left right : Std.U64)
    (within : left.val + right.val ≤ Std.U64.max) :
    (core.num.U64.saturating_add left right).val = left.val + right.val := by
  rw [u64_saturating_add_val]
  simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at within
  omega

/-- Incrementing a `u64` exposes its capped natural value. -/
theorem u64_saturating_add_one_val (value : Std.U64) :
    (core.num.U64.saturating_add value 1#u64).val =
      min (2 ^ 64 - 1) (value.val + 1) := by
  rw [u64_saturating_add_val]
  simp

end MinervaExtract.ScalarSaturation

/-! These laws expose the supported-target scalar-model footprint. -/

/-- info: 'MinervaExtract.ScalarSaturation.usize_saturating_add_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ScalarSaturation.usize_saturating_add_val

/-- info: 'MinervaExtract.ScalarSaturation.usize_saturating_add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ScalarSaturation.usize_saturating_add_exact

/-- info: 'MinervaExtract.ScalarSaturation.u64_saturating_add_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ScalarSaturation.u64_saturating_add_val

/-- info: 'MinervaExtract.ScalarSaturation.u64_saturating_add_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ScalarSaturation.u64_saturating_add_exact

/-- info: 'MinervaExtract.ScalarSaturation.u64_saturating_add_one_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ScalarSaturation.u64_saturating_add_one_val
