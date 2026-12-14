/- Target-width scalar casts shared by extracted proofs. -/
import Aeneas

open Aeneas Aeneas.Std

namespace MinervaExtract.ScalarCasts

/-- Casting a supported pointer-width value to `u64` is exact. -/
theorem usize_to_u64_val (value : Std.Usize) :
    (UScalar.cast .U64 value).val = value.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]

end MinervaExtract.ScalarCasts

/-! The supported-target cast law exposes the scalar-model footprint. -/

/-- info: 'MinervaExtract.ScalarCasts.usize_to_u64_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ScalarCasts.usize_to_u64_val
