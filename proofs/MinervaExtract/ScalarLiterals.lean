import Aeneas

open Aeneas Aeneas.Std
set_option autoImplicit false

namespace MinervaExtract.ScalarLiterals

/-- Direct finite positivity, avoiding the generic scalar bounds theorem. -/
theorem powerPositive (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n positive => exact Nat.mul_pos positive (Nat.zero_lt_succ 1)

def zeroU64 : U64 := UScalar.ofNatCore 0 (powerPositive 64)
def oneU64 : U64 := UScalar.ofNatCore 1 (by decide)

/-- The fixed maximum payload, with a direct finite range proof. -/
def maxU64 : U64 := U64.ofNatCore U64.rMax (by decide)

theorem maxU64_val : maxU64.val = U64.rMax := rfl

end MinervaExtract.ScalarLiterals

/-- info: 'MinervaExtract.ScalarLiterals.powerPositive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ScalarLiterals.powerPositive

/-- info: 'MinervaExtract.ScalarLiterals.zeroU64' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ScalarLiterals.zeroU64

/-- info: 'MinervaExtract.ScalarLiterals.oneU64' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ScalarLiterals.oneU64

/-- info: 'MinervaExtract.ScalarLiterals.maxU64' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ScalarLiterals.maxU64

/-- info: 'MinervaExtract.ScalarLiterals.maxU64_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ScalarLiterals.maxU64_val
