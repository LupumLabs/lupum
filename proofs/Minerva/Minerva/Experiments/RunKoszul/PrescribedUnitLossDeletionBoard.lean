import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionRelaxation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The allowance bitboard

Each residue has a bitboard indexed by deletion masks. Adding an axis keeps
the old boards in the lower half. The upper half uses the residue before the
new axis contributes its weight. This constructs the allowance table from
one layer of shifts and unions per name.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

open scoped BigOperators

variable {names : Nat}

private def axisWeight (weight : Fin names → ZMod 6) (i : Nat) : ZMod 6 :=
  if bound : i < names then weight ⟨i, bound⟩ else 0

private def residueBoard (weight : Fin names → ZMod 6) : Nat → ZMod 6 → Nat
  | 0, residue => if residue == 0 then 1 else 0
  | i + 1, residue =>
    residueBoard weight i residue |||
      (residueBoard weight i (residue - axisWeight weight i) <<< 2 ^ i)

private def maskResidue (weight : Fin names → ZMod 6) (mask count : Nat) : ZMod 6 :=
  ∑ i ∈ Finset.range count, if mask.testBit i then axisWeight weight i else 0

private theorem maskResidue_eq_of_bits (weight : Fin names → ZMod 6) {left right count : Nat}
    (same : ∀ i < count, left.testBit i = right.testBit i) :
    maskResidue weight left count = maskResidue weight right count := by
  apply Finset.sum_congr rfl
  intro i member
  rw [same i (Finset.mem_range.mp member)]

private theorem maskResidue_succ (weight : Fin names → ZMod 6) (mask count : Nat) :
    maskResidue weight mask (count + 1) =
      maskResidue weight mask count + (if mask.testBit count then axisWeight weight count else 0) :=
  Finset.sum_range_succ _ _

private theorem maskResidue_full (weight : Fin names → ZMod 6) (mask : Nat) :
    maskResidue weight mask names = ∑ i ∈ decodeMask mask, weight i := by
  rw [maskResidue, ← Fin.sum_univ_eq_sum_range, decodeMask, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [axisWeight, i.isLt]

private theorem testBit_residueBoard (weight : Fin names → ZMod 6) (count mask : Nat)
    (residue : ZMod 6) : (residueBoard weight count residue).testBit mask =
      (decide (mask < 2 ^ count) && decide (maskResidue weight mask count = residue)) := by
  induction count generalizing mask residue with
  | zero =>
    have oneBit : (1 : Nat).testBit mask = decide (mask < 1) := by
      change (2 ^ 0 : Nat).testBit mask = _
      rw [Nat.testBit_two_pow]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    by_cases same : residue = 0
    · subst residue
      simp [residueBoard, maskResidue, oneBit]
    · simp [residueBoard, maskResidue, same, Ne.symm same]
  | succ count ih =>
    simp only [residueBoard, Nat.testBit_or, Nat.testBit_shiftLeft, ih, maskResidue_succ]
    by_cases lower : mask < 2 ^ count
    · have upper : mask < 2 ^ (count + 1) := by rw [pow_succ]; omega
      simp [lower, not_le_of_gt lower, upper, Nat.testBit_lt_two_pow lower]
    · by_cases upper : mask < 2 ^ (count + 1)
      · have remaining : mask - 2 ^ count < 2 ^ count := by rw [pow_succ] at upper; omega
        have splitMask : 2 ^ count + (mask - 2 ^ count) = mask := by omega
        have top : mask.testBit count = true := by
          rw [← splitMask, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow remaining]
          rfl
        have rest : maskResidue weight (mask - 2 ^ count) count = maskResidue weight mask count := by
          apply maskResidue_eq_of_bits
          intro i below
          exact (Nat.testBit_two_pow_add_gt below _).symm.trans
            (congrArg (fun m => m.testBit i) splitMask)
        simp [lower, upper, Nat.le_of_not_gt lower, remaining, top, rest, eq_sub_iff_add_eq]
      · have remaining : ¬mask - 2 ^ count < 2 ^ count := by rw [pow_succ] at upper; omega
        simp [lower, upper, remaining]

/-- Pack the empty mask and all masks whose weight sum is one, two, three or four. -/
def allowedBoard (weight : Fin names → ZMod 6) : Nat :=
  1 ||| residueBoard weight names 1 ||| residueBoard weight names 2 |||
    residueBoard weight names 3 ||| residueBoard weight names 4

private theorem allowed_residue : ∀ r : ZMod 6,
    (decide (r = 1) || decide (r = 2) || decide (r = 3) || decide (r = 4)) =
      (r != 0 && r != 5) := by decide

/-- A bit in the fast table agrees with the deletion-weight test. -/
theorem allowedBoard_spec (weight : Fin names → ZMod 6) {mask : Nat} (bound : mask < 2 ^ names) :
    (allowedBoard weight).testBit mask = allowed weight mask := by
  have oneBit : (1 : Nat).testBit mask = (mask == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp only [allowedBoard, Nat.testBit_or, oneBit, testBit_residueBoard, bound,
    decide_true, Bool.true_and, maskResidue_full, allowed, Bool.or_assoc]
  cases mask == 0 <;> simp [← Bool.or_assoc, allowed_residue]

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion
