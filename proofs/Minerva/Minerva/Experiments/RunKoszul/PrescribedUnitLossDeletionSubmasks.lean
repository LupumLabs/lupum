import Mathlib.Data.Nat.Bitwise

/-!
# Bitboards of target submasks

A bitboard has one bit at each mask inside a target. A target bit at axis `i`
adds the upper half at offset `2 ^ i`, alongside the existing lower half.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

private def submaskPrefix (target : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 =>
    let lower := submaskPrefix target i
    if target.testBit i then lower ||| (lower <<< 2 ^ i) else lower

private theorem submaskPrefix_mem {target mask count : Nat} (bound : mask < 2 ^ count)
    (included : mask &&& target = mask) : (submaskPrefix target count).testBit mask = true := by
  induction count generalizing mask with
  | zero =>
    have zero : mask = 0 := by simpa using bound
    simp [submaskPrefix, zero]
  | succ count ih =>
    by_cases lower : mask < 2 ^ count
    · have oldBit := ih lower included
      cases targetBit : target.testBit count <;> simp [submaskPrefix, targetBit, oldBit]
    · have upper := Nat.le_of_not_gt lower
      let rest := mask - 2 ^ count
      have restBound : rest < 2 ^ count := by
        rw [pow_succ] at bound
        simp only [rest]
        omega
      have maskParts : 2 ^ count + rest = mask := by simp only [rest]; omega
      have targetContains (i : Nat) (masked : mask.testBit i = true) : target.testBit i = true := by
        have bitEq := congrArg (fun m => m.testBit i) included
        simpa [Nat.testBit_and, masked] using bitEq
      have maskTop : mask.testBit count = true := by
        rw [← maskParts, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow restBound]
        rfl
      have restIncluded : rest &&& target = rest := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases bit : rest.testBit i with
        | false => rfl
        | true =>
          have small : i < count := by
            by_contra! high
            have limit := restBound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) high)
            simp [Nat.testBit_lt_two_pow limit] at bit
          have maskBit : mask.testBit i = true := by
            rw [← maskParts, Nat.testBit_two_pow_add_gt small, bit]
          exact targetContains i maskBit
      simp [submaskPrefix, targetContains count maskTop, upper, ih restBound restIncluded, rest]

/-- A bitboard over all nonempty submasks of `target` on a fixed number of names. -/
def nonemptySubmaskBoard (names target : Nat) : Nat :=
  ((submaskPrefix target names) >>> 1) <<< 1

/-- Every nonempty submask of a target survives in its bitboard. -/
theorem nonemptySubmaskBoard_mem {names target mask : Nat} (positive : mask ≠ 0)
    (bound : mask < 2 ^ names) (included : mask &&& target = mask) :
    (nonemptySubmaskBoard names target).testBit mask = true := by
  have high : 1 ≤ mask := by omega
  have index : 1 + (mask - 1) = mask := by omega
  simp [nonemptySubmaskBoard, high, index, submaskPrefix_mem bound included]

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion
