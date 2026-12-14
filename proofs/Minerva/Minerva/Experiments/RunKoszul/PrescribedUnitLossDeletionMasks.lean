import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionRelaxation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

variable {names : Nat}

def encodeMask (set : Finset (Fin names)) : Nat :=
  set.fold (· ||| ·) 0 fun i => 2 ^ i.val

theorem decode_zero : decodeMask (names := names) 0 = ∅ := by
  ext i
  simp [decodeMask]

theorem decode_union (left right : Nat) :
    decodeMask (names := names) (left ||| right) = decodeMask left ∪ decodeMask right := by
  ext i
  simp [decodeMask]

theorem encode_lt (set : Finset (Fin names)) : encodeMask set < 2 ^ names := by
  induction set using Finset.induction_on with
  | empty => simp [encodeMask]
  | @insert i rest fresh ih =>
    simp only [encodeMask, Finset.fold_insert fresh]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

theorem decode_encode (set : Finset (Fin names)) : decodeMask (encodeMask set) = set := by
  induction set using Finset.induction_on with
  | empty => exact decode_zero
  | @insert i rest fresh ih =>
    simp only [encodeMask, Finset.fold_insert fresh]
    rw [decode_union]
    change decodeMask (2 ^ i.val) ∪ decodeMask (encodeMask rest) = _
    rw [ih]
    ext j
    simp [decodeMask, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

theorem and_eq_of_decode_subset {left right : Nat} (bound : left < 2 ^ names)
    (subset : decodeMask (names := names) left ⊆ decodeMask right) : left &&& right = left := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases inLeft : left.testBit i = true
  · have small : i < names := by
      by_contra! large
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
        (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) large))).symm.trans inLeft)
    have inRight : right.testBit i = true := by
      simpa [decodeMask] using subset (a := ⟨i, small⟩) (by simpa [decodeMask] using inLeft)
    simp [inLeft, inRight]
  · rw [Bool.eq_false_iff.mpr inLeft]
    rfl

/-- The number of names decoded from a mask is its count of set axes. -/
theorem decodeMask_card_eq_bitCount (mask : Nat) :
    (decodeMask (names := names) mask).card =
      (List.range names).countP (fun i => mask.testBit i) := by
  have range : (List.finRange names).map (fun i => i.val) = List.range names := by
    apply List.ext_getElem <;> simp
  unfold decodeMask
  rw [← range, List.countP_map, List.countP_eq_length_filter, Finset.card, Finset.filter_val,
    Finset.val_univ_fin, Multiset.filter_coe, Multiset.coe_card]
  simp only [Bool.decide_eq_true]
  rfl

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion
