import Aeneas

/-! Word and array operations used by the extracted bit-row checkers. -/

open Aeneas Aeneas.Std Result WP

namespace FixedBitRows

theorem shift_one_val (v : Std.Usize) (hv : v.val < 64) :
    ∃ i : Std.U64, (1#u64 <<< v : Result Std.U64) = ok i ∧ i.val = 2 ^ v.val := by
  obtain ⟨i, hi, hival, _⟩ := spec_imp_exists (Std.U64.ShiftLeft_spec 1#u64 v (by omega))
  refine ⟨i, hi, ?_⟩
  rw [hival]
  have h1 : (1#u64 : Std.U64).val = 1 := by simp
  rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.mod_eq_of_lt
  simp only [Std.U64.size, Std.U64.numBits]
  exact Nat.pow_lt_pow_right (by norm_num) hv

/-- Row `w` of a row array, zero out of range. -/
def arow (a : Array Std.U64 64#usize) (w : ℕ) : Std.U64 := a.val.getD w 0#u64

theorem index_eq_arow (a : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val < 64) :
    ∃ x, Array.index_usize a v = ok x ∧ x = arow a v.val := by
  obtain ⟨x, hx, hxv⟩ := spec_imp_exists (Array.index_usize_spec a v (by simp; omega))
  refine ⟨x, hx, ?_⟩
  rw [hxv]
  simp [arow, List.getD_eq_getElem?_getD]
  have hlen : a.val.length = 64 := a.property
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem arow_set (a : Array Std.U64 64#usize) (i : Std.Usize) (x : Std.U64) (hi : i.val < 64) (w : ℕ) :
    arow (a.set i x) w = if w = i.val then x else arow a w := by
  simp only [arow, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  have hlen : a.val.length = 64 := a.property
  by_cases h : w = i.val
  · subst h; simp [hlen, hi]
  · simp [h, Ne.symm h]

theorem arow_repeat (x : Std.U64) (w : ℕ) : arow (Array.repeat 64#usize x) w = if w < 64 then x else 0#u64 := by
  simp only [arow, Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs with h <;> simp_all

theorem arow_of_ge (a : Array Std.U64 64#usize) {w : ℕ} (hw : 64 ≤ w) : arow a w = 0#u64 := by
  have hlen : a.val.length = 64 := a.property
  simp [arow, hlen, hw]

end FixedBitRows
