import Anna.Overlap

/-! Products of unbounded counts agree with the extracted checked
    multiplication even if an earlier size has already saturated. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.common

namespace Anna.Overlap

private theorem sat_left (m n : Nat) : sat (sat m * n) = sat (m * n) := by
  by_cases zero : n = 0
  · simp [zero]
  unfold sat
  have le := Nat.le_mul_of_pos_right (UScalar.max .Usize) (Nat.pos_of_ne_zero zero)
  rcases le_total m (UScalar.max .Usize) with fits | large
  · rw [min_eq_right fits]
  · rw [min_eq_left large, min_eq_left le, min_eq_left (le.trans (Nat.mul_le_mul_right _ large))]

theorem repeated_exact {a b : Std.Usize} {m n : Nat} (x : a.val = sat m) (y : b.val = sat n) :
    ∃ k, repeated a b = ok k ∧ k.val = sat (m * n) := by
  have product : sat (a.val * b.val) = sat (m * n) := by
    rw [x, y, sat_left, Nat.mul_comm, sat_left, Nat.mul_comm]
  rw [← product]
  have h := core.num.checked_mul_UScalar_bv_spec a b
  simp only [repeated, lift, bind_tc_ok]
  cases eq : Usize.checked_mul a b with
  | none =>
    unfold Usize.checked_mul at eq
    rw [eq] at h
    change UScalar.max .Usize < a.val * b.val at h
    refine ⟨_, rfl, ?_⟩
    rw [sat, min_eq_left h.le]
    simp [core.num.Usize.MAX, UScalar.max_USize_eq]
  | some k =>
    unfold Usize.checked_mul at eq
    rw [eq] at h
    have fits : a.val * b.val ≤ UScalar.max .Usize := h.1
    exact ⟨_, rfl, by rw [sat, min_eq_right fits]; exact h.2.1⟩

/-- info: 'Anna.Overlap.repeated_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeated_exact

theorem min_exact (m n : Std.Usize) :
    ∃ k, core.cmp.Ord.min.trait_default core.cmp.OrdUsize m n = ok k ∧
      k.val = sat (min m.val n.val) := by
  obtain ⟨k, run, size⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_Usize.spec m n)
  have count : k.val = min m.val n.val := by simp [size]
  exact ⟨_, run, by rw [← count, sat_val]⟩

/-- info: 'Anna.Overlap.min_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms min_exact

theorem sat_one : (1#usize).val = sat 1 := (sat_val 1#usize).symm

/-- info: 'Anna.Overlap.sat_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sat_one

theorem sat_two : (2#usize).val = sat 2 := (sat_val 2#usize).symm

/-- info: 'Anna.Overlap.sat_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sat_two

end Anna.Overlap
