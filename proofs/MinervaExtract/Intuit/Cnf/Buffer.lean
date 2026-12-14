import Intuit.Memory

/-! Contiguous writes compose without changing the surrounding caller storage. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result WP intuit

def patch {α : Type} (storage : Slice α) (start : ℕ) : List α → Slice α
  | [] => storage
  | value :: rest => patch (storage.setAtNat start value) (start + 1) rest

theorem patch_length {α : Type} (storage : Slice α) (start : ℕ) (values : List α) :
    (patch storage start values).val.length = storage.val.length := by
  induction values generalizing storage start with
  | nil => rfl
  | cons value rest ih => simp only [patch, ih, Slice.setAtNat, List.length_set]

theorem patch_append {α : Type} (storage : Slice α) (start : ℕ) (left right : List α) :
    patch storage start (left ++ right) = patch (patch storage start left) (start + left.length) right := by
  induction left generalizing storage start with
  | nil => simp [patch]
  | cons value rest ih =>
    simp only [List.cons_append, patch, ih, List.length_cons]
    congr 1
    omega

theorem patch_getD {α : Type} (storage : Slice α) (fallback : α) (start : ℕ) (values : List α)
    (capacity : start + values.length ≤ storage.val.length) (i : ℕ) :
    (patch storage start values).val.getD i fallback =
      if start ≤ i ∧ i < start + values.length then values.getD (i - start) fallback
      else storage.val.getD i fallback := by
  induction values generalizing storage start with
  | nil => simp [patch]
  | cons value rest ih =>
    have inside : start < storage.val.length := by simp only [List.length_cons] at capacity; omega
    have updated : (storage.setAtNat start value).val.getD i fallback =
        if start = i then value else storage.val.getD i fallback := by
      simp only [Slice.setAtNat, List.getD, List.getElem?_set, inside, ite_true]
      split <;> simp_all
    rw [patch, ih (storage.setAtNat start value) (start + 1) (by
      simp only [Slice.setAtNat, List.length_set]; simp only [List.length_cons] at capacity; omega)]
    rw [updated]
    by_cases equal : start = i
    · subst i
      simp
    · by_cases lower : start < i
      · have index : i - start = (i - (start + 1)) + 1 := by omega
        simp only [List.length_cons, index, List.getD_cons_succ, if_neg equal]
        have endEq : start + 1 + rest.length = start + (rest.length + 1) := by omega
        rw [endEq]
        simp only [show start + 1 ≤ i from by omega, show start ≤ i from by omega]
      · have less : i < start := by omega
        simp only [List.length_cons, if_neg equal, show ¬(start + 1 ≤ i ∧ i < start + 1 + rest.length) from by omega,
          show ¬(start ≤ i ∧ i < start + (rest.length + 1)) from by omega, ite_false]

theorem output_prefix {α : Type} (storage : Slice α) (count : Std.Usize)
    (capacity : count.val ≤ storage.val.length) :
    ∃ result, core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice α) storage { «end» := count } = ok result ∧
      result.val = storage.val.take count.val ∧ result.val.length = count.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨result, run, contents, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } storage capacity)
  exact ⟨result, run, by simpa only [List.slice_zero_j] using contents, size⟩

theorem patch_prefix {α : Type} (storage : Slice α) (values : List α)
    (capacity : values.length ≤ storage.val.length) :
    (patch storage 0 values).val.take values.length = values := by
  apply List.ext_getElem
  · simp [patch_length, capacity]
  · intro i hi hj
    have found := patch_getD storage values[i] 0 values (by omega) i
    simp only [Nat.zero_le, Nat.zero_add, Nat.sub_zero, hj, and_self, ite_true] at found
    have inside : i < (patch storage 0 values).val.length := by rw [patch_length]; omega
    have indexed : (patch storage 0 values).val[i] = values[i] := by
      simpa [List.getD, inside, hj] using found
    simpa only [List.getElem_take] using indexed

end Intuit.Cnf

/-- info: 'Intuit.Cnf.patch_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.patch_length

/-- info: 'Intuit.Cnf.patch_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.patch_append

/-- info: 'Intuit.Cnf.patch_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.patch_getD

/-- info: 'Intuit.Cnf.output_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.output_prefix

/-- info: 'Intuit.Cnf.patch_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.patch_prefix
