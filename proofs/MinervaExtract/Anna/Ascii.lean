import Anna.Funs

/-! A bounded lookahead may skip only complete ASCII scalars. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.utf8

namespace Anna.Ascii

def All (xs : List Std.U8) : Prop := ∀ x ∈ xs, x.val < 128

private theorem append (xs ys : List Std.U8) : All (xs ++ ys) ↔ All xs ∧ All ys := by
  simp [All, or_imp, forall_and]

private theorem high (a b : Std.U8) :
    (a ||| b).val < 128 ↔ a.val < 128 ∧ b.val < 128 := by
  rw [UScalar.val_or]
  exact ⟨fun h => ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩,
    fun h => Nat.or_lt_two_pow (n := 7) h.1 h.2⟩

/-- OR retains the high bit of any non-ASCII byte in the block. -/
theorem block_exact (bytes : Slice Std.U8) :
    ∃ b, ascii_block bytes = ok b ∧ (b = true ↔ All bytes.val) := by
  let inv := fun s : Std.U8 × Std.Usize =>
    s.2.val ≤ bytes.val.length ∧ (s.1.val < 128 ↔ All (bytes.val.take s.2.val))
  have run : ascii_block_loop bytes 0#u8 0#usize ⦃ m => m.val < 128 ↔ All bytes.val ⦄ := by
    unfold ascii_block_loop
    apply loop.spec_decr_nat (inv := inv) (measure := fun s => bytes.val.length - s.2.val)
    · rintro ⟨mask, i⟩ ⟨le, seen⟩
      change i.val ≤ bytes.val.length at le
      change mask.val < 128 ↔ All (bytes.val.take i.val) at seen
      simp only [ascii_block_loop.body]
      by_cases more : i < bytes.len
      · have lt : i.val < bytes.val.length := by simpa using more
        obtain ⟨b, read, bv⟩ := spec_imp_exists (bytes.index_usize_spec i lt)
        obtain ⟨j, inc, value⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have succ : j.val = i.val + 1 := by simpa using value
        simp only [more, ite_true, read, inc, lift, bind_tc_ok, spec_ok]
        refine ⟨⟨by change j.val ≤ bytes.val.length; omega, ?_⟩, by omega⟩
        change (mask ||| b).val < 128 ↔ All (bytes.val.take j.val)
        rw [high, seen, succ, List.take_succ_eq_append_getElem lt, ← bv, append]
        simp [All]
      · have last : bytes.val.length ≤ i.val := by simpa using more
        simp only [more, ite_false, spec_ok]
        rwa [List.take_of_length_le last] at seen
    · simp [inv, All]
  obtain ⟨m, hm, exactMask⟩ := spec_imp_exists run
  simp only [ascii_block, hm, bind_tc_ok]
  exact ⟨_, rfl, by simpa using exactMask⟩

/-- info: 'Anna.Ascii.block_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block_exact

/-- Both scans take exactly the next 128 bytes or the remaining suffix. -/
theorem next_block (bytes : Slice Std.U8) (i : Std.Usize) (lt : i.val < bytes.val.length) :
    ∃ j sub, block_end i bytes.len = ok j ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := i, «end» := j } = ok sub ∧
      j.val = min (i.val + 128) bytes.val.length ∧
      bytes.val.take j.val = bytes.val.take i.val ++ sub.val ∧
      bytes.val.drop i.val = sub.val ++ bytes.val.drop j.val ∧
      sub.val = (bytes.val.drop i.val).take 128 := by
  obtain ⟨left, sub, lv, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := bytes.len) (y := i) (by simpa using lt.le))
  obtain ⟨n, clamp, eq⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec left 128#usize)
  have size : n.val = min (bytes.val.length - i.val) 128 := by simp [eq, lv]
  have safe : i.val + n.val ≤ bytes.val.length := by omega
  obtain ⟨j, inc, jv⟩ := spec_imp_exists (UScalar.add_spec (x := i) (y := n) (by
    rw [UScalar.max_USize_eq]; exact safe.trans bytes.length_ineq))
  have ordered : i.val ≤ j.val := by omega
  have fits : j.val ≤ bytes.val.length := by omega
  obtain ⟨slice, get, values, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := i, «end» := j } bytes ordered fits)
  change slice.val = (bytes.val.drop i.val).take (j.val - i.val) at values
  refine ⟨j, slice, by simp only [block_end, sub, clamp, inc, bind_tc_ok], get, by omega, ?_, ?_, ?_⟩
  · rw [values, ← List.take_add, Nat.add_sub_of_le ordered]
  · have join := List.take_append_drop (j.val - i.val) (bytes.val.drop i.val)
    rw [List.drop_drop, Nat.add_sub_of_le ordered, ← values] at join
    exact join.symm
  · have count : j.val - i.val = min 128 (bytes.val.drop i.val).length := by
      rw [List.length_drop]
      omega
    rw [values, count, ← List.take_take, List.take_length]

/-- info: 'Anna.Ascii.next_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_block

/-- Each successful lookahead consumes a nonempty block of at most
    128 bytes. The ASCII scan stops at the first mixed block. -/
theorem prefix_safe (bytes : Slice Std.U8) :
    ∃ n, ascii_prefix bytes = ok n ∧ n.val ≤ bytes.val.length ∧ All (bytes.val.take n.val) ∧
      (n.val < bytes.val.length →
        n.val % 128 = 0 ∧ ¬All ((bytes.val.drop n.val).take 128)) := by
  let inv := fun i : Std.Usize => i.val ≤ bytes.val.length ∧ All (bytes.val.take i.val) ∧
    (i.val < bytes.val.length → i.val % 128 = 0)
  suffices run : ascii_prefix bytes ⦃ n => n.val ≤ bytes.val.length ∧ All (bytes.val.take n.val) ∧
      (n.val < bytes.val.length →
        n.val % 128 = 0 ∧ ¬All ((bytes.val.drop n.val).take 128)) ⦄ from spec_imp_exists run
  unfold ascii_prefix ascii_prefix_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => bytes.val.length - i.val)
  · rintro i ⟨le, valid, aligned⟩
    simp only [ascii_prefix_loop.body]
    by_cases more : i < bytes.len
    · have lt : i.val < bytes.val.length := by simpa using more
      obtain ⟨j, slice, bound, get, val, sliceEq, _, window⟩ := next_block bytes i lt
      have fits : j.val ≤ bytes.val.length := by omega
      obtain ⟨b, call, result⟩ := block_exact slice
      simp only [more, ite_true, bound, get, call, bind_tc_ok]
      cases b with
      | true =>
        simp only [ite_true, spec_ok]
        refine ⟨⟨fits, ?_, ?_⟩, by omega⟩
        · rw [sliceEq, append]
          exact ⟨valid, result.mp rfl⟩
        · have := aligned lt
          omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        rw [window] at result
        exact ⟨le, valid, fun h => ⟨aligned h, fun all => Bool.noConfusion (result.mpr all)⟩⟩
    · simp only [more, ite_false, spec_ok]
      have last : bytes.val.length ≤ i.val := by simpa using more
      exact ⟨le, valid, fun h => False.elim (Nat.not_lt.mpr last h)⟩
  · simp [inv, All]

/-- info: 'Anna.Ascii.prefix_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_safe

end Anna.Ascii
