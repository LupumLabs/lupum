import Anna.Words

/-! An unsigned flag word may set only bits advertised by its mask. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix Anna.Intervals Anna.Words

namespace Anna.Flags

def Allowed (bits mask : Nat) : Prop :=
  ∀ i, bits.testBit i = true → mask.testBit i = true

def Completes (little : Bool) (xs : List Std.U8) (missing mask : Nat) : Prop :=
  ∃ ys : List Std.U8, ys.length = missing ∧ Allowed (value (digits little (xs ++ ys))) mask

theorem mask_eq (x m : Nat) : x &&& m = x ↔ Allowed x m := by
  constructor
  · intro eq i
    have h := congrArg (fun n : Nat => n.testBit i) eq
    simpa only [Nat.testBit_and, Bool.and_eq_left_iff_imp] using h
  · intro allow
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Bool.and_eq_left_iff_imp]
    exact allow i

private theorem power (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; rfl

/-- Unseen bits can all be zero. No choice of them can clear an observed bit. -/
theorem visible (little : Bool) (xs : List Std.U8) (missing mask : Nat) :
    Allowed (value (digits little xs)) (mask >>> (if little then 0 else 8 * missing)) ↔
      Completes little xs missing mask := by
  obtain ⟨zeros, hn, hz⟩ := encode missing 0 (by positivity)
  cases little with
  | true =>
    simp only [digits, ite_true, Nat.shiftRight_zero, Completes]
    constructor
    · intro h
      exact ⟨zeros, hn, by simpa [Intervals.append, hz] using h⟩
    · rintro ⟨ys, _, h⟩ i hi
      have modEq : value (xs ++ ys) % 2 ^ (8 * xs.length) = value xs := by
        rw [← power, Intervals.append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound xs)]
      apply h i
      rw [← modEq, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
      exact hi.2
  | false =>
    simp only [digits, Bool.false_eq_true, ite_false, Completes]
    constructor
    · intro h
      refine ⟨zeros.reverse, by simpa using hn, ?_⟩
      rw [List.reverse_append, List.reverse_reverse, Intervals.append, hz, zero_add,
        hn, power, Nat.mul_comm, ← Nat.shiftLeft_eq]
      intro i hi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
      have bit := h _ hi.2
      rwa [Nat.testBit_shiftRight, Nat.add_sub_of_le hi.1] at bit
    · rintro ⟨ys, len, h⟩ i hi
      have small := bound ys.reverse
      rw [List.length_reverse, len] at small
      have divEq : value (xs ++ ys).reverse >>> (8 * missing) = value xs.reverse := by
        rw [Nat.shiftRight_eq_div_pow, ← power, List.reverse_append, Intervals.append,
          List.length_reverse, len, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt small, zero_add]
      rw [← divEq, Nat.testBit_shiftRight] at hi
      rw [Nat.testBit_shiftRight]
      exact h _ hi

/-- info: 'Anna.Flags.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms visible

theorem shift (little : Bool) (width n : Std.Usize)
    (len : n.val ≤ width.val) (pos : 0 < n.val) (small : width.val ≤ 8) :
    ∃ s, (if little then ok 0#usize else do
            let k ← width - n
            8#usize * k) = ok s ∧
      s.val = (if little then 0 else 8 * (width.val - n.val)) ∧ s.val < 64 := by
  cases little
  · obtain ⟨k, hk, kv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := width) (y := n) len)
    obtain ⟨s, hs, sv⟩ := spec_imp_exists
      (UScalar.mul_spec (x := 8#usize) (y := k) (by scalar_tac))
    have size : s.val = 8 * (width.val - n.val) := by simp [sv, kv]
    exact ⟨s, by simp [hk, hs], size, by omega⟩
  · exact ⟨_, rfl, rfl, by decide⟩

/-- The extracted check consumes exactly one word, stops at a completable cut,
    or rejects precisely when every completion sets a forbidden bit. -/
private theorem flags_clipped (little : Bool) (width : Std.Usize) (bytes : Slice Std.U8) (mask : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) (clip : bytes.val.length ≤ width.val) :
    ∃ r, flags little width bytes mask = ok r ∧
      let fits := Completes little bytes.val (width.val - bytes.val.length) mask.val
      (∀ n, r = .Ok n ↔ n = width ∧ bytes.val.length = width.val ∧ fits) ∧
      (r = .Err .Cut ↔ bytes.val.length < width.val ∧ fits) ∧
      (r = .Err .Foreign ↔ ¬ fits) := by
  have clipped := leading_same width bytes clip
  dsimp only
  rw [← visible]
  by_cases start : bytes.val.length = 0
  · have clear : Allowed 0 (mask.val >>> (if little then 0 else 8 * width.val)) := by
      simp [Allowed]
    simp [flags, clipped, Slice.length, List.eq_nil_of_length_eq_zero start, digits, value, pos, pos.ne,
      clear]
  have nonempty : core.slice.Slice.is_empty bytes = ok false := by simp [Slice.length, start]
  obtain ⟨s, hs, sv, room⟩ := shift little width bytes.len clip (by simp; omega) small
  obtain ⟨v, hv, vv⟩ := decode_exact little bytes (by omega)
  obtain ⟨m, hm, mv, _⟩ := spec_imp_exists (U64.ShiftRight_spec mask s room)
  have seen : v &&& m = v ↔ Allowed (value (digits little bytes.val))
      (mask.val >>> (if little then 0 else 8 * (width.val - bytes.val.length))) := by
    rw [UScalar.eq_equiv, UScalar.val_and, vv, mv, sv, mask_eq]
    rfl
  simp only [flags, clipped, nonempty, bind_tc_ok, Bool.false_eq_true, ite_false, hs, hv, hm, lift,
    ← seen]
  by_cases accept : v &&& m = v
  · simp only [accept, bne_self_eq_false, Bool.false_eq_true, ite_false, take]
    by_cases cut : bytes.val.length < width.val
    · simp [UScalar.lt_equiv, cut, cut.ne]
    · have full : bytes.val.length = width.val := by omega
      simp [UScalar.lt_equiv, full, eq_comm]
  · have foreign : (v &&& m != v) = true := by simpa using accept
    simp [foreign, accept]

/-- No clipping precondition, including a full-width mask followed by another field. -/
theorem flags_exact (little : Bool) (width : Std.Usize) (bytes : Slice Std.U8) (mask : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) :
    ∃ r, flags little width bytes mask = ok r ∧
      let front := bytes.val.take width.val
      let fits := Completes little front (width.val - front.length) mask.val
      (∀ n, r = .Ok n ↔ n = width ∧ width.val ≤ bytes.val.length ∧ fits) ∧
      (r = .Err .Cut ↔ bytes.val.length < width.val ∧ fits) ∧
      (r = .Err .Foreign ↔ ¬ fits) := by
  obtain ⟨s, run, val⟩ := leading_exact width bytes
  have le : s.val.length ≤ width.val := by rw [val, List.length_take]; exact min_le_left _ _
  have same : flags little width bytes mask = flags little width s mask := by
    simp only [flags, run, leading_same width s le]
  rw [same]
  have full : s.val.length = width.val ↔ width.val ≤ bytes.val.length := by
    rw [val, List.length_take]; omega
  have cut : s.val.length < width.val ↔ bytes.val.length < width.val := by
    rw [val, List.length_take]; omega
  have check := flags_clipped little width s mask pos small le
  simp only [full, cut] at check
  simpa only [val] using check

/-- info: 'Anna.Flags.flags_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flags_exact

/-- info: 'Anna.Flags.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shift

/-- info: 'Anna.Flags.mask_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mask_eq

end Anna.Flags
