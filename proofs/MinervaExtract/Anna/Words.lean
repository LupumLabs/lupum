import Anna.Intervals
import Anna.Budgets

/-! The bounded wire reader, including byte order, decoding and shifts. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP
open anna.prefix Anna.Intervals

namespace Anna.Words

/-- List the digits in order of increasing significance. -/
def digits (little : Bool) (xs : List Std.U8) := if little then xs else xs.reverse

private theorem count (little : Bool) (xs : List Std.U8) :
    (digits little xs).length = xs.length := by
  cases little <;> simp [digits]

private theorem index (little : Bool) (bytes : Slice Std.U8) (i : Std.Usize)
    (lt : i.val < bytes.val.length) :
    ∃ j, (if little then ok i else do
        let last ← bytes.len - 1#usize
        last - i) = ok j ∧
      Slice.index_usize bytes j =
        ok ((digits little bytes.val)[i.val]'(by rwa [count])) := by
  cases little with
  | true =>
    obtain ⟨x, hx, xv⟩ := spec_imp_exists (Slice.index_usize_spec bytes i lt)
    refine ⟨i, rfl, ?_⟩
    simp only [hx, digits, ite_true, xv]
  | false =>
    obtain ⟨last, hl, lv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := bytes.len) (y := 1#usize) (by simp; omega))
    have endVal : last.val = bytes.val.length - 1 := by simpa using lv
    obtain ⟨j, hj, jv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := last) (y := i) (by omega))
    have room : j.val < bytes.val.length := by omega
    obtain ⟨x, hx, xv⟩ := spec_imp_exists (Slice.index_usize_spec bytes j room)
    refine ⟨j, by simp [hl, hj], ?_⟩
    simp [digits, List.getElem_reverse, hx, xv, jv, endVal]

/-- Decoding at most eight bytes terminates and never overflows. -/
theorem decode_exact (little : Bool) (bytes : Slice Std.U8) (fits : bytes.val.length ≤ 8) :
    ∃ p, decode little bytes = ok p ∧ p.val = value (digits little bytes.val) := by
  let xs := digits little bytes.val
  have len : xs.length = bytes.val.length := count little bytes.val
  let inv := fun state : Std.U64 × Std.Usize =>
    state.2.val ≤ xs.length ∧ state.1.val = value (xs.drop state.2.val)
  suffices h : decode little bytes ⦃ p => p.val = value xs ⦄ from spec_imp_exists h
  unfold decode decode_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => state.2.val)
  · rintro ⟨p, left⟩ ⟨hle, hv⟩
    change left.val ≤ xs.length at hle
    change p.val = value (xs.drop left.val) at hv
    simp only [decode_loop.body]
    by_cases pos : left > 0#usize
    · have pos' : 0 < left.val := by simpa [UScalar.lt_equiv] using pos
      obtain ⟨i, hi, iv, _⟩ := spec_imp_exists
        (UScalar.sub_spec (x := left) (y := 1#usize) (by simp; omega))
      have succ : i.val + 1 = left.val := by simp at iv; omega
      have lt : i.val < xs.length := by omega
      obtain ⟨j, hj, atByte⟩ := index little bytes i (by omega)
      let byte := xs[i.val]
      change Slice.index_usize bytes j = ok byte at atByte
      have step : value (xs.drop i.val) = byte.val + 256 * p.val := by
        rw [List.drop_eq_getElem_cons lt, value, succ, hv]
      have top : value (xs.drop i.val) < 256 ^ 8 :=
        lt_of_lt_of_le (bound _) (Nat.pow_le_pow_right (by decide)
          (by rw [List.length_drop]; omega))
      have safe : p.val * 256 + byte.val ≤ UScalar.max .U64 := by
        rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
        omega
      obtain ⟨mul, hm, mv⟩ := spec_imp_exists
        (UScalar.mul_spec (x := p) (y := 256#u64) (by
          simpa using le_trans (Nat.le_add_right _ _) safe))
      have product : mul.val = p.val * 256 := by simpa using mv
      obtain ⟨next, hn, nv⟩ := spec_imp_exists
        (UScalar.add_spec (x := mul) (y := core.convert.num.FromU64U8.from byte)
          (by rw [product, core.convert.num.FromU64U8.from_val_eq]; exact safe))
      simp only [pos, ite_true, hi, bind_tc_ok, hj, hm, atByte, lift, hn, spec_ok]
      have nextVal : next.val = mul.val + byte.val := by simpa using nv
      refine ⟨⟨lt.le, ?_⟩, by omega⟩
      change next.val = value (xs.drop i.val)
      omega
    · have stop : left.val = 0 := by simp [UScalar.lt_equiv] at pos; omega
      simp only [pos, ite_false, spec_ok]
      simpa [stop] using hv
  · simp [inv, ← len, value]

/-- info: 'Anna.Words.decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decode_exact

private theorem power (n : Std.Usize) (small : n.val < 8) :
    ∃ bits scale, 8#usize * n = ok bits ∧ 1#u64 <<< bits = ok scale ∧
      scale.val = 256 ^ n.val := by
  obtain ⟨bits, hm, hv⟩ := spec_imp_exists
    (UScalar.mul_spec (x := 8#usize) (y := n) (by scalar_tac))
  have size : bits.val = 8 * n.val := by simpa using hv
  have room : bits.val < 64 := by omega
  obtain ⟨scale, hs, sv, _⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 bits room)
  refine ⟨bits, scale, hm, hs, ?_⟩
  have fits : 2 ^ bits.val < 18446744073709551616 := Nat.pow_lt_pow_right (by decide) room
  rw [sv, Nat.shiftLeft_eq, U64.size_eq]
  rw [show (1#u64).val = 1 from rfl, one_mul, Nat.mod_eq_of_lt fits, size, pow_mul]
  rfl

/-- Appending exactly the missing bytes can put the number in range. -/
def Completes (little : Bool) (xs : List Std.U8) (missing : Nat) (lo hi : Std.U64) : Prop :=
  ∃ ys : List Std.U8, ys.length = missing ∧
    lo.val ≤ value (digits little (xs ++ ys)) ∧ value (digits little (xs ++ ys)) ≤ hi.val

private theorem empty (little : Bool) (n : Nat) (lo hi : Std.U64) (ord : lo.val ≤ hi.val)
    (fits : hi.val < 256 ^ n) : Completes little [] n lo hi := by
  obtain ⟨xs, hx, hv⟩ := encode n lo.val (lt_of_le_of_lt ord fits)
  cases little with
  | true => exact ⟨xs, hx, by simp [digits, hv, ord]⟩
  | false => exact ⟨xs.reverse, by simpa using hx, by simp [digits, hv, ord]⟩

/-- Clip once, before any digit, shift or mask operation. -/
theorem leading_exact (width : Std.Usize) (bytes : Slice Std.U8) :
    ∃ s, leading width bytes = ok s ∧ s.val = bytes.val.take width.val := by
  obtain ⟨n, hn, defn⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec width bytes.len)
  have nv : n.val = min width.val bytes.val.length := by simp [defn]
  have room : n.val ≤ bytes.length := by rw [nv]; exact min_le_right _ _
  obtain ⟨s, hs, sv⟩ : ∃ s, core.slice.index.SliceIndexRangeToUsizeSlice.index
      { «end» := n } bytes = ok s ∧ s.val = bytes.val.take width.val := by
    rw [core.slice.index.SliceIndexRangeToUsizeSlice.index, if_pos room]
    refine ⟨_, rfl, ?_⟩
    simp only [List.slice, Nat.sub_zero, List.drop_zero, nv]
    rw [← List.take_take, List.take_length]
  exact ⟨s, by simp only [leading, hn, bind_tc_ok]; exact hs, sv⟩

/-- info: 'Anna.Words.leading_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leading_exact

theorem leading_same (width : Std.Usize) (bytes : Slice Std.U8)
    (le : bytes.val.length ≤ width.val) : leading width bytes = ok bytes := by
  obtain ⟨s, run, val⟩ := leading_exact width bytes
  rw [List.take_of_length_le le] at val
  rw [run, Subtype.ext val]

/-- info: 'Anna.Words.leading_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leading_same

/-- The wire reader returns a value exactly on an admitted whole integer.
    A cut has a concrete completion. A foreign prefix has none. -/
theorem word_exact (little : Bool) (width : Std.Usize) (bytes : Slice Std.U8) (lo hi : Std.U64)
    (pos : 0 < width.val) (size : width.val ≤ 8) (clip : bytes.val.length ≤ width.val)
    (ord : lo.val ≤ hi.val) (fits : hi.val < 256 ^ width.val) :
    ∃ out, word little width bytes lo hi = ok out ∧
      (∀ v, out = .Ok v ↔ bytes.val.length = width.val ∧
        v.val = value (digits little bytes.val) ∧ lo.val ≤ v.val ∧ v.val ≤ hi.val) ∧
      (out = .Err .Cut ↔ bytes.val.length < width.val ∧
        Completes little bytes.val (width.val - bytes.val.length) lo hi) ∧
      (out = .Err .Foreign ↔ ¬ Completes little bytes.val (width.val - bytes.val.length) lo hi) := by
  have clipped := leading_same width bytes clip
  by_cases start : bytes.val.length = 0
  · have h := empty little width.val lo hi ord fits
    simp [word, clipped, Slice.length, List.eq_nil_of_length_eq_zero start, pos, pos.ne, h]
  obtain ⟨p, run, digitsVal⟩ := decode_exact little bytes (by omega)
  have nonempty : core.slice.Slice.is_empty bytes = ok false := by
    simp [Slice.length, start]
  simp only [word, clipped, nonempty, bind_tc_ok, Bool.false_eq_true, ite_false, run]
  by_cases full : bytes.len = width
  · have len : bytes.val.length = width.val := by simpa using congrArg UScalar.val full
    simp only [full, ite_true]
    split
    · split
      · simp_all [Completes, UScalar.eq_equiv, UScalar.le_equiv]
        intro v
        omega
      · simp_all [Completes, UScalar.eq_equiv, UScalar.le_equiv]
    · simp_all [Completes, UScalar.eq_equiv, UScalar.le_equiv]
  have short : bytes.val.length < width.val := by
    rw [UScalar.eq_equiv, Slice.len_val] at full
    change bytes.val.length ≠ width.val at full
    omega
  simp only [full, ite_false, short, short.ne, false_and, true_and]
  cases little with
  | true =>
    obtain ⟨bits, scale, hm, hs, sv⟩ := power bytes.len (by simpa using lt_of_lt_of_le short size)
    obtain ⟨b, hr, valid⟩ := little_bytes lo hi p scale bytes.val (width.val - bytes.val.length)
      ord digitsVal sv (by rwa [Nat.add_sub_of_le clip])
    simp only [ite_true, hm, hs, hr, bind_tc_ok]
    change (b = true ↔ Completes true bytes.val (width.val - bytes.val.length) lo hi) at valid
    rw [← valid]
    cases b <;> simp
  | false =>
    obtain ⟨remaining, hs, rv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := width) (y := bytes.len) clip)
    have missing : remaining.val = width.val - bytes.val.length := by simpa using rv
    obtain ⟨bits, scale, hm, hb, sv⟩ := power remaining (by omega)
    obtain ⟨b, hr, valid⟩ := big_bytes lo hi p scale bytes.val (width.val - bytes.val.length)
      ord digitsVal (by rwa [← missing])
    simp only [Bool.false_eq_true, ite_false, hs, hm, hb, hr, bind_tc_ok]
    change (b = true ↔ Completes false bytes.val (width.val - bytes.val.length) lo hi) at valid
    rw [← valid]
    cases b <;> simp

/-- info: 'Anna.Words.word_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_exact

/-- Trailing fields do not participate in the interval test. -/
theorem word_stream (little : Bool) (width : Std.Usize) (bytes : Slice Std.U8) (lo hi : Std.U64)
    (pos : 0 < width.val) (size : width.val ≤ 8)
    (ord : lo.val ≤ hi.val) (fits : hi.val < 256 ^ width.val) :
    ∃ out, word little width bytes lo hi = ok out ∧
      let front := bytes.val.take width.val
      (∀ v, out = .Ok v ↔ front.length = width.val ∧
        v.val = value (digits little front) ∧ lo.val ≤ v.val ∧ v.val ≤ hi.val) ∧
      (out = .Err .Cut ↔ front.length < width.val ∧
        Completes little front (width.val - front.length) lo hi) ∧
      (out = .Err .Foreign ↔ ¬ Completes little front (width.val - front.length) lo hi) := by
  obtain ⟨s, run, val⟩ := leading_exact width bytes
  have le : s.val.length ≤ width.val := by rw [val, List.length_take]; exact min_le_left _ _
  have same : word little width bytes lo hi = word little width s lo hi := by
    simp only [word, run, leading_same width s le]
  rw [same]
  simpa only [val] using word_exact little width s lo hi pos size le ord fits

/-- info: 'Anna.Words.word_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_stream

/-- A partial length must leave room for the payload and tail in the enclosing frame. -/
theorem length_cut (little : Bool) (width header : Std.Usize) (bytes : Slice Std.U8)
    (budget field tail : Size) (pos : 0 < width.val) (size : width.val ≤ 8)
    (short : bytes.val.length < width.val)
    (hf : field.min.val ≤ field.max.val) (ht : tail.min.val ≤ tail.max.val)
    (hb : budget.min.val ≤ budget.max.val) (hh : header.val ≤ field.min.val)
    (low : field.min.val + tail.min.val ≤ budget.max.val)
    (high : budget.min.val ≤ field.max.val + tail.max.val)
    (fits : field.max.val - header.val < 256 ^ width.val) :
    ∃ allowed payload lo hi out, budget.field field tail = ok allowed ∧
      allowed.after header = ok payload ∧
      (lo : Std.U64).val = payload.min.val ∧ (hi : Std.U64).val = payload.max.val ∧
      word little width bytes lo hi = ok out ∧
      (out = .Err .Cut ↔ ∃ ys : List Std.U8, bytes.val.length + ys.length = width.val ∧
        let n := header.val + value (digits little (bytes.val ++ ys))
        Budgets.Contains field n ∧ ∃ k : Nat, Budgets.Contains tail k ∧
          Budgets.Contains budget (n + k)) := by
  obtain ⟨allowed, payload, project, strip, order, sizes⟩ :=
    Budgets.payload_exact budget field tail header hf ht hb hh low high
  have upper := ((sizes payload.max.val).mp ⟨order, le_rfl⟩).1.2
  have limit : payload.max.val < 256 ^ width.val := by omega
  have bound64 : payload.max.val < 2 ^ UScalarTy.U64.numBits :=
    lt_of_lt_of_le limit (show 256 ^ width.val ≤ 256 ^ 8 from
      Nat.pow_le_pow_right (by decide) size)
  let lo := U64.ofNatCore payload.min.val (lt_of_le_of_lt order bound64)
  let hi := U64.ofNatCore payload.max.val bound64
  have lowerVal : lo.val = payload.min.val := U64.ofNatCore_val_eq _
  have upperVal : hi.val = payload.max.val := U64.ofNatCore_val_eq _
  obtain ⟨out, run, _, cut, _⟩ := word_exact little width bytes lo hi pos size short.le
    (by rwa [lowerVal, upperVal]) (by rwa [upperVal])
  refine ⟨allowed, payload, lo, hi, out, project, strip, lowerVal, upperVal, run, ?_⟩
  rw [cut, and_iff_right short, Completes]
  apply exists_congr
  intro ys
  rw [lowerVal, upperVal]
  exact and_congr (by omega) (sizes _)

/-- info: 'Anna.Words.length_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms length_cut

end Anna.Words
