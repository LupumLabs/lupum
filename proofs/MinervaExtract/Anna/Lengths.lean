import Anna.Words

/-! Bounded length headers and their optional ones' complement. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP
open anna.prefix Anna.Intervals Anna.Words

namespace Anna.Lengths

abbrev Bytes := List Std.U8

/-- Compare only the second word. The payload may already follow it. -/
def Inverts (xs : Bytes) (w : Nat) : Prop :=
  (xs.drop w).take w <+: (xs.take w).map (~~~ ·)

private def Seen (xs : Bytes) (w n : Nat) : Prop :=
  ∀ i < n, xs[w + i]? = xs[i]?.map (~~~ ·)

private theorem seen_iff (xs : Bytes) (w : Nat) :
    Seen xs w (min w (xs.length - w)) ↔ Inverts xs w := by
  rw [Inverts, List.prefix_iff_getElem?]
  constructor
  · intro seen i hi
    have h : i < min w (xs.length - w) := by simpa using hi
    rw [← List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_take,
      List.getElem?_take, if_pos (lt_min_iff.mp h).1, if_pos (lt_min_iff.mp h).1, List.getElem?_drop]
    exact (seen i h).symm
  · intro h i hi
    have lt : i < ((xs.drop w).take w).length := by simpa using hi
    have p := h i lt
    rw [← List.getElem?_eq_getElem lt, List.getElem?_map, List.getElem?_take,
      List.getElem?_take, if_pos (lt_min_iff.mp hi).1, if_pos (lt_min_iff.mp hi).1, List.getElem?_drop] at p
    exact p.symm

/-- The complement check terminates at the first mismatch or the end of either word. -/
theorem complement_exact (width : Std.Usize) (bytes : Slice Std.U8)
    (small : width.val ≤ 8) (full : width.val ≤ bytes.val.length) :
    ∃ r, check_complement width bytes = ok r ∧
      (r = .Ok () ↔ width.val * 2 ≤ bytes.val.length ∧ Inverts bytes.val width.val) ∧
      (r = .Err .Cut ↔ bytes.val.length < width.val * 2 ∧ Inverts bytes.val width.val) ∧
      (r = .Err .Foreign ↔ ¬ Inverts bytes.val width.val) := by
  let inv := fun i : Std.Usize =>
    i.val ≤ width.val ∧ width.val + i.val ≤ bytes.val.length ∧ Seen bytes.val width.val i.val
  let post := fun r : core.result.Result Unit Stop =>
    (r = .Ok () ↔ width.val * 2 ≤ bytes.val.length ∧ Inverts bytes.val width.val) ∧
    (r = .Err .Cut ↔ bytes.val.length < width.val * 2 ∧ Inverts bytes.val width.val) ∧
    (r = .Err .Foreign ↔ ¬ Inverts bytes.val width.val)
  suffices h : check_complement width bytes ⦃ post ⦄ from spec_imp_exists h
  unfold check_complement check_complement_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => width.val - i.val)
  · rintro i ⟨le, room, seen⟩
    rw [check_complement_loop.body]
    by_cases more : i < width
    · have lt := (UScalar.lt_equiv _ _).mp more
      obtain ⟨j, hj, jv⟩ := spec_imp_exists
        (UScalar.add_spec (x := width) (y := i)
          (le_trans (Nat.add_le_add small (le.trans small)) (by scalar_tac)))
      simp only [more, ite_true, hj, bind_tc_ok]
      by_cases eof : j = bytes.len
      · have endVal : j.val = bytes.val.length := by simp [eof]
        have good := (seen_iff bytes.val width.val).mp
          (by rw [show min width.val (bytes.val.length - width.val) = i.val by omega]; exact seen)
        have short : bytes.val.length < width.val * 2 := by omega
        simp [eof, spec_ok, post, good, short, Nat.not_le.mpr short]
      · have inBounds : j.val < bytes.val.length := by
          rw [UScalar.eq_equiv, Slice.len_val] at eof
          change j.val ≠ bytes.val.length at eof
          omega
        obtain ⟨a, ha, av⟩ := spec_imp_exists (Slice.index_usize_spec bytes i (lt_of_lt_of_le lt full))
        obtain ⟨b, hb, bv⟩ := spec_imp_exists (Slice.index_usize_spec bytes j inBounds)
        have index : bytes.val[width.val + i.val]? = bytes.val[i.val]?.map (~~~ ·) ↔ b = ~~~a := by
          rw [← jv, List.getElem?_eq_getElem inBounds, List.getElem?_eq_getElem (lt_of_lt_of_le lt full),
            ← av, ← bv]
          simp
        simp only [eof, ite_false, hb, ha, bind_tc_ok, lift]
        by_cases eq : b = ~~~a
        · obtain ⟨k, hk, kv⟩ := spec_imp_exists
            (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have succ : k.val = i.val + 1 := by simpa using kv
          simp only [eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hk, bind_tc_ok, spec_ok]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro t ht
          by_cases prev : t < i.val
          · exact seen t prev
          · rw [show t = i.val by omega]
            exact index.mpr eq
        · have bad : ¬ Inverts bytes.val width.val := fun p =>
            eq (index.mp ((seen_iff _ _).mpr p i.val (by omega)))
          have neq : (b != ~~~a) = true := by simpa using eq
          simp [neq, spec_ok, post, bad]
    · have endVal : i.val = width.val := by rw [UScalar.lt_equiv] at more; omega
      have good := (seen_iff bytes.val width.val).mp
        (by rw [show min width.val (bytes.val.length - width.val) = i.val by omega]; exact seen)
      have size : width.val * 2 ≤ bytes.val.length := by omega
      simp [more, spec_ok, post, good, size, Nat.not_lt.mpr size]
  · simp [inv, Seen, full]

/-- info: 'Anna.Lengths.complement_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complement_exact

/-- A concrete in-range spelling. Either word may be cut short.
    Bytes past the header belong to the payload. -/
def Fits (little : Bool) (w : Nat) (comp : Bool) (xs : Bytes) (size : Size) (n : Nat) : Prop :=
  ∃ field : Bytes, field.length = w ∧ xs.take w <+: field ∧
    (comp = true → (xs.drop w).take w <+: field.map (~~~ ·)) ∧
    value (digits little field) = n ∧ Budgets.Contains size n

def header (w : Nat) (comp : Bool) : Nat := if comp then w * 2 else w

private theorem echo_iff {xs field : Bytes} {w : Nat} (len : field.length = w)
    (pre : xs.take w <+: field) :
    (xs.drop w).take w <+: field.map (~~~ ·) ↔ Inverts xs w := by
  by_cases early : xs.length ≤ w
  · simp [Inverts, List.drop_eq_nil_of_le early]
  · rw [Inverts, pre.eq_of_length (by rw [List.length_take]; omega)]

private theorem possible_iff (little : Bool) (w : Nat) (comp : Bool) (xs : Bytes) (size : Size)
    (lo hi : Std.U64) (lower : lo.val = size.min.val) (upper : hi.val = size.max.val) :
    (∃ n, Fits little w comp xs size n) ↔
      Completes little (xs.take w) (w - (xs.take w).length) lo hi ∧
      (comp = true → Inverts xs w) := by
  constructor
  · rintro ⟨n, field, len, pre, tail, hv, low, high⟩
    have inv := fun hc => (echo_iff len pre).mp (tail hc)
    obtain ⟨ys, rfl⟩ := pre
    rw [List.length_append] at len
    exact ⟨⟨ys, by omega, by rw [lower, hv]; exact low, by rw [upper, hv]; exact high⟩, inv⟩
  · rintro ⟨⟨ys, len, low, high⟩, inv⟩
    let field := xs.take w ++ ys
    have sizeEq : field.length = w := by
      simp only [field, List.length_append, len, List.length_take]
      omega
    have pre : xs.take w <+: field := ⟨ys, rfl⟩
    rw [lower] at low
    rw [upper] at high
    exact ⟨_, field, sizeEq, pre, fun hc => (echo_iff sizeEq pre).mpr (inv hc), rfl, low, high⟩

private theorem known (little : Bool) (w : Nat) (comp : Bool) (xs : Bytes) (size : Size)
    (full : w ≤ xs.length) (n : Nat) (val : value (digits little (xs.take w)) = n)
    (valid : Budgets.Contains size n) (k : Nat) :
    Fits little w comp xs size k ↔ n = k ∧ (comp = true → Inverts xs w) := by
  have len : (xs.take w).length = w := by rw [List.length_take, min_eq_left full]
  constructor
  · rintro ⟨field, hf, pre, tail, hv, _⟩
    have eq := pre.eq_of_length (len.trans hf.symm)
    exact ⟨by rw [← val, eq, hv], fun hc => (echo_iff hf pre).mp (tail hc)⟩
  · rintro ⟨rfl, inv⟩
    exact ⟨_, len, List.prefix_refl _, inv, val, valid⟩

/-- The extracted reader returns the exact payload count, including on 32-bit
    targets. A cut has a concrete completion and a foreign header has none. -/
theorem length_exact (little : Bool) (width : Std.Usize) (comp : Bool)
    (bytes : Slice Std.U8) (size : Size) (pos : 0 < width.val) (small : width.val ≤ 8)
    (ord : size.min.val ≤ size.max.val) (fits : size.max.val < 256 ^ width.val) :
    ∃ r, anna.prefix.length little width comp bytes size = ok r ∧
      (∀ n, r = .Ok n ↔ header width.val comp ≤ bytes.val.length ∧
        Fits little width.val comp bytes.val size n.val) ∧
      (r = .Err .Cut ↔ bytes.val.length < header width.val comp ∧
        ∃ n, Fits little width.val comp bytes.val size n) ∧
      (r = .Err .Foreign ↔ ¬ ∃ n, Fits little width.val comp bytes.val size n) := by
  have limit : size.max.val < 2 ^ UScalarTy.U64.numBits :=
    lt_of_lt_of_le fits (show 256 ^ width.val ≤ 256 ^ 8 from
      Nat.pow_le_pow_right (by decide) small)
  have lower := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 size.min (lt_of_le_of_lt ord limit)
  have upper := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 size.max limit
  obtain ⟨field, run, whole, cut, reject⟩ := word_stream little width bytes
    (UScalar.cast .U64 size.min) (UScalar.cast .U64 size.max) pos small
    (by rw [lower, upper]; exact ord) (by rw [upper]; exact fits)
  have possible := possible_iff little width.val comp bytes.val size _ _ lower upper
  simp only [anna.prefix.length, lift, run, bind_tc_ok]
  cases field with
  | Err error =>
    cases error with
    | Foreign =>
      have impossible := mt (fun h => (possible.mp h).1) (reject.mp rfl)
      refine ⟨_, rfl, ?_, by simp [impossible], by simp [impossible]⟩
      intro n
      exact iff_of_false (by simp) (fun h => impossible ⟨n.val, h.2⟩)
    | Cut =>
      obtain ⟨short, witness⟩ := cut.mp rfl
      rw [List.length_take] at short
      have before : bytes.val.length < width.val := by omega
      have early : bytes.val.length < header width.val comp := by unfold header; split <;> omega
      have allowed := possible.mpr ⟨witness, by simp [Inverts, List.drop_eq_nil_of_le before.le]⟩
      refine ⟨_, rfl, ?_⟩
      simp [Nat.not_le.mpr early, early, allowed]
  | Ok n =>
    obtain ⟨full, val, low, high⟩ := (whole n).mp rfl
    rw [List.length_take] at full
    have all : width.val ≤ bytes.val.length := by omega
    rw [lower] at low
    rw [upper] at high
    have narrow := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize n
      (lt_of_le_of_lt high size.max.hBounds)
    have exactCount := known little width.val comp bytes.val size all n.val val.symm ⟨low, high⟩
    cases comp with
    | false =>
      refine ⟨_, rfl, ?_⟩
      simp [header, exactCount, all, Nat.not_lt.mpr all, UScalar.eq_equiv, narrow]
    | true =>
      obtain ⟨result, check, yes, more, bad⟩ := complement_exact width bytes small all
      simp only [ite_true, check, bind_tc_ok]
      cases result with
      | Ok u =>
        cases u
        obtain ⟨large, good⟩ := yes.mp rfl
        refine ⟨_, rfl, ?_⟩
        simp [header, exactCount, large, Nat.not_lt.mpr large, good, UScalar.eq_equiv, narrow]
      | Err stop =>
        cases stop with
        | Cut =>
          obtain ⟨short, good⟩ := more.mp rfl
          refine ⟨_, rfl, ?_⟩
          simp [header, exactCount, short, Nat.not_le.mpr short, good]
        | Foreign =>
          have wrong := bad.mp rfl
          refine ⟨_, rfl, ?_⟩
          simp [exactCount, wrong]

/-- info: 'Anna.Lengths.length_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms length_exact

end Anna.Lengths
