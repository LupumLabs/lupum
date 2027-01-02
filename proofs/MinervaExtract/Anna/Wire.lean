import Anna.Geometry
import Anna.Words
import Anna.Search

/-! The length field has the same meaning in a complete header and a torn tail. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.geometry Anna.Geometry Anna.Words Anna.Intervals

namespace Anna.Wire

abbrev Bytes := List Std.U8

def little : Endian → Bool
  | .Little => true
  | .Big => false

private theorem order (e : Endian) : e.little = ok (little e) := by cases e <;> rfl

def field (g : Layout) (xs : Bytes) : Bytes :=
  (xs.drop g.length_offset.val).take (width g.length_width)

def declared (g : Layout) (xs : Bytes) := value (digits (little g.endian) (field g xs))

/-- Bytes before or after the field play no part in the declared size. -/
theorem read_exact (g : Layout) (valid : Valid g) (input : Slice Std.U8)
    (full : g.header_bytes.val ≤ input.val.length) :
    ∃ n, g.read_length input = ok n ∧ n.val = declared g input.val := by
  obtain ⟨w, run, val, _, small⟩ := width_exact g.length_width
  have room := valid.1
  have cap : g.header_bytes.val ≤ UScalar.max .Usize := by scalar_tac
  obtain ⟨last, step, lastVal⟩ := spec_imp_exists
    (UScalar.add_spec (x := g.length_offset) (y := w) (by omega))
  have le : g.length_offset ≤ last := by rw [UScalar.le_equiv]; omega
  have safe : last.val ≤ input.length := by change last.val ≤ input.val.length; omega
  obtain ⟨s, slice, data, len⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ⟨g.length_offset, last⟩ input le safe)
  have bytes : s.val = field g input.val := by
    rw [data]
    simp only [field, List.slice, lastVal, Nat.add_sub_cancel_left, val]
  have nBytes : s.val.length ≤ 8 := by
    rw [bytes, field, List.length_take]; omega
  obtain ⟨n, dec, exact_⟩ := decode_exact (little g.endian) s nBytes
  refine ⟨n, ?_, by simpa only [declared, bytes] using exact_⟩
  simp only [Layout.read_length, run, step, order, bind_tc_ok,
    Slice.index_SliceIndexRangeUsizeSliceInst, slice, dec]

/-- info: 'Anna.Wire.read_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_exact

/-- The public ceiling may be larger than the largest u32 payload. -/
theorem limit_exact (g : Layout) :
    ∃ hi, g.wire_limit = ok hi ∧
      hi.val = min g.max_payload.val (256 ^ width g.length_width - 1) := by
  simp only [Layout.wire_limit, lift, bind_tc_ok]
  cases g.length_width with
  | U32 =>
    obtain ⟨hi, run, val⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_U64.spec
      (UScalar.cast .U64 g.max_payload) (core.convert.num.FromU64U32.from core.num.U32.MAX))
    refine ⟨hi, run, ?_⟩
    have minVal : hi.val = min g.max_payload.val (core.num.U32.MAX.val) := by
      simp [val]
    exact minVal
  | U64 =>
    refine ⟨_, rfl, ?_⟩
    rw [widen, Nat.min_eq_left]
    have limit := (UScalar.cast .U64 g.max_payload).hBounds
    rw [widen] at limit
    change g.max_payload.val ≤ 2 ^ UScalarTy.U64.numBits - 1
    omega

/-- info: 'Anna.Wire.limit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limit_exact

def Fits (g : Layout) (xs : Bytes) : Prop :=
  ∃ ys : Bytes, ys.length = width g.length_width ∧ field g xs <+: ys ∧
    value (digits (little g.endian) ys) ≤ g.max_payload.val

private theorem fits_iff (g : Layout) (xs : Bytes) (hi : Std.U64)
    (limit : hi.val = min g.max_payload.val (256 ^ width g.length_width - 1)) :
    Fits g xs ↔ Completes (little g.endian) (field g xs)
      (width g.length_width - (field g xs).length) 0#u64 hi := by
  have small : (field g xs).length ≤ width g.length_width := by
    rw [field, List.length_take]
    exact min_le_left _ _
  constructor
  · rintro ⟨ys, len, pre, fits⟩
    have bound_ := bound (digits (little g.endian) ys)
    have count : (digits (little g.endian) ys).length = width g.length_width := by
      unfold digits; split <;> simp [len]
    rw [count] at bound_
    obtain ⟨suffix, rfl⟩ := pre
    rw [List.length_append] at len
    exact ⟨suffix, by omega, Nat.zero_le _, by omega⟩
  · rintro ⟨suffix, len, _, fits⟩
    exact ⟨field g xs ++ suffix, by rw [List.length_append]; omega, ⟨suffix, rfl⟩, by omega⟩

/-- This applies even if part of the header precedes the length or a
    payload or trailer is already visible. -/
theorem can_fit_exact (g : Layout) (input : Slice Std.U8) :
    ∃ b, g.length_prefix_can_fit input = ok b ∧ (b = true ↔ Fits g input.val) := by
  obtain ⟨off, start, offEq⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec g.length_offset input.len)
  have offVal : off.val = min g.length_offset.val input.val.length := by simp [offEq]
  obtain ⟨sub, slice, rest⟩ := Search.remaining input off (by omega)
  have subVal : sub.val = input.val.drop g.length_offset.val := by
    rw [rest, offVal]
    rcases le_total g.length_offset.val input.val.length with le | le
    · rw [min_eq_left le]
    · rw [min_eq_right le, List.drop_length, List.drop_eq_nil_of_le le]
  obtain ⟨w, run, val, pos, small⟩ := width_exact g.length_width
  obtain ⟨hi, load, limit⟩ := limit_exact g
  have fits : hi.val < 256 ^ w.val := by
    rw [val]
    have : 0 < 256 ^ width g.length_width := by positivity
    omega
  obtain ⟨r, read, _, _, bad⟩ := word_stream (little g.endian) w sub 0#u64 hi
    pos small (Nat.zero_le _) fits
  rw [fits_iff g input.val hi limit]
  simp only [val, subVal] at bad
  unfold field
  rw [← (not_congr bad).trans not_not]
  simp only [Layout.length_prefix_can_fit, start, bind_tc_ok, order, run, slice, load,
    anna.prefix.uint, read]
  cases r with
  | Ok => simp
  | Err e => cases e <;> simp

/-- info: 'Anna.Wire.can_fit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms can_fit_exact

private theorem extends_field (g : Layout) {xs ys : Bytes} (pre : xs <+: ys) :
    field g xs <+: field g ys := by
  rw [List.prefix_iff_getElem?] at pre ⊢
  intro i h
  have lt : i < min (width g.length_width) (xs.length - g.length_offset.val) := by
    simpa [field] using h
  have j : g.length_offset.val + i < xs.length := by omega
  rw [← List.getElem?_eq_getElem h]
  simp only [field, List.getElem?_take, if_pos (lt_min_iff.mp lt).1,
    List.getElem?_drop, pre _ j, List.getElem?_eq_getElem j]

private theorem pad (xs : Bytes) (n : Nat) (le : xs.length ≤ n) :
    ∃ ys, xs <+: ys ∧ ys.length = n :=
  ⟨xs ++ List.replicate (n - xs.length) 0#u8, List.prefix_append _ _,
    by simp only [List.length_append, List.length_replicate]; omega⟩

private theorem full_width {g : Layout} {xs : Bytes}
    (full : g.length_offset.val + width g.length_width ≤ xs.length) :
    (field g xs).length = width g.length_width := by
  rw [field, List.length_take, List.length_drop]
  omega

/-- Once a header has arrived the declaration cannot change. -/
theorem stable {g : Layout} (valid : Valid g) {xs ys : Bytes}
    (full : g.header_bytes.val ≤ xs.length) (pre : xs <+: ys) :
    declared g xs = declared g ys := by
  have enough := valid.1.trans full
  have same := (extends_field g pre).eq_of_length
    (by rw [full_width enough, full_width (enough.trans pre.length_le)])
  rw [declared, declared, same]

/-- info: 'Anna.Wire.stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stable

private theorem extend_header (g : Layout) (valid : Valid g) (xs : Bytes)
    (le : xs.length ≤ g.header_bytes.val) (ys : Bytes) (len : ys.length = width g.length_width)
    (pre : field g xs <+: ys) :
    ∃ h, xs <+: h ∧ h.length = g.header_bytes.val ∧ field g h = ys := by
  have room := valid.1
  suffices finish : ∃ mid, xs <+: mid ∧ mid.length ≤ g.header_bytes.val ∧ field g mid = ys by
    obtain ⟨mid, p, fits, eq⟩ := finish
    obtain ⟨h, q, size⟩ := pad mid _ fits
    refine ⟨h, p.trans q, size, ?_⟩
    have same := (extends_field g q).eq_of_length
      (by rw [eq, len, full_width (by omega)])
    exact same.symm.trans eq
  by_cases full : g.length_offset.val + width g.length_width ≤ xs.length
  · exact ⟨xs, List.prefix_refl _, le, pre.eq_of_length ((full_width full).trans len.symm)⟩
  have before : ∃ start : Bytes, start.length = g.length_offset.val ∧ xs <+: start ++ ys := by
    by_cases early : xs.length ≤ g.length_offset.val
    · obtain ⟨start, p, size⟩ := pad xs _ early
      exact ⟨start, size, List.prefix_append_of_prefix p⟩
    · refine ⟨xs.take g.length_offset.val, by rw [List.length_take]; omega, ?_⟩
      rw [field, List.take_of_length_le (by rw [List.length_drop]; omega)] at pre
      have h := (List.prefix_append_right_inj (xs.take g.length_offset.val)).mpr pre
      rwa [List.take_append_drop] at h
  obtain ⟨start, size, h⟩ := before
  refine ⟨start ++ ys, h, by rw [List.length_append]; omega, ?_⟩
  rw [field, ← size, List.drop_left, ← len, List.take_length]

/-- A plausible tail through the end of the header admits a full header,
    including any unseen bytes on either side of its length field. -/
theorem header_exact (g : Layout) (valid : Valid g) (input : Slice Std.U8)
    (le : input.val.length ≤ g.header_bytes.val) :
    ∃ b, g.length_prefix_can_fit input = ok b ∧
      (b = true ↔ ∃ h, input.val <+: h ∧ h.length = g.header_bytes.val ∧
        declared g h ≤ g.max_payload.val) := by
  obtain ⟨b, check, exact_⟩ := can_fit_exact g input
  refine ⟨b, check, exact_.trans ?_⟩
  constructor
  · rintro ⟨ys, len, pre, ok⟩
    obtain ⟨h, p, size, eq⟩ := extend_header g valid input.val le ys len pre
    exact ⟨h, p, size, by rwa [declared, eq]⟩
  · rintro ⟨h, p, size, ok⟩
    exact ⟨field g h, full_width (by rw [size]; exact valid.1), extends_field g p, ok⟩

/-- info: 'Anna.Wire.header_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header_exact

/-- Once the header is complete the streaming and EOF checks agree. -/
theorem agree (g : Layout) (valid : Valid g) (input : Slice Std.U8)
    (full : g.header_bytes.val ≤ input.val.length) :
    ∃ n b, g.read_length input = ok n ∧ g.length_prefix_can_fit input = ok b ∧
      (b = true ↔ n.val ≤ g.max_payload.val) ∧
      (b = false ↔ g.frame_len n = ok none) := by
  obtain ⟨n, read, defn⟩ := read_exact g valid input full
  obtain ⟨b, check, exact_⟩ := can_fit_exact g input
  have size := full_width (g := g) (xs := input.val) (valid.1.trans full)
  have test : b = true ↔ n.val ≤ g.max_payload.val := by
    rw [exact_, defn]
    constructor
    · rintro ⟨ys, len, pre, h⟩
      rwa [declared, pre.eq_of_length (size.trans len.symm)]
    · exact fun h => ⟨field g input.val, size, List.prefix_refl _, h⟩
  obtain ⟨r, run, reject, _⟩ := frame_len_exact g valid n
  refine ⟨n, b, read, check, test, ?_⟩
  rw [run, Result.ok.injEq, reject, ← not_le, ← test]
  simp

/-- info: 'Anna.Wire.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms agree

end Anna.Wire
