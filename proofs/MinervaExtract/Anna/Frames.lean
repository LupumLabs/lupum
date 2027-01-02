import Anna.Wire

/-! One frame stops at the end of its fixed trailer. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.geometry Anna.Geometry Anna.Wire

namespace Anna.Frames

def Permitted (g : Layout) (xs : Bytes) : Prop :=
  g.header_bytes.val ≤ xs.length ∧ declared g xs ≤ g.max_payload.val

def size (g : Layout) (xs : Bytes) : Nat := total g (declared g xs)

def Classifies (g : Layout) (xs : Bytes) : Boundary → Prop
  | .NeedHeader => xs.length < g.header_bytes.val
  | .TooLong n => g.header_bytes.val ≤ xs.length ∧ n.val = declared g xs ∧
      g.max_payload.val < n.val
  | .NeedBody n => Permitted g xs ∧ n.val = size g xs ∧ xs.length < n.val
  | .Complete n => Permitted g xs ∧ n.val = size g xs ∧ n.val ≤ xs.length

theorem boundary_exact (g : Layout) (valid : Valid g) (input : Slice Std.U8) :
    ∃ b, g.boundary input = ok b ∧ Classifies g input.val b := by
  simp only [Layout.boundary, UScalar.lt_equiv, Slice.len_val]
  by_cases short : input.val.length < g.header_bytes.val
  · exact ⟨.NeedHeader, by rw [if_pos short], short⟩
  have full := Nat.le_of_not_lt short
  obtain ⟨n, read, val⟩ := read_exact g valid input full
  obtain ⟨r, len, over, exact_, _⟩ := frame_len_exact g valid n
  simp only [if_neg short, read, bind_tc_ok, len]
  cases r with
  | none => exact ⟨.TooLong n, rfl, full, val, over.mp rfl⟩
  | some k =>
    obtain ⟨allowed, eq⟩ := (exact_ k).mp rfl
    rw [val] at allowed eq
    by_cases cut : input.val.length < k.val
    · exact ⟨.NeedBody k, by simp [Slice.length, cut], ⟨full, allowed⟩, eq, cut⟩
    · exact ⟨.Complete k, by simp [Slice.length, cut], ⟨full, allowed⟩, eq, Nat.le_of_not_lt cut⟩

/-- info: 'Anna.Frames.boundary_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_exact

theorem classifies_iff (g : Layout) (valid : Valid g) (input : Slice Std.U8) (b : Boundary) :
    g.boundary input = ok b ↔ Classifies g input.val b := by
  obtain ⟨a, step, good⟩ := boundary_exact g valid input
  rw [step, Result.ok.injEq]
  refine ⟨fun eq => eq ▸ good, ?_⟩
  intro also
  cases a <;> cases b <;> simp only [Classifies, Permitted, Boundary.TooLong.injEq,
    Boundary.NeedBody.injEq, Boundary.Complete.injEq, UScalar.eq_equiv] at * <;>
    first | rfl | omega

/-- info: 'Anna.Frames.classifies_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classifies_iff

/-- The split path copies exactly to the same boundary, even if the
    header alone completes a zero-payload, zero-trailer frame. -/
theorem transfer_exact (target held available : Std.Usize) (fits : held.val ≤ target.val) :
    ∃ n ready, transfer target held available = ok (n, ready) ∧
      n.val = min available.val (target.val - held.val) ∧
      held.val + n.val ≤ target.val ∧ n.val ≤ available.val ∧
      (ready = true ↔ held.val + n.val = target.val) ∧
      (ready = false ↔ held.val + available.val < target.val) := by
  obtain ⟨need, sub, val, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := target) (y := held) fits)
  simp only [transfer, sub, bind_tc_ok, UScalar.lt_equiv]
  split <;> simp <;> omega

/-- info: 'Anna.Frames.transfer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_exact

def Frame (g : Layout) (xs : Bytes) : Prop := Permitted g xs ∧ xs.length = size g xs

/-- A complete frame contains a header, precisely the declared number
    of payload bytes and the entire fixed trailer. -/
theorem parts (g : Layout) (valid : Valid g) (xs : Bytes) :
    Frame g xs ↔ ∃ h p t : Bytes, xs = h ++ p ++ t ∧ h.length = g.header_bytes.val ∧
      p.length = declared g h ∧ p.length ≤ g.max_payload.val ∧ t.length = g.trailer_bytes.val := by
  constructor
  · rintro ⟨⟨header, allowed⟩, len⟩
    let h := xs.take g.header_bytes.val
    let rest := xs.drop g.header_bytes.val
    let n := declared g xs
    have hv : h.length = g.header_bytes.val := by
      rw [show h = xs.take g.header_bytes.val from rfl, List.length_take, min_eq_left header]
    have eq : declared g h = n := stable valid hv.ge (List.take_prefix _ _)
    have remaining : rest.length = n + g.trailer_bytes.val := by
      unfold size total at len
      simp only [rest, n, List.length_drop]
      omega
    refine ⟨h, rest.take n, rest.drop n, ?_, hv, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop]
      exact (List.take_append_drop _ _).symm
    · rw [List.length_take, remaining, eq, Nat.min_eq_left (by omega)]
    · rw [List.length_take]
      exact (min_le_left _ _).trans allowed
    · rw [List.length_drop, remaining]
      omega
  · rintro ⟨h, p, t, rfl, len, count, allowed, end_⟩
    have pre : h <+: h ++ p ++ t := List.prefix_append_of_prefix (List.prefix_append _ _)
    have eq := stable valid len.ge pre
    simp only [Frame, Permitted, size, total, List.length_append]
    omega

/-- info: 'Anna.Frames.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parts

/-- Complete observations are exact, even when later frames follow. -/
theorem whole_exact (g : Layout) (valid : Valid g) (input : Slice Std.U8) (k : Std.Usize) :
    g.boundary input = ok (.Complete k) ↔
      ∃ frame, Frame g frame ∧ frame <+: input.val ∧ frame.length = k.val := by
  rw [classifies_iff g valid, Classifies]
  constructor
  · rintro ⟨⟨full, allowed⟩, len, le⟩
    have length : (input.val.take k.val).length = k.val := by
      rw [List.length_take, min_eq_left le]
    have header : g.header_bytes.val ≤ (input.val.take k.val).length := by
      unfold size total at len
      omega
    have eq := stable valid header (List.take_prefix _ input.val)
    refine ⟨input.val.take k.val, ⟨⟨header, by rwa [eq]⟩, ?_⟩, List.take_prefix _ _, length⟩
    rw [length, size, eq]
    exact len
  · rintro ⟨frame, ⟨⟨full, allowed⟩, len⟩, pre, count⟩
    have eq := stable valid full pre
    exact ⟨⟨full.trans pre.length_le, by rwa [← eq]⟩, by rw [← count, len, size, eq]; rfl,
      by rw [← count]; exact pre.length_le⟩

/-- info: 'Anna.Frames.whole_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms whole_exact

/-- A cut in any of the three parts cannot emit this or a shorter frame. -/
theorem torn_never_whole (g : Layout) (valid : Valid g) {frame : Bytes}
    (whole : Frame g frame) (input : Slice Std.U8) (pre : input.val <+: frame)
    (short : input.val.length < frame.length) (k : Std.Usize) :
    g.boundary input ≠ ok (.Complete k) := by
  intro emit
  obtain ⟨xs, ⟨⟨full, _⟩, len⟩, p, _⟩ := (whole_exact g valid input k).mp emit
  have eq := stable valid full (p.trans pre)
  have same : xs.length = frame.length := by
    rw [len, whole.2, size, size, eq]
  exact short.not_ge (same ▸ p.length_le)

/-- info: 'Anna.Frames.torn_never_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torn_never_whole

end Anna.Frames
