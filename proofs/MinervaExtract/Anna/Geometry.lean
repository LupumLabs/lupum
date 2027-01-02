import Anna.Routes

/-! Wire lengths are checked as u64 before narrowing to a slice index. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.geometry Anna.Routes

namespace Anna.Geometry

def width : LengthWidth → Nat
  | .U32 => 4
  | .U64 => 8

def total (g : Layout) (n : Nat) : Nat := g.header_bytes.val + n + g.trailer_bytes.val

def Valid (g : Layout) : Prop :=
  g.length_offset.val + width g.length_width ≤ g.header_bytes.val ∧
  total g g.max_payload.val ≤ sliceMax.val

def Constructs (r : Result Layout) (g : Layout) : Prop :=
  (Valid g ∧ r = ok g) ∨ (¬Valid g ∧ ∃ e, r = fail e)

theorem width_exact (w : LengthWidth) :
    ∃ n, w.bytes = ok n ∧ n.val = width w ∧ 0 < n.val ∧ n.val ≤ 8 := by
  cases w <;> simp [LengthWidth.bytes, width]

/-- info: 'Anna.Geometry.width_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width_exact

theorem Valid.header_positive {g : Layout} (valid : Valid g) : 0 < g.header_bytes.val := by
  have pos : 0 < width g.length_width := by cases g.length_width <;> decide
  exact pos.trans_le ((Nat.le_add_left _ _).trans valid.1)

/-- info: 'Anna.Geometry.Valid.header_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Valid.header_positive

private theorem checked (x y : Std.Usize) :
    (∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val) ∨
      (Usize.checked_add x y = none ∧ ¬ x.val + y.val < 2 ^ UScalarTy.Usize.numBits) := by
  have h := UScalar.add_equiv x y
  unfold Usize.checked_add core.num.checked_add_UScalar
  cases eq : x + y with
  | ok z => rw [eq] at h; exact .inl ⟨z, rfl, h.2.1⟩
  | fail e => rw [eq] at h; exact .inr ⟨rfl, h⟩
  | div => rw [eq] at h; exact h.elim

/-- Construction fails exactly when the field or the largest frame does not fit. -/
theorem custom_exact (g : Layout) :
    Constructs (Layout.custom g.header_bytes g.length_offset g.length_width g.endian
      g.trailer_bytes g.max_payload) g := by
  have hs := sliceMax.hBounds
  have hh := g.header_bytes.hBounds
  obtain ⟨w, run, val, _, _⟩ := width_exact g.length_width
  simp only [Layout.custom, run, lift, bind_tc_ok]
  rcases checked g.length_offset w with ⟨last, field, endVal⟩ | ⟨bad, large⟩
  · simp only [field, massert, UScalar.le_equiv]
    by_cases contained : last.val ≤ g.header_bytes.val
    · simp only [contained, ite_true, bind_tc_ok]
      rcases checked g.header_bytes g.trailer_bytes with ⟨base, sum, minVal⟩ | ⟨bad, large⟩
      · simp only [sum]
        rcases checked base g.max_payload with ⟨bound, limit, maxVal⟩ | ⟨bad, large⟩
        · simp only [limit]
          rw [← show sliceMax = IScalar.hcast .Usize core.num.Isize.MAX from rfl]
          by_cases fits : bound.val ≤ sliceMax.val
          · exact .inl ⟨by unfold Valid total; omega, by rw [if_pos fits]; rfl⟩
          · exact .inr ⟨by unfold Valid total; omega, _, by rw [if_neg fits]; rfl⟩
        · rw [bad]
          exact .inr ⟨by unfold Valid total; omega, _, rfl⟩
      · rw [bad]
        exact .inr ⟨by unfold Valid total; omega, _, rfl⟩
    · rw [if_neg contained]
      exact .inr ⟨by unfold Valid; omega, _, rfl⟩
  · rw [bad]
    exact .inr ⟨by unfold Valid; omega, _, rfl⟩

/-- info: 'Anna.Geometry.custom_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms custom_exact

/-- The convenience constructors place their length at the front with no padding. -/
theorem little_endian (payload trailer : Std.Usize) :
    Constructs (Layout.u32_le payload trailer) ⟨4#usize, 0#usize, .U32, .Little, trailer, payload⟩ ∧
    Constructs (Layout.u64_le payload trailer) ⟨8#usize, 0#usize, .U64, .Little, trailer, payload⟩ :=
  ⟨custom_exact ⟨_, _, _, _, _, _⟩, custom_exact ⟨_, _, _, _, _, _⟩⟩

/-- info: 'Anna.Geometry.little_endian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms little_endian

theorem bounds (g : Layout) (valid : Valid g) :
    ∃ lo hi, g.min_frame_bytes = ok lo ∧ g.max_frame_bytes = ok hi ∧
      lo.val = total g 0 ∧ hi.val = total g g.max_payload.val ∧
      0 < lo.val ∧ lo.val ≤ hi.val ∧ hi.val ≤ sliceMax.val := by
  have cap : sliceMax.val ≤ UScalar.max .Usize := by scalar_tac
  obtain ⟨_, _, widthEq, positive, _⟩ := width_exact g.length_width
  unfold Valid total at valid
  obtain ⟨lo, low, lv⟩ := spec_imp_exists
    (UScalar.add_spec (x := g.header_bytes) (y := g.trailer_bytes) (by omega))
  obtain ⟨hi, high, hv⟩ := spec_imp_exists
    (UScalar.add_spec (x := lo) (y := g.max_payload) (by omega))
  refine ⟨lo, hi, low, by simp [Layout.max_frame_bytes, Layout.min_frame_bytes, low, high], ?_⟩
  unfold total
  omega

/-- info: 'Anna.Geometry.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounds

theorem widen (n : Std.Usize) : (UScalar.cast .U64 n).val = n.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 n
    (by cases System.Platform.numBits_eq <;> simp [*])

/-- info: 'Anna.Geometry.widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widen

/-- Every admitted length is representable including the trailer.
    A large declaration cannot wrap into a permitted one on wasm32. -/
theorem frame_len_exact (g : Layout) (valid : Valid g) (n : Std.U64) :
    ∃ r, g.frame_len n = ok r ∧
      (r = none ↔ g.max_payload.val < n.val) ∧
      (∀ size, r = some size ↔ n.val ≤ g.max_payload.val ∧ size.val = total g n.val) ∧
      (n.val ≤ g.max_payload.val →
        (UScalar.cast .Usize n).val = n.val ∧ total g n.val ≤ sliceMax.val) := by
  obtain ⟨lo, hi, low, _, lv, hv, _, _, limit⟩ := bounds g valid
  simp only [Layout.frame_len, lift, bind_tc_ok, gt_iff_lt, UScalar.lt_equiv, widen]
  by_cases large : g.max_payload.val < n.val
  · exact ⟨none, by simp [large], by simp [large], by simp [Nat.not_le.mpr large],
      fun h => (large.not_ge h).elim⟩
  have le := Nat.le_of_not_lt large
  have narrow := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize n
    (lt_of_le_of_lt le g.max_payload.hBounds)
  have cap : sliceMax.val ≤ UScalar.max .Usize := by scalar_tac
  unfold total at lv hv
  obtain ⟨size, sum, val⟩ := spec_imp_exists
    (UScalar.add_spec (x := lo) (y := UScalar.cast .Usize n) (by omega))
  refine ⟨some size, by simp [large, low, sum], by simp [large], ?_, fun _ => ⟨narrow, ?_⟩⟩
  · intro s
    simp only [Option.some.injEq, le, true_and, UScalar.eq_equiv, total]
    omega
  · unfold total
    omega

/-- info: 'Anna.Geometry.frame_len_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_len_exact

end Anna.Geometry
