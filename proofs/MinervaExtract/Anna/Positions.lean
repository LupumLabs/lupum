import Anna.Geometry

/-! Count only committed records. Log positions agree with natural counts
    up to u64::MAX, then stay at the limit, including on 32-bit targets. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.position Anna.Geometry Anna.Routes

namespace Anna.Positions

def cap : Nat := 2 ^ 64 - 1

def Tracks (p : Position) (records bytes : Nat) : Prop :=
  p.ended.val = min cap records ∧ p.start.val = min cap bytes

private theorem sat (x y : Std.U64) :
    (core.num.U64.saturating_add x y).val = min cap (x.val + y.val) := by
  change (BitVec.ofNat UScalarTy.U64.numBits
    (min (UScalar.max .U64) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt, UScalar.max]
  · rfl
  · rw [UScalar.max]
    have : 0 < 2 ^ UScalarTy.U64.numBits := by positivity
    omega

theorem first_exact : ∃ p, Position.first = ok p ∧ Tracks p 0 0 :=
  ⟨⟨0#u64, 0#u64⟩, rfl, rfl, rfl⟩

/-- info: 'Anna.Positions.first_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_exact

theorem number_exact {p : Position} {records bytes : Nat} (h : Tracks p records bytes) :
    ∃ n, p.number = ok n ∧ n.val = min cap (records + 1) := by
  refine ⟨core.num.U64.saturating_add p.ended 1#u64, rfl, ?_⟩
  rw [sat, h.1, show (1#u64).val = 1 from rfl]
  omega

/-- info: 'Anna.Positions.number_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms number_exact

theorem after_exact {p : Position} {records bytes : Nat} (h : Tracks p records bytes)
    (n : Std.Usize) :
    ∃ q, p.after n = ok q ∧ Tracks q (records + 1) (bytes + n.val) := by
  obtain ⟨k, get, next⟩ := number_exact h
  refine ⟨⟨k, core.num.U64.saturating_add p.start (UScalar.cast .U64 n)⟩,
    by simp only [Position.after, get, lift, bind_tc_ok], next, ?_⟩
  dsimp only
  rw [sat, widen, h.2]
  omega

/-- info: 'Anna.Positions.after_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_exact

theorem line_exact {p : Position} {records bytes : Nat} (h : Tracks p records bytes)
    (n : Std.Usize) (fits : n.val ≤ sliceMax.val) :
    ∃ q, p.after_line n = ok q ∧ Tracks q (records + 1) (bytes + n.val + 1) := by
  have room : sliceMax.val + 1 ≤ UScalar.max .Usize := by
    rw [slice_max, UScalar.max, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp [*]
  obtain ⟨w, add, val⟩ := spec_imp_exists
    (UScalar.add_spec (x := n) (y := 1#usize) (by
      rw [show (1#usize).val = 1 from rfl]; omega))
  obtain ⟨q, run, tracked⟩ := after_exact h w
  exact ⟨q, by simp only [Position.after_line, add, bind_tc_ok, run],
    by simpa [val, Nat.add_assoc] using tracked⟩

/-- info: 'Anna.Positions.line_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms line_exact

end Anna.Positions
