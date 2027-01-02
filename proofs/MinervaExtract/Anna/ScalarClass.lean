import Anna.Rows

/-! A scalar witnessed by a row can repeat its second byte in
    every continuation position. Conversely every multibyte scalar
    supplies an allowed lead and second byte for a row. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.classes Anna.Utf8

namespace Anna.Classes

def Multibyte (a : Class) (n : Nat) : Prop :=
  2 ≤ n ∧ ∃ xs, Scalars.Scalar xs ∧ xs.length = n ∧ ∀ b ∈ xs, Allows a b

theorem supported (a : Class) (w : Std.Usize) :
    Supported a w ↔ ∃ x y, Allows a x ∧ Allows a y ∧ Leading x y w.val := by
  constructor
  · rintro ⟨⟨lo, hi, c, d, n⟩, mem, eq, ⟨x, l, first⟩, ⟨y, r, second⟩⟩
    exact ⟨x, y, l, r, (rows _ _ _).mp
      ⟨(lo, hi, c, d, n), mem, (UScalar.eq_equiv _ _).mp eq, first, second⟩⟩
  · rintro ⟨x, y, l, r, h⟩
    obtain ⟨⟨lo, hi, c, d, n⟩, mem, eq, first, second⟩ := (rows _ _ _).mpr h
    exact ⟨(lo, hi, c, d, n), mem, (UScalar.eq_equiv _ _).mpr eq,
      ⟨x, l, first⟩, ⟨y, r, second⟩⟩

/-- info: 'Anna.Classes.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms supported

private theorem witness {a : Class} {x y : Std.U8} {n : Nat}
    (l : Allows a x) (r : Allows a y) (pair : Leading x y n) : Multibyte a n := by
  rcases pair with ⟨rfl, lead, t⟩ | ⟨rfl, lead⟩ | ⟨rfl, lead⟩
  · refine ⟨by decide, [x, y], ⟨.two lead t .empty, x, _, rfl, ?_⟩, rfl, by simp [l, r]⟩
    unfold Between at lead
    simp [width]; split_ifs <;> omega
  · have t : Trail y := by
      simp only [Three, Trail, Between] at *
      omega
    refine ⟨by decide, [x, y, y], ⟨.three lead t .empty, x, _, rfl, ?_⟩, rfl, by simp [l, r]⟩
    simp only [Three, Trail, Between] at lead
    simp [width]; split_ifs <;> omega
  · have t : Trail y := by
      simp only [Four, Trail, Between] at *
      omega
    refine ⟨by decide, [x, y, y, y], ⟨.four lead t t .empty, x, _, rfl, ?_⟩, rfl, by simp [l, r]⟩
    simp only [Four, Trail, Between] at lead
    simp [width]; split_ifs <;> omega

theorem multibyte_exact (a : Class) (w : Std.Usize) :
    Supported a w ↔ Multibyte a w.val := by
  rw [supported]
  constructor
  · rintro ⟨_, _, x, y, good⟩
    exact witness x y good
  · rintro ⟨many, _, ⟨text, x, xs, rfl, len⟩, size, all⟩
    have count : w.val = width x := size.symm.trans len
    cases text with
    | one lo _ =>
      simp [width, lo] at count
      omega
    | @two _ y _ lead t _ =>
      refine ⟨x, y, all _ (by simp), all _ (by simp), .inl ⟨?_, lead, t⟩⟩
      unfold Between at lead
      rw [count]
      unfold width; split_ifs <;> omega
    | @three _ y _ _ lead _ _ =>
      refine ⟨x, y, all _ (by simp), all _ (by simp), .inr (.inl ⟨?_, lead⟩)⟩
      simp only [Three, Trail, Between] at lead
      rw [count]
      unfold width; split_ifs <;> omega
    | @four _ y _ _ _ lead _ _ _ =>
      refine ⟨x, y, all _ (by simp), all _ (by simp), .inr (.inr ⟨?_, lead⟩)⟩
      simp only [Four, Trail, Between] at lead
      rw [count]
      unfold width; split_ifs <;> omega

/-- info: 'Anna.Classes.multibyte_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multibyte_exact

theorem scalar (a : Class) (w : Std.Usize) :
    ∃ yes, a.scalar w = ok yes ∧ (yes = true ↔ Multibyte a w.val) := by
  obtain ⟨yes, run, iff⟩ := table_scan a w
  exact ⟨yes, run, iff.trans (multibyte_exact a w)⟩

/-- info: 'Anna.Classes.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar

end Anna.Classes
