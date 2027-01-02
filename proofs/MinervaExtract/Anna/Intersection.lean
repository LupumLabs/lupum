import Anna.Classes

/-! The fast paths for byte sets and intervals decide exactly
    the same existential question as the full byte scan. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.classes

namespace Anna.Classes

private def Seen (a b : Class) (i : Std.U8) :=
  ∀ byte : Std.U8, byte.val < i.val → ¬ (Allows a byte ∧ Allows b byte)

private theorem through (a b : Class) (i : Std.U8) (seen : Seen a b i)
    (miss : ¬ (Allows a i ∧ Allows b i)) {d : Std.U8} (le : d.val ≤ i.val) :
    ¬ (Allows a d ∧ Allows b d) := by
  rcases le.eq_or_lt with eq | lower
  · rwa [(UScalar.eq_equiv _ _).mpr eq]
  · exact seen _ lower

private theorem skip (a b : Class) (i : Std.U8) (miss : ¬ (Allows a i ∧ Allows b i)) :
    Class.scan_loop.body a b i =
      (if i = core.num.U8.MAX then ok (done false)
       else do let n ← i + 1#u8; ok (cont n)) := by
  obtain ⟨l, left, check⟩ := allows a i
  obtain ⟨r, right, valid⟩ := allows b i
  rw [← check, ← valid] at miss
  simp only [Class.scan_loop.body, left, right, bind_tc_ok]
  cases l <;> cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  exact (miss ⟨rfl, rfl⟩).elim

theorem scan (a b : Class) : ∃ yes, a.scan b = ok yes ∧ (yes = true ↔ Share a b) := by
  suffices result : a.scan b ⦃ yes => yes = true ↔ Share a b ⦄ from spec_imp_exists result
  unfold Class.scan Class.scan_loop
  apply loop.spec_decr_nat (inv := Seen a b) (measure := fun i => 255 - i.val)
  · intro i seen
    by_cases hit : Allows a i ∧ Allows b i
    · obtain ⟨l, left, check⟩ := allows a i
      obtain ⟨r, right, valid⟩ := allows b i
      simp only [Class.scan_loop.body, left, right, bind_tc_ok, check.mpr hit.1,
        valid.mpr hit.2, ite_true, spec_ok, true_iff]
      exact ⟨i, hit⟩
    · rw [skip a b i hit]
      by_cases last : i = core.num.U8.MAX
      · simp only [last, ite_true, spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨d, both⟩
        apply through _ _ _ seen hit _ both
        rw [last]
        exact Nat.le_of_lt_succ d.hBounds
      · have lt : i.val < 255 := by
          have max : (core.num.U8.MAX).val = 255 := rfl
          rw [UScalar.eq_equiv, max] at last
          have small : i.val < 256 := i.hBounds
          omega
        obtain ⟨n, inc, size⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#u8) (by scalar_tac))
        have next : n.val = i.val + 1 := by simpa using size
        simp only [last, ite_false, inc, bind_tc_ok, spec_ok]
        exact ⟨fun _ h => through _ _ _ seen hit (by omega), by omega⟩
  · simp [Seen]

/-- info: 'Anna.Classes.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan

private theorem interval (a b c d : Std.U8) :
    Share (.Range a b) (.Range c d) ↔
      a.val ≤ b.val ∧ c.val ≤ d.val ∧ a.val ≤ d.val ∧ c.val ≤ b.val := by
  unfold Share
  simp only [Allows]
  constructor
  · rintro ⟨x, left, right⟩
    omega
  · intro h
    rcases le_total a.val c.val with first | first
    · exact ⟨c, by omega⟩
    · exact ⟨a, by omega⟩

private theorem set_right (a : Class) (xs : Slice Std.U8) :
    ∃ yes, a.accepts_any xs = ok yes ∧ (yes = true ↔ Share a (.Set xs)) := by
  obtain ⟨yes, run, eq⟩ := accepts_any a xs
  exact ⟨yes, run, by rw [eq]; simp only [Share, and_comm]⟩

theorem intersects (a b : Class) :
    ∃ yes, a.intersects b = ok yes ∧ (yes = true ↔ Share a b) := by
  cases a with
  | Set xs => exact accepts_any b xs
  | Range lo hi =>
    cases b with
    | Range c d =>
      simp only [Class.intersects, interval, UScalar.le_equiv]
      split_ifs <;> simp_all
    | Set xs => exact set_right _ xs
    | Mask _ | Plain => exact scan _ _
  | Mask _ | Plain =>
    cases b with
    | Set xs => exact set_right _ xs
    | Range _ _ | Mask _ | Plain => exact scan _ _

/-- info: 'Anna.Classes.intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intersects

end Anna.Classes
