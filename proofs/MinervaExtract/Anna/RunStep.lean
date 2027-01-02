import Anna.Fringe

/-! All byte-class runs use the same UTF-8 step, including the
    ASCII fast path and runs that end during a scalar. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.classes Anna.Classes

namespace Anna.Bulk

def Progress (a : Class) (run room : Nat) : Advance → Prop
  | .Bytewise => min run room < 4 ∨ ∀ w, ¬ Multibyte a w
  | .Branch first => NonAscii a ∧ 4 ≤ min run room ∧ Multibyte a first.val ∧
      ∀ w, Multibyte a w → first.val ≤ w
  | .Bulk k => 0 < k.val ∧ k.val ≤ min run room ∧ ∀ x y n,
      Shared a run room x y n ↔ Shared a (run - k.val) (room - k.val) x y (n - k.val)

variable {a : Class} {run room : Std.Usize}

private theorem ascii_skip (low : Share a (.Range 0#u8 127#u8)) (k : Std.Usize)
    (fits : k.val ≤ min run.val room.val)
    (zero : k.val = 0 → min run.val room.val < 4)
    (edge : room.val ≤ run.val ∨ ¬ Share a (.Range 128#u8 255#u8) ∨ k.val ≤ run.val - 3) :
    ∃ z, (match k.val with
      | 0 => ok Advance.Bytewise
      | _ => ok (Advance.Bulk k)) = ok z ∧ Progress a run.val room.val z := by
  split
  next h => exact ⟨_, rfl, .inl (zero h)⟩
  next h => exact ⟨_, rfl, Nat.pos_of_ne_zero h, fits, fun _ _ _ => ascii_exact low fits edge⟩

theorem step (a : Class) (run room : Std.Usize) :
    ∃ z, a.step run room = ok z ∧ Progress a run.val room.val z := by
  obtain ⟨ascii, call, hit⟩ := intersects a (.Range 0#u8 127#u8)
  simp only [Class.step, Class.ascii, call, bind_tc_ok]
  cases ascii with
  | false =>
    have no : NonAscii a := fun h => Bool.false_ne_true (hit.mpr h)
    obtain ⟨s, valid⟩ := widths a
    obtain ⟨z, read, decision⟩ := advance valid run room
    refine ⟨z, read, ?_⟩
    cases z with
    | Bytewise =>
      rcases decision with small | empty
      · exact .inl small
      · exact .inr (fun w h => empty _ ((valid w).mpr h))
    | Branch first =>
      obtain ⟨bound, ⟨has, least⟩, _⟩ := decision
      exact ⟨no, bound, (valid _).mp has, fun w h => least w ((valid w).mpr h)⟩
    | Bulk k =>
      obtain ⟨pos, fits, _⟩ := concrete no read
      exact ⟨pos, by omega, fun _ _ _ => shared_exact no read _ _ _⟩
  | true =>
    have low := hit.mp rfl
    obtain ⟨k, cmp, size⟩ := spec_imp_exists
      (core.cmp.Ord.min.trait_default_Usize.spec run room)
    have len : k.val = min run.val room.val := by simp [size]
    simp only [ite_true, cmp]
    split
    next ge =>
      simp only [bind_tc_ok]
      exact ascii_skip low k len.le (by omega) (.inl ((UScalar.le_equiv _ _).mp ge))
    next shorter =>
      have lt : run.val < room.val := by simpa using shorter
      obtain ⟨high, test, yes⟩ := intersects a (.Range 128#u8 255#u8)
      cases high <;> simp only [test, bind_tc_ok, Bool.false_eq_true, ite_false, ite_true]
      · exact ascii_skip low k len.le (by omega) (.inr (.inl (fun h => Bool.false_ne_true (yes.mpr h))))
      · have val : (core.num.Usize.saturating_sub run 3#usize).val = run.val - 3 :=
          Budgets.saturated _ _
        exact ascii_skip low _ (by omega) (by omega) (.inr (.inr val.le))

/-- info: 'Anna.Bulk.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step

end Anna.Bulk
