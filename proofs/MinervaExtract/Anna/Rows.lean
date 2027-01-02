import Anna.Intersection
import Anna.Scalars

/-! The extracted table and the character recognizer use the same
    RFC 3629 ranges, including the four restricted second bytes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.classes

namespace Anna.Classes

abbrev Row := Std.U8 × Std.U8 × Std.U8 × Std.U8 × Std.Usize

def Match (a : Class) (w : Std.Usize) : Row → Prop
  | (lo, hi, c, d, n) => n = w ∧ Share a (.Range lo hi) ∧ Share a (.Range c d)

def Supported (a : Class) (w : Std.Usize) : Prop := ∃ row ∈ SCALARS.val, Match a w row

private theorem step (a : Class) (w i j : Std.Usize)
    (lt : i.val < SCALARS.val.length) (inc : i + 1#usize = ok j) :
    ∃ hit, Class.scalar_loop.body a w i = ok (if hit then done true else cont j) ∧
      (hit = true ↔ Match a w SCALARS.val[i.val]) := by
  have more : i < SCALARS.to_slice.len := by simpa [Aeneas.Std.Array.to_slice] using lt
  obtain ⟨⟨lo, hi, c, d, n⟩, read, val⟩ :=
    spec_imp_exists (Aeneas.Std.Array.index_usize_spec SCALARS i lt)
  obtain ⟨l, left, first⟩ := intersects a (.Range lo hi)
  obtain ⟨r, right, second⟩ := intersects a (.Range c d)
  refine ⟨decide (n = w) && l && r, ?_, ?_⟩
  · simp only [Class.scalar_loop.body, lift, bind_tc_ok, more, ite_true, read]
    change (if n = w then do
      let x ← a.intersects (.Range lo hi)
      if x then do
        let y ← a.intersects (.Range c d)
        if y then ok (done true) else do let k ← i + 1#usize; ok (cont k)
      else do let k ← i + 1#usize; ok (cont k)
      else do let k ← i + 1#usize; ok (cont k)) = _
    by_cases eq : n = w <;> cases l <;> cases r <;>
      simp only [eq, left, right, inc, bind_tc_ok, decide_true, decide_false,
        Bool.false_eq_true, Bool.false_and, Bool.true_and, ite_true, ite_false]
  · rw [← val]
    simp [Match, first, second, and_assoc]

theorem table_scan (a : Class) (w : Std.Usize) :
    ∃ yes, a.scalar w = ok yes ∧ (yes = true ↔ Supported a w) := by
  let inv := fun i : Std.Usize => i.val ≤ SCALARS.val.length ∧
    ∀ row ∈ SCALARS.val.take i.val, ¬ Match a w row
  suffices result : a.scalar w ⦃ yes => yes = true ↔ Supported a w ⦄ from spec_imp_exists result
  unfold Class.scalar Class.scalar_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => SCALARS.val.length - i.val)
  · rintro i ⟨le, seen⟩
    by_cases lt : i.val < SCALARS.val.length
    · obtain ⟨j, inc, size⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by simp at lt; scalar_tac))
      have next : j.val = i.val + 1 := by simpa using size
      obtain ⟨hit, go, test⟩ := step a w i j lt inc
      rw [go]
      by_cases yes : hit = true
      · simp only [yes, ite_true, spec_ok, true_iff]
        exact ⟨_, List.getElem_mem lt, test.mp yes⟩
      · rw [if_neg yes, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next, List.take_succ_eq_append_getElem lt]
        intro row h
        rcases List.mem_append.mp h with old | last
        · exact seen _ old
        · obtain rfl := List.mem_singleton.mp last
          exact mt test.mpr yes
    · have end_ : ¬ i < SCALARS.to_slice.len := by simpa [Aeneas.Std.Array.to_slice] using lt
      rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at seen
      simp only [Class.scalar_loop.body, lift, bind_tc_ok, end_, ite_false, spec_ok,
        Bool.false_eq_true, false_iff]
      exact fun ⟨row, mem, valid⟩ => seen row mem valid
  · simp [inv]

/-- info: 'Anna.Classes.table_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table_scan

def Entry (x y : Std.U8) (w : Nat) : Row → Prop
  | (lo, hi, c, d, n) => n.val = w ∧ Allows (.Range lo hi) x ∧ Allows (.Range c d) y

def Leading (x y : Std.U8) (w : Nat) : Prop :=
  (w = 2 ∧ Utf8.Between 194 223 x ∧ Utf8.Trail y) ∨
  (w = 3 ∧ Utf8.Three x y) ∨ (w = 4 ∧ Utf8.Four x y)

theorem rows (x y : Std.U8) (w : Nat) :
    (∃ row ∈ SCALARS.val, Entry x y w row) ↔ Leading x y w := by
  simp [SCALARS, Aeneas.Std.Array.make, Entry, Allows, Leading, Utf8.Three, Utf8.Four,
    Utf8.Trail, Utf8.Between]
  have point (n : Nat) (p : Prop) : (n ≤ x.val ∧ x.val ≤ n ∧ p) ↔ x.val = n ∧ p := by
    rw [← and_assoc, ← le_antisymm_iff, eq_comm]
  simp only [point, and_or_left, or_assoc]

/-- info: 'Anna.Classes.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rows

end Anna.Classes
