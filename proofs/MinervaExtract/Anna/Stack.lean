import Anna.Funs

/-! The compact JSON stack represents a list, innermost container first. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.json

namespace Anna.Stack

def bits : List Bool → Nat
  | [] => 0
  | a :: xs => bits xs * 2 + a.toNat

def Tracks (s : Open) (xs : List Bool) : Prop :=
  xs.length ≤ 127 ∧ s.depth.val = xs.length ∧ s.arrays.val = bits xs

def closer (array : Bool) : Std.U8 := if array then 93#u8 else 125#u8

private theorem fits (xs : List Bool) : bits xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.length_cons, pow_succ, bits]
    cases a <;> simp <;> omega

theorem empty_exact : ∃ s, Open.empty = ok s ∧ Tracks s [] :=
  ⟨_, rfl, by decide, rfl, rfl⟩

/-- info: 'Anna.Stack.empty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_exact

/-- Overflow is rejected before the first write. -/
theorem push_full (s : Open) (array : Bool) (full : 127 ≤ s.depth.val) :
    s.push array = ok (false, s) := by
  have stop : MAX_DEPTH ≤ s.depth := by simpa [MAX_DEPTH] using full
  simp only [Open.push, ge_iff_le, stop, ite_true]

/-- info: 'Anna.Stack.push_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms push_full

theorem push_exact {s : Open} {xs : List Bool} (tracks : Tracks s xs)
    (array : Bool) (room : xs.length < 127) :
    ∃ out, s.push array = ok (true, out) ∧ Tracks out (array :: xs) := by
  obtain ⟨_, depth, arrays⟩ := tracks
  have go : ¬ MAX_DEPTH ≤ s.depth := by
    simp only [MAX_DEPTH, UScalar.le_equiv, depth]
    simpa using room
  obtain ⟨shift, sh, val, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec s.arrays 1#i32 (by decide) (by decide))
  have safe : bits xs <<< 1 < U128.size := by
    rw [show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
    have small := (fits xs).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) room.le)
    rw [Nat.shiftLeft_eq]
    omega
  change shift.val = (s.arrays.val <<< 1) % U128.size at val
  rw [arrays, Nat.mod_eq_of_lt safe] at val
  obtain ⟨d, hd, dv⟩ := spec_imp_exists
    (UScalar.add_spec (x := s.depth) (y := 1#u32) (by scalar_tac))
  have length : d.val = xs.length + 1 := by simpa [depth] using dv
  cases array <;>
    simp only [Open.push, ge_iff_le, go, ite_false, sh, hd, Bool.false_eq_true, ite_true,
      lift, bind_tc_ok] <;>
    refine ⟨_, rfl, by simpa, length, ?_⟩
  · simp [val, bits, Nat.shiftLeft_eq]
  · rw [UScalar.val_or, val, show (1#u128).val = 1 by rfl,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 1) (by decide : 1 < 2 ^ 1)]
    simp [bits, Nat.shiftLeft_eq]

/-- info: 'Anna.Stack.push_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms push_exact

theorem top_exact {s : Open} {a : Bool} {xs : List Bool} (tracks : Tracks s (a :: xs)) :
    s.in_array = ok a := by
  simp only [Open.in_array, lift, bind_tc_ok, UScalar.eq_equiv, UScalar.val_and,
    show (1#u128).val = 1 by rfl, Nat.and_one_is_mod, tracks.2.2, bits]
  cases a <;> simp

/-- info: 'Anna.Stack.top_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_exact

theorem pop_empty {s : Open} (tracks : Tracks s []) (b : Std.U8) :
    s.pop b = ok (false, s) := by
  have zero : s.depth = 0#u32 := (UScalar.eq_equiv _ _).mpr tracks.2.1
  simp [Open.pop, zero]

/-- info: 'Anna.Stack.pop_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pop_empty

theorem pop_exact {s : Open} {a : Bool} {xs : List Bool}
    (tracks : Tracks s (a :: xs)) (b : Std.U8) :
    if b = closer a then ∃ out, s.pop b = ok (true, out) ∧ Tracks out xs
    else s.pop b = ok (false, s) := by
  have len := tracks.2.1
  rw [List.length_cons] at len
  have nonzero : s.depth ≠ 0#u32 := by simp [len]
  have test : (if a = true then ok (93#u8) else ok (125#u8)) = ok (closer a) := by
    cases a <;> rfl
  simp only [Open.pop, nonzero, ite_false, top_exact tracks, test, bind_tc_ok]
  split
  · rename_i same
    obtain ⟨shift, sh, val, _⟩ := spec_imp_exists
      (U128.ShiftRight_IScalar_spec s.arrays 1#i32 (by decide) (by decide))
    obtain ⟨d, hd, dv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := s.depth) (y := 1#u32) (by simp [len]))
    simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false, sh, hd, bind_tc_ok]
    refine ⟨_, rfl, (Nat.le_succ _).trans tracks.1, by simpa [len] using dv, ?_⟩
    change shift.val = bits xs
    change shift.val = s.arrays.val >>> 1 at val
    rw [val, tracks.2.2, bits, Nat.shiftRight_eq_div_pow]
    cases a <;> simp
    all_goals omega
  · rename_i diff
    simp [diff]

/-- info: 'Anna.Stack.pop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pop_exact

end Anna.Stack
