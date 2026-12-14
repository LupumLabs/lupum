import Intuit.Dense.Access

/-! Each new coordinate preserves earlier bits and extends the exact word bound. -/

namespace Intuit.Dense.Profile

open Aeneas Aeneas.Std Result WP intuit

def writeBit (word coordinate : ℕ) (value : Bool) : ℕ :=
  if value then word ||| 2 ^ coordinate else word

theorem writeBit_bound (word coordinate : ℕ) (value : Bool) (bounded : word < 2 ^ coordinate) :
    writeBit word coordinate value < 2 ^ (coordinate + 1) := by
  have room : 2 ^ coordinate < 2 ^ (coordinate + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  cases value
  · exact bounded.trans room
  · exact Nat.or_lt_two_pow (bounded.trans room) room

theorem writeBit_before (word coordinate queried : ℕ) (value : Bool) (earlier : queried < coordinate) :
    (writeBit word coordinate value).testBit queried = word.testBit queried := by
  cases value <;> simp [writeBit, Nat.testBit_two_pow_of_ne (by omega : coordinate ≠ queried)]

theorem writeBit_at (word coordinate : ℕ) (value : Bool) (bounded : word < 2 ^ coordinate) :
    (writeBit word coordinate value).testBit coordinate = value := by
  have absent := Nat.testBit_lt_two_pow bounded
  cases value <;> simp [writeBit, absent]

theorem set_bit (word coordinate : Std.Usize) (value : Bool)
    (inside : coordinate.val < Usize.numBits) :
    ∃ encoded, dense.profile.set_bit word coordinate value = ok encoded ∧
      encoded.val = writeBit word.val coordinate.val value := by
  cases value with
  | false => exact ⟨word, rfl, rfl⟩
  | true =>
    obtain ⟨shifted, run, exactShift⟩ := spec_imp_exists
      (Std.Usize.ShiftLeft_spec (1#usize) coordinate (by simpa [Usize.numBits] using inside))
    have room : 2 ^ coordinate.val < 2 ^ Usize.numBits :=
      Nat.pow_lt_pow_right (by decide) inside
    refine ⟨word ||| shifted, by simp [dense.profile.set_bit, run], ?_⟩
    simp [UScalar.val_or, exactShift.1, Nat.shiftLeft_eq,
      Usize.size, Nat.mod_eq_of_lt room, writeBit]

end Intuit.Dense.Profile

/-- info: 'Intuit.Dense.Profile.writeBit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.writeBit

/-- info: 'Intuit.Dense.Profile.writeBit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.writeBit_bound

/-- info: 'Intuit.Dense.Profile.writeBit_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.writeBit_before

/-- info: 'Intuit.Dense.Profile.writeBit_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.writeBit_at

/-- info: 'Intuit.Dense.Profile.set_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.set_bit
