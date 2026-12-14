import Minerva.Verification.Intuit.SymbolicForcing.Encoding

/-! Literal and boundary controls for the atom-only little-endian encoding.
These controls do not construct or assume an accepted symbolic artifact. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Examples

open Encoding

def five : Fin (2 ^ 3) := ⟨5, by decide⟩
def three : Fin (2 ^ 3) := ⟨3, by decide⟩

theorem empty_atoms_one_mask (index : Fin (2 ^ 0)) :
    index = 0 ∧ decodeMask index = ∅ := by
  exact ⟨Fin.eq_zero index, zero_width_decode index⟩

theorem empty_atoms_roundtrip :
    encodeMask (∅ : Finset (Fin 0)) = 0 ∧ decodeMask (0 : Fin (2 ^ 0)) = ∅ := by
  exact ⟨encode_empty, decode_zero⟩

theorem least_significant_atom :
    decodeMask (⟨1, by decide⟩ : Fin (2 ^ 3)) = {(0 : Fin 3)} := by decide

theorem highest_in_scope_atom :
    decodeMask (⟨4, by decide⟩ : Fin (2 ^ 3)) = {(2 : Fin 3)} := by decide

theorem separated_atoms : decodeMask five = {(0 : Fin 3), 2} := by decide

theorem separated_atoms_encode : encodeMask ({(0 : Fin 3), 2} : Finset (Fin 3)) = five := by
  decide

theorem bitand_intersection :
    (bitand five three).val = 1 ∧ decodeMask (bitand five three) = {(0 : Fin 3)} := by decide

theorem numerical_order_is_not_subset :
    (1 : Nat) < 2 ∧
      ¬decodeMask (⟨1, by decide⟩ : Fin (2 ^ 2)) ⊆
        decodeMask (⟨2, by decide⟩ : Fin (2 ^ 2)) := by decide

theorem missing_bit_exact_insert :
    (setBit five (1 : Fin 3)).val = 7 ∧
      decodeMask (setBit five (1 : Fin 3)) = insert (1 : Fin 3) (decodeMask five) ∧
      five.val < (setBit five (1 : Fin 3)).val := by
  exact ⟨by decide, decode_setBit five 1, setBit_strict five 1 (by decide)⟩

theorem present_bit_is_unchanged : setBit five (2 : Fin 3) = five := by
  exact setBit_eq_self five 2 (by decide)

theorem missing_loop_coordinates : Finset.univ \ decodeMask five = {(1 : Fin 3)} := by decide

theorem high_bit_alias_requires_bound :
    (∀ atom : Fin 3, (8 : Nat).testBit atom.val = (0 : Nat).testBit atom.val) ∧
      ¬(8 : Nat) < 2 ^ 3 := by decide

def costs : Minerva.Intuit.WeightedObserver.Cost (Fin 3) where
  weight := fun atom => if atom.val = 0 then 1 else if atom.val = 1 then 3 else 7
  positive := by
    intro atom
    split
    · decide
    · split <;> decide

theorem nonuniform_positional_sum :
    costs.sum (decodeMask five) = 8 ∧ costs.sum (decodeMask (setBit five (1 : Fin 3))) = 11 := by
  decide

theorem machine_little_endian_bit :
    intuit.dense.access.bit (5#usize) (0#usize) = Aeneas.Std.Result.ok true := by
  have selected : (5#usize).val.testBit (0#usize).val = true := by decide
  simpa only [decide_mem_decodeMask, selected] using
    machine_bit_decode (m := 3) (8#usize) (5#usize) (0#usize) rfl (by decide) (by decide)

theorem machine_clear_bit :
    intuit.dense.access.bit (5#usize) (1#usize) = Aeneas.Std.Result.ok false := by
  have selected : (5#usize).val.testBit (1#usize).val = false := by decide
  simpa only [decide_mem_decodeMask, selected] using
    machine_bit_decode (m := 3) (8#usize) (5#usize) (1#usize) rfl (by decide) (by decide)

end Minerva.Verification.Intuit.SymbolicForcing.Examples

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.empty_atoms_one_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.empty_atoms_one_mask

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.empty_atoms_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.empty_atoms_roundtrip

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.least_significant_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.least_significant_atom

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.highest_in_scope_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.highest_in_scope_atom

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.separated_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.separated_atoms

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.separated_atoms_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.separated_atoms_encode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.bitand_intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.bitand_intersection

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.numerical_order_is_not_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.numerical_order_is_not_subset

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.missing_bit_exact_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.missing_bit_exact_insert

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.present_bit_is_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.present_bit_is_unchanged

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.missing_loop_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.missing_loop_coordinates

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.high_bit_alias_requires_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.high_bit_alias_requires_bound

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.nonuniform_positional_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.nonuniform_positional_sum

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.machine_little_endian_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.machine_little_endian_bit

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.machine_clear_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.machine_clear_bit



/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.five' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.five

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.three' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.three

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Examples.costs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Examples.costs
