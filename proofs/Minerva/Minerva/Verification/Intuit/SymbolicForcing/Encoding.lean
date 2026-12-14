import MinervaOrder.IntuitionisticNumbering
import Intuit.Dense.Access
import Minerva.Intuit.WeightedObserver.Cost

/-! Atom masks use exactly the existing `Fin m` atoms and width-m DenseBits
enumeration. Machine statements require explicit admitted counts and indices;
they do not assert success or acceptance of the symbolic checker. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Encoding

open MinervaOrder.Intuitionistic.Finite

variable {m : Nat}

def decodeMask (index : Fin (2 ^ m)) : Finset (Fin m) :=
  Finset.univ.filter (fun atom => (DenseBits.equivalence m).symm index atom = true)

def encodeMask (atoms : Finset (Fin m)) : Fin (2 ^ m) :=
  DenseBits.equivalence m (fun atom => decide (atom ∈ atoms))

theorem mem_decodeMask (index : Fin (2 ^ m)) (atom : Fin m) :
    atom ∈ decodeMask index ↔ index.val.testBit atom.val = true := by
  simp only [decodeMask, Finset.mem_filter, Finset.mem_univ, true_and, DenseBits.coordinate]

theorem decide_mem_decodeMask (index : Fin (2 ^ m)) (atom : Fin m) :
    decide (atom ∈ decodeMask index) = index.val.testBit atom.val := by
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using mem_decodeMask index atom

theorem decode_encode (atoms : Finset (Fin m)) : decodeMask (encodeMask atoms) = atoms := by
  ext atom
  simp only [decodeMask, encodeMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply, decide_eq_true_eq]

theorem encode_decode (index : Fin (2 ^ m)) : encodeMask (decodeMask index) = index := by
  apply (DenseBits.equivalence m).symm.injective
  unfold encodeMask
  rw [Equiv.symm_apply_apply]
  funext atom
  simpa only [DenseBits.coordinate] using decide_mem_decodeMask index atom

def equivalence (m : Nat) : Fin (2 ^ m) ≃ Finset (Fin m) where
  toFun := decodeMask
  invFun := encodeMask
  left_inv := encode_decode
  right_inv := decode_encode

theorem decode_injective : Function.Injective (decodeMask (m := m)) :=
  (equivalence m).injective

theorem encode_injective : Function.Injective (encodeMask (m := m)) :=
  (equivalence m).symm.injective

theorem decode_surjective : Function.Surjective (decodeMask (m := m)) :=
  (equivalence m).surjective

theorem encode_surjective : Function.Surjective (encodeMask (m := m)) :=
  (equivalence m).symm.surjective

theorem high_bits_false (index : Fin (2 ^ m)) (position : Nat) (outside : m ≤ position) :
    index.val.testBit position = false := by
  exact Nat.testBit_lt_two_pow
    (lt_of_lt_of_le index.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) outside))

theorem decode_subset_iff_bitand (source target : Fin (2 ^ m)) :
    decodeMask source ⊆ decodeMask target ↔ source.val &&& target.val = source.val := by
  simpa only [Finset.subset_iff, decodeMask, Finset.mem_filter, Finset.mem_univ, true_and] using
    (DenseBits.bitand_iff source target).symm

def bitand (source target : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨source.val &&& target.val, lt_of_le_of_lt Nat.and_le_left source.isLt⟩

theorem decode_bitand (source target : Fin (2 ^ m)) :
    decodeMask (bitand source target) = decodeMask source ∩ decodeMask target := by
  ext atom
  simp only [mem_decodeMask, bitand, Nat.testBit_and, Bool.and_eq_true_iff,
    Finset.mem_inter]

theorem encode_inter_val (source target : Finset (Fin m)) :
    (encodeMask (source ∩ target)).val = (encodeMask source).val &&& (encodeMask target).val := by
  have same : encodeMask (source ∩ target) = bitand (encodeMask source) (encodeMask target) := by
    apply decode_injective
    rw [decode_encode, decode_bitand, decode_encode, decode_encode]
  exact congrArg Fin.val same

theorem setBit_bound (index : Fin (2 ^ m)) (atom : Fin m) :
    index.val ||| 2 ^ atom.val < 2 ^ m := by
  exact Nat.or_lt_two_pow index.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) atom.isLt)

def setBit (index : Fin (2 ^ m)) (atom : Fin m) : Fin (2 ^ m) :=
  ⟨index.val ||| 2 ^ atom.val, setBit_bound index atom⟩

theorem decode_setBit (index : Fin (2 ^ m)) (atom : Fin m) :
    decodeMask (setBit index atom) = insert atom (decodeMask index) := by
  ext other
  simp only [mem_decodeMask, setBit, Nat.testBit_or, Bool.or_eq_true_iff,
    Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_insert]
  rw [Fin.ext_iff]
  tauto

theorem encode_insert_val (atoms : Finset (Fin m)) (atom : Fin m) :
    (encodeMask (insert atom atoms)).val = (encodeMask atoms).val ||| 2 ^ atom.val := by
  have same : encodeMask (insert atom atoms) = setBit (encodeMask atoms) atom := by
    apply decode_injective
    rw [decode_encode, decode_setBit, decode_encode]
  exact congrArg Fin.val same

theorem setBit_eq_self (index : Fin (2 ^ m)) (atom : Fin m) (present : atom ∈ decodeMask index) :
    setBit index atom = index := by
  apply decode_injective
  rw [decode_setBit, Finset.insert_eq_of_mem present]

theorem setBit_strict (index : Fin (2 ^ m)) (atom : Fin m) (missing : atom ∉ decodeMask index) :
    index.val < (setBit index atom).val := by
  have grows : index.val ≤ (setBit index atom).val := Nat.left_le_or
  have distinct : index.val ≠ (setBit index atom).val := by
    intro same
    have sameIndex : index = setBit index atom := Fin.ext same
    have now : atom ∈ decodeMask (setBit index atom) := by
      rw [decode_setBit]
      exact Finset.mem_insert_self atom _
    exact missing (sameIndex ▸ now)
  omega

theorem missing_iff_univ_sdiff (index : Fin (2 ^ m)) (atom : Fin m) :
    atom ∉ decodeMask index ↔ atom ∈ Finset.univ \ decodeMask index := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem decode_zero : decodeMask (0 : Fin (2 ^ m)) = ∅ := by
  ext atom
  simp [mem_decodeMask]

theorem encode_empty : encodeMask (∅ : Finset (Fin m)) = 0 := by
  rw [← decode_zero, encode_decode]

theorem zero_width_decode (index : Fin (2 ^ 0)) : decodeMask index = ∅ := by
  ext atom
  exact Fin.elim0 atom

theorem cost_sum_decode (cost : Minerva.Intuit.WeightedObserver.Cost (Fin m))
    (index : Fin (2 ^ m)) :
    cost.sum (decodeMask index) =
      ∑ atom : Fin m, if index.val.testBit atom.val then cost.weight atom else 0 := by
  simp only [Minerva.Intuit.WeightedObserver.Cost.sum, decodeMask, Finset.sum_filter,
    DenseBits.coordinate]

theorem cost_sum_setBit (cost : Minerva.Intuit.WeightedObserver.Cost (Fin m))
    (index : Fin (2 ^ m)) (atom : Fin m) (missing : atom ∉ decodeMask index) :
    cost.sum (decodeMask (setBit index atom)) = cost.weight atom + cost.sum (decodeMask index) := by
  rw [decode_setBit]
  exact cost.sum_insert missing

theorem machine_bit_decode (count word coordinate : Aeneas.Std.Usize)
    (exactCount : count.val = 2 ^ m) (maskBound : word.val < count.val)
    (atomBound : coordinate.val < m) :
    intuit.dense.access.bit word coordinate = Aeneas.Std.Result.ok
      (decide ((⟨coordinate.val, atomBound⟩ : Fin m) ∈
        decodeMask ⟨word.val, lt_of_lt_of_eq maskBound exactCount⟩)) := by
  rw [decide_mem_decodeMask]
  exact Intuit.Dense.Access.bit word coordinate
    (lt_trans atomBound (Intuit.Dense.Access.power_width count exactCount))

theorem no_full_word_count (count : Aeneas.Std.Usize) :
    count.val ≠ 2 ^ Aeneas.Std.Usize.numBits := by
  intro exactCount
  exact (Nat.lt_irrefl _) (Intuit.Dense.Access.power_width count exactCount)

end Minerva.Verification.Intuit.SymbolicForcing.Encoding

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.mem_decodeMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.mem_decodeMask

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decide_mem_decodeMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decide_mem_decodeMask

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_encode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_injective

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_injective

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_surjective

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_surjective

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.high_bits_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.high_bits_false

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_subset_iff_bitand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_subset_iff_bitand

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_bitand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_bitand

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_inter_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_inter_val

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit_bound

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_setBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_setBit

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_insert_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_insert_val

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit_eq_self

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit_strict

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.missing_iff_univ_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.missing_iff_univ_sdiff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decode_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encode_empty

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.zero_width_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.zero_width_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.cost_sum_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.cost_sum_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.cost_sum_setBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.cost_sum_setBit

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.machine_bit_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.machine_bit_decode

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.no_full_word_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.no_full_word_count



/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.decodeMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.decodeMask

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.encodeMask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.encodeMask

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.equivalence

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.bitand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.bitand

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Encoding.setBit
