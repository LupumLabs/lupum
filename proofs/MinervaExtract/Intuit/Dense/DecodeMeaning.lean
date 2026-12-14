import Intuit.Dense.AccessSemantics

/-! Arbitrary words reconstruct shared DAGs without a local-law premise. -/

namespace Intuit.Dense.Decode

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite

def programValues {a k : ℕ} (word : ℕ) (code : Program (Fin a) k) : Fin k → Bool :=
  code.decode (fun atom => word.testBit atom.val)
    (fun i => word.testBit (a + ((StorageNumbering.implicationOrder code).symm i).val))

theorem snoc {a k : ℕ} (word : ℕ) (prior : Program (Fin a) k) (node : Instruction (Fin a) k) :
    programValues word (.snoc prior node) = Fin.lastCases
      (node.localValue (fun atom => word.testBit atom.val) (programValues word prior)
        (fun _ => word.testBit (a + prior.impCount))) (programValues word prior) := by
  simp only [programValues, Program.decode, Ordinal.implication_prefix_inverse,
    Ordinal.implication_suffix_inverse, Fin.val_castAdd, Fin.val_natAdd,
    Ordinal.instruction_ordinal, Nat.add_zero]

theorem decode_prefix {atoms : ℕ} (word : ℕ) (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (k l : ℕ)
    (hk : k ≤ nodes.val.length) (hl : l ≤ nodes.val.length) (hkl : k ≤ l) (i : Fin k) :
    programValues word (Intuit.Formula.program nodes valid l hl) ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩ =
      programValues word (Intuit.Formula.program nodes valid k hk) i := by
  induction l generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact Fin.elim0 i
  | succ l ih =>
    by_cases same : k = l + 1
    · subst k; rfl
    · have earlier : k ≤ l := by omega
      let j : Fin l := ⟨i.val, lt_of_lt_of_le i.isLt earlier⟩
      change programValues word (Intuit.Formula.program nodes valid (l + 1) hl) j.castSucc = _
      simpa only [Intuit.Formula.program, snoc, Fin.lastCases_castSucc] using
        ih k hk (by omega) earlier i

def localValue (word coordinate : ℕ) (prior : ℕ → Bool) : formula.Node → Bool
  | .Atom atom => word.testBit atom.val
  | .Bottom => false
  | .Top => true
  | .And left right => prior left.val && prior right.val
  | .Or left right => prior left.val || prior right.val
  | .Imp _ _ => word.testBit coordinate

theorem instruction {atoms position : ℕ} (word coordinate : ℕ) (node : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position node) (prior : ℕ → Bool)
    (typed : Fin position → Bool) (same : ∀ i : Fin position, prior i.val = typed i) :
    localValue word coordinate prior node =
      (Intuit.Formula.instruction node valid).localValue (fun atom => word.testBit atom.val)
        typed (fun _ => word.testBit coordinate) := by
  cases node <;> simp only [localValue, Intuit.Formula.instruction, Instruction.localValue]
  · rw [same ⟨_, valid.1⟩, same ⟨_, valid.2⟩]
  · rw [same ⟨_, valid.1⟩, same ⟨_, valid.2⟩]

abbrev values {atoms : ℕ} (word : ℕ) (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) : Fin nodes.val.length → Bool :=
  programValues word (Intuit.Formula.program nodes valid nodes.val.length le_rfl)

theorem vocabulary {left right : ℕ} (same : left = right) (word : ℕ) (nodes : Slice formula.Node)
    (first : Intuit.Formula.Valid left nodes) (second : Intuit.Formula.Valid right nodes) :
    values word nodes first = values word nodes second := by
  subst right
  rfl

theorem node {atoms : ℕ} (word : ℕ) (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (i : Fin nodes.val.length) (prior : ℕ → Bool)
    (earlier : ∀ j : Fin i.val, prior j.val = values word nodes valid ⟨j.val, lt_trans j.isLt i.isLt⟩) :
    localValue word (atoms + (nodes.val.take i.val).countP isImplication) prior nodes.val[i.val] =
      values word nodes valid i := by
  have last := decode_prefix word nodes valid (i.val + 1) nodes.val.length
    (by omega) le_rfl (by omega) (Fin.last i.val)
  change values word nodes valid i = _ at last
  rw [last]
  simp only [Intuit.Formula.program, snoc, Fin.lastCases_last, program_count]
  apply instruction
  intro j
  exact (earlier j).trans (decode_prefix word nodes valid i.val nodes.val.length
    (by omega) le_rfl (by omega) j)

theorem numbering {a k : ℕ} (code : Program (Fin a) k) (index : Fin (2 ^ (a + code.impCount))) :
    Signature.values code ((StorageNumbering.signatureIndex code).symm index) =
      programValues index.val code := rfl

end Intuit.Dense.Decode

/-- info: 'Intuit.Dense.Decode.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.snoc

/-- info: 'Intuit.Dense.Decode.decode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.decode_prefix

/-- info: 'Intuit.Dense.Decode.instruction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.instruction

/-- info: 'Intuit.Dense.Decode.vocabulary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.vocabulary

/-- info: 'Intuit.Dense.Decode.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.node

/-- info: 'Intuit.Dense.Decode.numbering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Decode.numbering
