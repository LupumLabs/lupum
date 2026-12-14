import Minerva.Verification.Potentia.Expansion

/-! Dependent evidence on the actual generated expansion return. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result potentia word_substitution
open MinervaExtract.ResultModel.Dependent

/-- Evidence about the actual returned buffer, indexed by its substitution and
input word. Padding carries no semantic obligation. -/
structure ExpansionWitness {A IMAGE OUTPUT : Std.Usize}
    (s : WordSubstitution A IMAGE) (input : Slice Std.Usize)
    (output : ExpandedWord OUTPUT) : Prop where
  valid : WordValid A input.val
  length : output.length.val = expandedLength s input.val
  bounded : output.length.val ≤ OUTPUT.val
  word : output.word.val.take output.length.val = expandedWord s input.val

/-- Refine every successful production return using admitted image bounds.
Input and output-capacity checks remain the generated computation's work. -/
def certifyExpansion {A IMAGE : Std.Usize} (OUTPUT : Std.Usize)
    (s : {raw : WordSubstitution A IMAGE // ImagesValid raw}) (input : Slice Std.Usize) :
    Computation {output : ExpandedWord OUTPUT // ExpansionWitness s.val input output} error.PotentiaPathError :=
  certify (ExpansionWitness s.val input) (WordSubstitution.expand OUTPUT s.val input)
    (fun output returned =>
      let evidence := expand_success s.val s.property input output returned
      ⟨evidence.1, evidence.2.1, evidence.2.2.1, evidence.2.2.2⟩)

/-- Erasing the refinement preserves the entire generated return: successful
buffer, precise refusal, outer failure, or divergence. -/
theorem certifyExpansion_erases {A IMAGE : Std.Usize} (OUTPUT : Std.Usize)
    (s : {raw : WordSubstitution A IMAGE // ImagesValid raw}) (input : Slice Std.Usize) :
    chain (certifyExpansion OUTPUT s input) (fun output => ok (.Ok output.val)) =
      WordSubstitution.expand OUTPUT s.val input := by
  exact certify_erases _ _ _

/-- A certified success contains exactly the actual generated output. -/
theorem certifyExpansion_success {A IMAGE OUTPUT : Std.Usize}
    (s : {raw : WordSubstitution A IMAGE // ImagesValid raw}) (input : Slice Std.Usize)
    (output : {raw : ExpandedWord OUTPUT // ExpansionWitness s.val input raw}) :
    certifyExpansion OUTPUT s input = ok (.Ok output) ↔
      WordSubstitution.expand OUTPUT s.val input = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

/-- A dependent consumer can read an occurrence in the full mathematical
expansion directly from the actual buffer, with no repeated runtime check. -/
def expansionEntry {A IMAGE OUTPUT : Std.Usize} {s : WordSubstitution A IMAGE}
    {input : Slice Std.Usize}
    (output : {raw : ExpandedWord OUTPUT // ExpansionWitness s input raw})
    (occurrence : Fin (expandedLength s input.val)) : Std.Usize :=
  output.val.word.val[occurrence.val]'(by
    have := occurrence.isLt
    have := output.property.length
    have := output.property.bounded
    simp only [Array.length_eq]
    omega)

/-- The dependent buffer read equals the corresponding concatenated image
occurrence, not merely another entry with the same bound. -/
theorem expansionEntry_eq {A IMAGE OUTPUT : Std.Usize}
    {s : WordSubstitution A IMAGE} {input : Slice Std.Usize}
    (output : {raw : ExpandedWord OUTPUT // ExpansionWitness s input raw})
    (occurrence : Fin (expandedLength s input.val)) :
    expansionEntry output occurrence = (expandedWord s input.val)[occurrence.val]'(by
      rw [← output.property.word, List.length_take, Array.length_eq,
        Nat.min_eq_left output.property.bounded, output.property.length]
      exact occurrence.isLt) := by
  simp [expansionEntry, ← output.property.word]

/-- The existing Rust accessor is a legal continuation of the certified
return and exposes precisely the concatenated word. -/
theorem certified_arrow_indices {A IMAGE OUTPUT : Std.Usize}
    {s : WordSubstitution A IMAGE} {input : Slice Std.Usize}
    (output : {raw : ExpandedWord OUTPUT // ExpansionWitness s input raw}) :
    ∃ indices, ExpandedWord.arrow_indices output.val = ok indices ∧
      indices.val = expandedWord s input.val := by
  obtain ⟨indices, returned, value⟩ := arrow_indices_complete output.val output.property.bounded
  exact ⟨indices, returned, value.trans output.property.word⟩

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.ExpansionWitness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.ExpansionWitness
/-- info: 'Minerva.Verification.Potentia.certifyExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyExpansion
/-- info: 'Minerva.Verification.Potentia.certifyExpansion_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyExpansion_erases
/-- info: 'Minerva.Verification.Potentia.certifyExpansion_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyExpansion_success
/-- info: 'Minerva.Verification.Potentia.expansionEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expansionEntry
/-- info: 'Minerva.Verification.Potentia.expansionEntry_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expansionEntry_eq
/-- info: 'Minerva.Verification.Potentia.certified_arrow_indices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certified_arrow_indices
