import Minerva.Verification.Potentia.Composition

namespace Minerva.Verification.Potentia.CompositionExamples
open Aeneas Aeneas.Std Result potentia word_substitution

private def double : WordSubstitution 1#usize 2#usize :=
  ⟨⟨[⟨[0#usize, 0#usize], by decide⟩], by decide⟩, ⟨[2#usize], by decide⟩⟩
private def erase : WordSubstitution 1#usize 0#usize :=
  ⟨⟨[⟨[], by decide⟩], by decide⟩, ⟨[0#usize], by decide⟩⟩
private def input : Slice Std.Usize := ⟨[0#usize, 0#usize], by simp; scalar_tac⟩

private theorem double_valid : ImagesValid double := by
  intro i bound
  have small : i < 1 := by simpa using bound
  have : i = 0 := by omega
  subst i
  simp [double]
private theorem erase_valid : ImagesValid erase := by
  intro i bound
  have small : i < 1 := by simpa using bound
  have : i = 0 := by omega
  subst i
  simp [erase]
private theorem input_valid : WordValid 1#usize input.val := by
  intro arrow member
  have : arrow = 0#usize := by simpa [input] using member
  subst arrow
  decide
private theorem composition_fits : CompositionFits 0#usize double erase := by
  intro arrow bound
  have small : arrow.val < 1 := by simpa using bound
  have : arrow = 0#usize := UScalar.eq_of_val_eq (by simp; omega)
  subst arrow
  constructor
  · intro a member
    have : a = 0#usize := by simpa [imageWord, double] using member
    subst a
    decide
  · simp [expandedLength, imageWord, weight, double, erase]

/-- A certified composition feeds the existing certified expansion consumer.
Two repeated doubled generators disappear without any positive output capacity. -/
theorem erasing_composition_feeds_expansion :
    ∃ (composed : {raw : WordSubstitution 1#usize 0#usize // CompositionWitness double erase raw})
      (output : {raw : ExpandedWord 0#usize // ExpansionWitness composed.val input raw}),
      certifyComposition 0#usize ⟨double, double_valid⟩ ⟨erase, erase_valid⟩ = ok (.Ok composed) ∧
      certifyExpansion 0#usize ⟨composed.val, composed.property.valid⟩ input = ok (.Ok output) ∧
      output.val.length.val = 0 ∧ output.val.word.val.take output.val.length.val = [] := by
  obtain ⟨raw, returned, witness⟩ := then_complete 0#usize double erase double_valid erase_valid composition_fits
  let composed : {raw : WordSubstitution 1#usize 0#usize // CompositionWitness double erase raw} := ⟨raw, witness⟩
  have word : expandedWord raw input.val = [] := by
    rw [composition_expandedWord double erase raw witness input.val input_valid]
    simp [expandedWord, imageWord, double, erase, input]
  have length : expandedLength raw input.val = 0 := by
    rw [← expandedWord_length raw witness.valid, word]
    rfl
  obtain ⟨expanded, run, exactLength, bounded, exactWord⟩ := expand_complete 0#usize raw witness.valid input
    input_valid (by rw [length]; simp)
  let output : {raw : ExpandedWord 0#usize // ExpansionWitness composed.val input raw} :=
    ⟨expanded, ⟨input_valid, exactLength, bounded, exactWord⟩⟩
  refine ⟨composed, output, ?_, ?_, exactLength.trans length, exactWord.trans word⟩
  · exact (certifyComposition_success ⟨double, double_valid⟩ ⟨erase, erase_valid⟩ composed).mpr returned
  · exact (certifyExpansion_success ⟨composed.val, composed.property.valid⟩ input output).mpr run

/-- The corresponding first expansion still needs four intermediate slots.
A fitting composed result does not make the two-call route fit zero capacity. -/
theorem intermediate_capacity_still_refuses :
    ∃ needed, needed.val = 4 ∧ WordSubstitution.expand 0#usize double input =
      ok (.Err (.Capacity needed 0#usize)) := by
  have length : expandedLength double input.val = 4 := by simp [expandedLength, weight, double, input]
  obtain ⟨needed, exactLength, returned⟩ := expand_capacity 0#usize double input input_valid
    (by rw [length]; scalar_tac) (by rw [length]; decide)
  exact ⟨needed, exactLength.trans length, returned⟩

/-- An invalid intermediate occurrence cannot be hidden by zero final capacity. -/
theorem invalid_intermediate_refused (output : WordSubstitution 1#usize 0#usize) :
    WordSubstitution.then 0#usize double (⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ : WordSubstitution 0#usize 0#usize) ≠
      ok (.Ok output) := by
  intro returned
  have nextValid : ImagesValid (⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ : WordSubstitution 0#usize 0#usize) := by
    intro i bound
    simp at bound
  have fits := (then_success double _ double_valid nextValid output returned).1
  have invalid := (fits 0#usize (by decide)).1 0#usize (by simp [imageWord, double])
  simp at invalid

end Minerva.Verification.Potentia.CompositionExamples

/-- info: 'Minerva.Verification.Potentia.CompositionExamples.erasing_composition_feeds_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.CompositionExamples.erasing_composition_feeds_expansion
/-- info: 'Minerva.Verification.Potentia.CompositionExamples.intermediate_capacity_still_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.CompositionExamples.intermediate_capacity_still_refuses
/-- info: 'Minerva.Verification.Potentia.CompositionExamples.invalid_intermediate_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.CompositionExamples.invalid_intermediate_refused
