import Minerva.Verification.Potentia.Refinement

namespace Minerva.Verification.Potentia.Examples
open Aeneas Aeneas.Std Result potentia word_substitution

private def images : Array (Array Std.Usize 2#usize) 2#usize :=
  ⟨[⟨[0#usize, 1#usize], by decide⟩, ⟨[99#usize, 99#usize], by decide⟩], by decide⟩
private def lengths : Array Std.Usize 2#usize := ⟨[2#usize, 0#usize], by decide⟩
private def substitution : WordSubstitution 2#usize 2#usize := ⟨images, lengths⟩

/-- Erasing an image does not validate or use its storage padding. -/
theorem admission : WordSubstitution.new images lengths = ok (.Ok substitution) := by
  apply (new_success_iff images lengths substitution).mpr
  refine ⟨rfl, ?_⟩
  intro i bound
  have : i < 2 := by simpa using bound
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [substitution, lengths]

/-- A later overlong image cannot have a successful generated return. -/
theorem refused_image (output : WordSubstitution 2#usize 2#usize) :
    WordSubstitution.new images (⟨[0#usize, 3#usize], by decide⟩ : Array Std.Usize 2#usize) ≠
      ok (.Ok output) := by
  intro returned
  obtain ⟨rfl, valid⟩ := (new_success_iff _ _ output).mp returned
  have tooLong := valid 1 (by decide)
  have impossible : (3 : Nat) ≤ 2 := tooLong
  omega

/-- The full length counts both repeated composite occurrences despite erasure. -/
theorem capacity_refusal :
    ∃ needed, needed.val = 4 ∧
      WordSubstitution.expand 3#usize substitution
        (⟨[0#usize, 1#usize, 0#usize], by simp; scalar_tac⟩ : Slice Std.Usize) =
          ok (.Err (.Capacity needed 3#usize)) := by
  let input : Slice Std.Usize := ⟨[0#usize, 1#usize, 0#usize], by simp; scalar_tac⟩
  have valid : WordValid 2#usize input.val := by
    intro arrow member
    simp only [input, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  have total : expandedLength substitution input.val = 4 := by
    simp [input, expandedLength, weight, substitution, lengths]
  obtain ⟨needed, neededValue, returned⟩ := expand_capacity 3#usize substitution input valid
    (by rw [total]; scalar_tac) (by rw [total]; decide)
  exact ⟨needed, by simpa only [total] using neededValue, returned⟩

/-- The returned length inhabits the declared capacity fibre. -/
theorem selected_length :
    imageLength (⟨substitution, ((new_success_iff images lengths substitution).mp admission).2⟩)
      (⟨0, by decide⟩ : Fin 2) = (⟨2, by decide⟩ : Fin 3) := rfl

example (_raw : WordSubstitution 2#usize 2#usize) : True := by
  -- An unchecked extracted record does not supply the admission refinement.
  fail_if_success
    have wrong := imageLength _raw
  trivial

private def admitted : {raw : WordSubstitution 2#usize 2#usize // ImagesValid raw} :=
  ⟨substitution, ((new_success_iff images lengths substitution).mp admission).2⟩

private def repeated : Slice Std.Usize :=
  ⟨[0#usize, 1#usize, 0#usize], by simp; scalar_tac⟩

private theorem repeated_valid : WordValid 2#usize repeated.val := by
  intro arrow member
  simp only [repeated, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

private theorem repeated_length : expandedLength admitted.val repeated.val = 4 := by
  simp [admitted, repeated, expandedLength, weight, substitution, lengths]

/-- Constructor evidence feeds expansion evidence; a later repeated occurrence
can then be read through a dependent index into the actual generated buffer. -/
theorem repeated_erased_expansion :
    ∃ output : {raw : ExpandedWord 6#usize // ExpansionWitness admitted.val repeated raw},
      certifyExpansion 6#usize admitted repeated = ok (.Ok output) ∧
      output.val.word.val.take output.val.length.val = [0#usize, 1#usize, 0#usize, 1#usize] ∧
      expansionEntry output (⟨3, by rw [repeated_length]; decide⟩) = 1#usize := by
  obtain ⟨raw, returned, exactLength, bounds, exactWord⟩ := expand_complete 6#usize admitted.val
    admitted.property repeated repeated_valid (by rw [repeated_length]; decide)
  let output : {raw : ExpandedWord 6#usize // ExpansionWitness admitted.val repeated raw} :=
    ⟨raw, repeated_valid, exactLength, bounds, exactWord⟩
  refine ⟨output, (certifyExpansion_success admitted repeated output).mpr returned, ?_, ?_⟩
  · rw [output.property.word]
    simp [expandedWord, imageWord, repeated, admitted, substitution, images, lengths]
  · rw [expansionEntry_eq]
    simp [expandedWord, imageWord, repeated, admitted, substitution, images, lengths]

/-- A nonempty input made entirely of erased generators fits a zero-sized
buffer; its production accessor returns the empty word. -/
theorem erased_zero_capacity :
    ∃ output : ExpandedWord 0#usize,
      WordSubstitution.expand 0#usize admitted.val
        (⟨[1#usize, 1#usize], by simp; scalar_tac⟩ : Slice Std.Usize) = ok (.Ok output) ∧
      output.length.val = 0 ∧
      ExpandedWord.arrow_indices output = ok (⟨[], by simp⟩ : Slice Std.Usize) := by
  let input : Slice Std.Usize := ⟨[1#usize, 1#usize], by simp; scalar_tac⟩
  have valid : WordValid 2#usize input.val := by
    intro arrow member
    simp [input] at member
    subst arrow
    decide
  have total : expandedLength admitted.val input.val = 0 := by
    simp [input, admitted, substitution, lengths, expandedLength, weight]
  obtain ⟨output, returned, exactLength, bounds, exactWord⟩ := expand_complete 0#usize admitted.val
    admitted.property input valid (by rw [total]; decide)
  obtain ⟨indices, indexed, indicesValue⟩ := arrow_indices_complete output bounds
  have indicesEmpty : indices = (⟨[], by simp⟩ : Slice Std.Usize) := by
    apply Subtype.ext
    simp [indicesValue, exactLength, total]
  refine ⟨output, returned, exactLength.trans total, ?_⟩
  rw [indexed]
  congr 1

/-- Certifying a return preserves its full-size capacity refusal verbatim. -/
theorem certified_capacity_refusal :
    ∃ needed, needed.val = 4 ∧
      certifyExpansion 3#usize admitted repeated = ok (.Err (.Capacity needed 3#usize)) := by
  obtain ⟨needed, exactLength, returned⟩ := expand_capacity 3#usize admitted.val repeated repeated_valid
    (by rw [repeated_length]; scalar_tac) (by rw [repeated_length]; decide)
  refine ⟨needed, exactLength.trans repeated_length, ?_⟩
  have erased := certifyExpansion_erases 3#usize admitted repeated
  rw [returned] at erased
  cases certified : certifyExpansion 3#usize admitted repeated with
  | fail error => simp [certified, MinervaExtract.ResultModel.Dependent.chain] at erased
  | div => simp [certified, MinervaExtract.ResultModel.Dependent.chain] at erased
  | ok result => cases result with
    | Ok output => simp [certified, MinervaExtract.ResultModel.Dependent.chain] at erased
    | Err error =>
      simp only [certified, MinervaExtract.ResultModel.Dependent.chain,
        Result.ok.injEq, core.result.Result.Err.injEq] at erased
      rw [erased]

example (_raw : ExpandedWord 6#usize) : True := by
  -- A raw buffer cannot inhabit a fibre indexed by a proved expansion length.
  fail_if_success
    have wrong := expansionEntry _raw
  trivial

end Minerva.Verification.Potentia.Examples

/-- info: 'Minerva.Verification.Potentia.Examples.admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.admission
/-- info: 'Minerva.Verification.Potentia.Examples.refused_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.refused_image
/-- info: 'Minerva.Verification.Potentia.Examples.capacity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.capacity_refusal
/-- info: 'Minerva.Verification.Potentia.Examples.selected_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.selected_length

/-- info: 'Minerva.Verification.Potentia.Examples.repeated_erased_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.repeated_erased_expansion
/-- info: 'Minerva.Verification.Potentia.Examples.erased_zero_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.erased_zero_capacity
/-- info: 'Minerva.Verification.Potentia.Examples.certified_capacity_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.Examples.certified_capacity_refusal
