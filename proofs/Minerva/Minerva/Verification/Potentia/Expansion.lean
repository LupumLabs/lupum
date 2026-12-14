import Minerva.Verification.Potentia.Length

/-! Exact words returned by the production copying loops. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia word_substitution

/-- The meaningful prefix of one generator image. Invalid indices have no image. -/
def imageWord {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (arrow : Std.Usize) : List Std.Usize :=
  if bound : arrow.val < A.val then
    (s.words.val[arrow.val]'(by simpa using bound)).val.take
      (s.lengths.val[arrow.val]'(by simpa using bound)).val
  else []

/-- Concatenation of all complete image prefixes in occurrence order. -/
def expandedWord {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (input : List Std.Usize) : List Std.Usize := input.flatMap (imageWord s)

/-- Word substitution preserves concatenation, with no faithfulness claim. -/
theorem expandedWord_append {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (left right : List Std.Usize) :
    expandedWord s (left ++ right) = expandedWord s left ++ expandedWord s right := by
  simp [expandedWord]

/-- Admitted image lengths are the lengths of their meaningful prefixes. -/
theorem imageWord_length {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (valid : ImagesValid s) (arrow : Std.Usize) :
    (imageWord s arrow).length = weight s arrow := by
  unfold imageWord weight
  split
  · rename_i bound
    simp only [List.length_take, Array.length_eq]
    exact Nat.min_eq_left (valid arrow.val bound)
  · rfl

/-- The preflight sum counts exactly the concatenated image word. -/
theorem expandedWord_length {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (valid : ImagesValid s) (input : List Std.Usize) :
    (expandedWord s input).length = expandedLength s input := by
  induction input with
  | nil => rfl
  | cons arrow tail ih =>
      simp only [expandedWord, List.flatMap_cons, List.length_append,
        imageWord_length s valid, expandedLength, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- The generated inner loop appends the requested complete image prefix.
Only the stored prefixes are specified; padding is not semantic data. -/
theorem append_complete {CAP IMAGE : Std.Usize} (initial : ExpandedWord CAP)
    (image : Array Std.Usize IMAGE) (length : Std.Usize)
    (imageBound : length.val ≤ IMAGE.val)
    (fits : initial.length.val + length.val ≤ CAP.val) :
    ∃ output, ExpandedWord.append initial image length = ok output ∧
      output.length.val = initial.length.val + length.val ∧
      output.word.val.take output.length.val =
        initial.word.val.take initial.length.val ++ image.val.take length.val := by
  let initialPrefix := initial.word.val.take initial.length.val
  let inv := fun state : ExpandedWord CAP × Std.Usize =>
    state.2.val ≤ length.val ∧
    state.1.length.val = initial.length.val + state.2.val ∧
    state.1.word.val.take state.1.length.val = initialPrefix ++ image.val.take state.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun state : ExpandedWord CAP × Std.Usize => length.val - state.2.val)
  · rintro ⟨current, position⟩ ⟨positionBound, currentLength, copied⟩
    dsimp only at positionBound currentLength copied ⊢
    unfold ExpandedWord.append_loop.body
    by_cases before : position < length
    · have imageIndex : position.val < image.val.length := by scalar_tac
      have outputIndex : current.length.val < current.word.val.length := by scalar_tac
      obtain ⟨entry, lookup, rfl⟩ := spec_imp_exists (Array.index_usize_spec image position imageIndex)
      obtain ⟨updated, update, updateValue⟩ := spec_imp_exists
        (Array.update_spec current.word current.length image.val[position.val] (by simpa using outputIndex))
      obtain ⟨nextLength, addLength, lengthValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := current.length) (y := 1#usize) (by scalar_tac))
      obtain ⟨nextPosition, increment, positionValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      have nextLengthVal : nextLength.val = current.length.val + 1 := by simpa using lengthValue
      have nextPositionVal : nextPosition.val = position.val + 1 := by simpa using positionValue
      simp only [if_pos before, lookup, bind_tc_ok, update, addLength, increment, spec_ok]
      refine ⟨⟨by dsimp; scalar_tac, by dsimp; scalar_tac, ?_⟩, by scalar_tac⟩
      change updated.val.take nextLength.val = initialPrefix ++ image.val.take nextPosition.val
      rw [nextLengthVal, nextPositionVal, updateValue]
      change (current.word.val.set current.length.val image.val[position.val]).take _ = _
      rw [List.take_succ_eq_append_getElem (by simpa using outputIndex),
        List.take_set_of_le (le_refl _), List.getElem_set_self]
      rw [copied, List.take_succ_eq_append_getElem imageIndex, List.append_assoc]
    · have endPosition : position.val = length.val := by scalar_tac
      simp only [if_neg before, spec_ok]
      exact ⟨by simpa [endPosition] using currentLength, by simpa [endPosition] using copied⟩
  · exact ⟨by simp, by simp, by simp [initialPrefix]⟩

private theorem expand_loop_complete {A IMAGE OUTPUT : Std.Usize}
    (s : WordSubstitution A IMAGE) (imagesValid : ImagesValid s)
    (input : Slice Std.Usize) (wordValid : WordValid A input.val)
    (initial : ExpandedWord OUTPUT) (position : Std.Usize)
    (fits : initial.length.val + expandedLength s (input.val.drop position.val) ≤ OUTPUT.val) :
    ∃ output, WordSubstitution.expand_loop s input initial position = ok output ∧
      output.length.val = initial.length.val + expandedLength s (input.val.drop position.val) ∧
      output.word.val.take output.length.val =
        initial.word.val.take initial.length.val ++ expandedWord s (input.val.drop position.val) := by
  rw [WordSubstitution.expand_loop, loop.eq_1]
  simp only [WordSubstitution.expand_loop.body]
  by_cases before : position < Slice.len input
  · have bound : position.val < input.val.length := by simpa using before
    obtain ⟨arrow, lookup, rfl⟩ := spec_imp_exists (Slice.index_usize_spec input position bound)
    have arrowBound := wordValid _ (List.getElem_mem bound)
    have wordsBound : (input.val[position.val]).val < s.words.val.length := by simpa using arrowBound
    have lengthsBound : (input.val[position.val]).val < s.lengths.val.length := by simpa using arrowBound
    obtain ⟨image, imageLookup, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec s.words input.val[position.val] wordsBound)
    obtain ⟨length, lengthLookup, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec s.lengths input.val[position.val] lengthsBound)
    have suffixLength : expandedLength s (input.val.drop position.val) =
        s.lengths.val[(input.val[position.val]).val].val +
          expandedLength s (input.val.drop (position.val + 1)) := by
      rw [List.drop_eq_getElem_cons bound]
      simp only [expandedLength, List.map_cons, List.sum_cons, weight, dif_pos arrowBound]
    have suffixWord : expandedWord s (input.val.drop position.val) =
        s.words.val[(input.val[position.val]).val].val.take s.lengths.val[(input.val[position.val]).val].val ++
          expandedWord s (input.val.drop (position.val + 1)) := by
      rw [List.drop_eq_getElem_cons bound]
      simp only [expandedWord, List.flatMap_cons, imageWord, dif_pos arrowBound]
    obtain ⟨appended, appendedRun, appendedLength, appendedWord⟩ := append_complete initial
      s.words.val[(input.val[position.val]).val] s.lengths.val[(input.val[position.val]).val]
      (imagesValid _ arrowBound) (by omega)
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := input.property; scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    obtain ⟨output, returned, outputLength, outputWord⟩ := expand_loop_complete s imagesValid input
      wordValid appended next (by rw [nextVal]; omega)
    refine ⟨output, ?_, ?_, ?_⟩
    · simp only [if_pos before, lookup, bind_tc_ok, imageLookup, lengthLookup, appendedRun, increment]
      exact returned
    · rw [nextVal] at outputLength
      omega
    · rw [outputWord, appendedWord, nextVal, suffixWord, List.append_assoc]
  · have after : input.val.length ≤ position.val := by simpa using before
    refine ⟨initial, ?_, ?_, ?_⟩
    · simp [before]
    · simp [List.drop_of_length_le after, expandedLength]
    · simp [List.drop_of_length_le after, expandedWord]
termination_by input.val.length - position.val
decreasing_by scalar_tac

/-- Valid image prefixes and a fitting full expansion suffice for an actual
successful return of the exact concatenated word. -/
theorem expand_complete {A IMAGE : Std.Usize} (OUTPUT : Std.Usize)
    (s : WordSubstitution A IMAGE) (imagesValid : ImagesValid s)
    (input : Slice Std.Usize) (wordValid : WordValid A input.val)
    (fits : expandedLength s input.val ≤ OUTPUT.val) :
    ∃ output, WordSubstitution.expand OUTPUT s input = ok (.Ok output) ∧
      output.length.val = expandedLength s input.val ∧ output.length.val ≤ OUTPUT.val ∧
      output.word.val.take output.length.val = expandedWord s input.val := by
  obtain ⟨length, preflight, lengthValue⟩ := expanded_len_complete s input wordValid (by scalar_tac)
  let initial : ExpandedWord OUTPUT := ⟨Array.repeat OUTPUT 0#usize, 0#usize⟩
  obtain ⟨output, run, exactLength, exactWord⟩ := expand_loop_complete s imagesValid input wordValid
    initial 0#usize (by simpa [initial] using fits)
  have lengthBound : ¬ length > OUTPUT := by scalar_tac
  refine ⟨output, ?_, by simpa [initial] using exactLength, by simp [initial] at exactLength; omega,
    by simpa [initial] using exactWord⟩
  simp only [WordSubstitution.expand, preflight, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, if_neg lengthBound]
  rw [run]
  rfl

/-- A successful generated expansion carries source validity, the exact full
length, output bounds, and the precise concatenated image word. Only image
admission is assumed; the caller need not supply word or capacity evidence. -/
theorem expand_success {A IMAGE OUTPUT : Std.Usize}
    (s : WordSubstitution A IMAGE) (imagesValid : ImagesValid s)
    (input : Slice Std.Usize) (output : ExpandedWord OUTPUT)
    (returned : WordSubstitution.expand OUTPUT s input = ok (.Ok output)) :
    WordValid A input.val ∧ output.length.val = expandedLength s input.val ∧
      output.length.val ≤ OUTPUT.val ∧
      output.word.val.take output.length.val = expandedWord s input.val := by
  cases preflight : WordSubstitution.expanded_len s input with
  | fail error => simp [WordSubstitution.expand, preflight] at returned
  | div => simp [WordSubstitution.expand, preflight] at returned
  | ok result => cases result with
    | Err error =>
      simp [WordSubstitution.expand, preflight, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
    | Ok needed =>
      obtain ⟨wordValid, neededValue⟩ := expanded_len_success s input needed preflight
      by_cases over : needed > OUTPUT
      · simp only [WordSubstitution.expand, preflight, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, if_pos over] at returned
        cases returned
      · have fits : expandedLength s input.val ≤ OUTPUT.val := by scalar_tac
        obtain ⟨actual, run, exactLength, bounds, exactWord⟩ :=
          expand_complete OUTPUT s imagesValid input wordValid fits
        have same : actual = output := by simpa only [returned, Result.ok.injEq,
          core.result.Result.Ok.injEq] using run.symm
        subst actual
        exact ⟨wordValid, exactLength, bounds, exactWord⟩

/-- With admitted images, an expansion succeeds exactly when every occurrence
is valid and the full mathematical word fits the selected output capacity. -/
theorem expand_exists_iff {A IMAGE : Std.Usize} (OUTPUT : Std.Usize)
    (s : WordSubstitution A IMAGE) (imagesValid : ImagesValid s) (input : Slice Std.Usize) :
    (∃ output, WordSubstitution.expand OUTPUT s input = ok (.Ok output)) ↔
      WordValid A input.val ∧ expandedLength s input.val ≤ OUTPUT.val := by
  constructor
  · rintro ⟨output, returned⟩
    obtain ⟨valid, exactLength, bounds, _⟩ := expand_success s imagesValid input output returned
    exact ⟨valid, by omega⟩
  · rintro ⟨valid, fits⟩
    obtain ⟨output, returned, _⟩ := expand_complete OUTPUT s imagesValid input valid fits
    exact ⟨output, returned⟩

/-- The selected production image accessor returns the exact admitted prefix. -/
theorem image_at_complete {A IMAGE : Std.Usize} (s : WordSubstitution A IMAGE)
    (valid : ImagesValid s) (arrow : Std.Usize) (bound : arrow.val < A.val) :
    ∃ image, WordSubstitution.image_at s arrow = ok image ∧ image.val = imageWord s arrow := by
  obtain ⟨word, wordRun, rfl⟩ := spec_imp_exists
    (Array.index_usize_spec s.words arrow (by simpa using bound))
  obtain ⟨length, lengthRun, rfl⟩ := spec_imp_exists
    (Array.index_usize_spec s.lengths arrow (by simpa using bound))
  unfold WordSubstitution.image_at
  simp only [wordRun, lengthRun, bind_tc_ok]
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  split
  · exact ⟨_, rfl, by simp [imageWord, bound, Array.to_slice, List.slice]⟩
  · rename_i bad
    exfalso
    apply bad
    simpa [Array.to_slice] using valid arrow.val bound

/-- The production accessor exposes exactly the meaningful stored prefix of
any output whose recorded length fits its buffer. -/
theorem arrow_indices_complete {CAP : Std.Usize} (output : ExpandedWord CAP)
    (bound : output.length.val ≤ CAP.val) :
    ∃ indices, ExpandedWord.arrow_indices output = ok indices ∧
      indices.val = output.word.val.take output.length.val := by
  unfold ExpandedWord.arrow_indices
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  split
  · exact ⟨_, rfl, by simp [Array.to_slice, List.slice]⟩
  · rename_i bad
    exfalso
    apply bad
    simpa [Array.to_slice] using bound

/-- Prefix expansion lengths are monotone, including erased occurrences. -/
theorem expandedLength_take_mono {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (word : List Std.Usize)
    {begin end_ : Nat} (ordered : begin ≤ end_) :
    expandedLength s (word.take begin) ≤ expandedLength s (word.take end_) := by
  have split : word.take end_ = word.take begin ++ (word.drop begin).take (end_ - begin) := by
    simpa only [Nat.add_sub_of_le ordered] using
      (List.take_add (l := word) (i := begin) (j := end_ - begin))
  rw [split, expandedLength_append]
  omega

/-- An interval's expansion length is the difference of its prefix lengths. -/
theorem expandedLength_subword {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (word : List Std.Usize)
    {begin end_ : Nat} (ordered : begin ≤ end_) :
    expandedLength s ((word.drop begin).take (end_ - begin)) =
      expandedLength s (word.take end_) - expandedLength s (word.take begin) := by
  have split : word.take end_ = word.take begin ++ (word.drop begin).take (end_ - begin) := by
    simpa only [Nat.add_sub_of_le ordered] using
      (List.take_add (l := word) (i := begin) (j := end_ - begin))
  rw [split, expandedLength_append]
  omega

/-- Expanded source prefixes are exact prefixes of the expanded aggregate. -/
theorem expandedWord_take {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (valid : ImagesValid s)
    (word : List Std.Usize) (position : Nat) :
    expandedWord s (word.take position) =
      (expandedWord s word).take (expandedLength s (word.take position)) := by
  have joined : expandedWord s (word.take position) ++ expandedWord s (word.drop position) =
      expandedWord s word := by
    rw [← expandedWord_append, List.take_append_drop]
  calc
    expandedWord s (word.take position) =
        (expandedWord s (word.take position) ++ expandedWord s (word.drop position)).take
          (expandedLength s (word.take position)) := by
      rw [← expandedWord_length s valid]
      simp only [List.take_append_length]
    _ = _ := by rw [joined]

/-- Expansion commutes with selecting the interval between two prefix cuts. -/
theorem expandedWord_subword {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (valid : ImagesValid s)
    (word : List Std.Usize) {begin end_ : Nat} (ordered : begin ≤ end_) :
    expandedWord s ((word.drop begin).take (end_ - begin)) =
      ((expandedWord s word).drop (expandedLength s (word.take begin))).take
        (expandedLength s (word.take end_) - expandedLength s (word.take begin)) := by
  have split : word.take end_ = word.take begin ++ (word.drop begin).take (end_ - begin) := by
    simpa only [Nat.add_sub_of_le ordered] using
      (List.take_add (l := word) (i := begin) (j := end_ - begin))
  conv_rhs => rw [← List.drop_take]
  rw [← expandedWord_take s valid, split, expandedWord_append,
    ← expandedWord_length s valid (word.take begin)]
  simp only [List.drop_append_length]

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.imageWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.imageWord
/-- info: 'Minerva.Verification.Potentia.expandedWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedWord
/-- info: 'Minerva.Verification.Potentia.expandedWord_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedWord_append
/-- info: 'Minerva.Verification.Potentia.imageWord_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.imageWord_length
/-- info: 'Minerva.Verification.Potentia.expandedWord_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedWord_length
/-- info: 'Minerva.Verification.Potentia.append_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.append_complete
/-- info: 'Minerva.Verification.Potentia.expand_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expand_complete
/-- info: 'Minerva.Verification.Potentia.expand_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expand_success
/-- info: 'Minerva.Verification.Potentia.expand_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expand_exists_iff
/-- info: 'Minerva.Verification.Potentia.arrow_indices_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.arrow_indices_complete

/-- info: 'Minerva.Verification.Potentia.image_at_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.image_at_complete

/-- info: 'Minerva.Verification.Potentia.expandedLength_take_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedLength_take_mono
/-- info: 'Minerva.Verification.Potentia.expandedLength_subword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedLength_subword
/-- info: 'Minerva.Verification.Potentia.expandedWord_take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedWord_take
/-- info: 'Minerva.Verification.Potentia.expandedWord_subword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.expandedWord_subword
