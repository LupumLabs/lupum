import Minerva.Verification.Potentia.MapCutLift

/-! Constructor-fed examples for exact cut selection, erasure and capacity. -/
namespace Minerva.Verification.Potentia.MapCutLiftExamples
open Aeneas Aeneas.Std Result potentia nerve word_substitution path_mapping
open MinervaOrder.Spine

private def loops : quiver.Quiv Unit 1#usize 3#usize :=
  ⟨Array.repeat 1#usize (), Array.repeat 3#usize ⟨0#usize, 0#usize⟩, 0#u8⟩

private theorem loops_valid : QuiverValid loops := by
  intro i bound
  simp only [loops, Array.repeat_val, List.getElem_replicate]
  decide

private theorem loops_connected (word : List Std.Usize) (valid : WordValid 3#usize word) :
    (incidenceSystem loops.arrows.val).Path word 0#usize 0#usize := by
  induction word with
  | nil => exact LTS.Path.nil _
  | cons arrow rest ih =>
    apply LTS.Path.cons (q := 0#usize)
    · refine ⟨(by simpa [loops, Array.repeat_val] using valid arrow (by simp)), ?_, ?_⟩ <;>
        simp only [loops, Array.repeat_val, List.getElem_replicate]
    · exact ih (fun next member => valid next (by simp [member]))

private def firstSubstitution : WordSubstitution 3#usize 2#usize :=
  ⟨⟨[⟨[0#usize, 1#usize], by decide⟩, ⟨[2#usize, 99#usize], by decide⟩,
      ⟨[99#usize, 99#usize], by decide⟩], by decide⟩,
    ⟨[2#usize, 1#usize, 0#usize], by decide⟩⟩

private def nextSubstitution : WordSubstitution 3#usize 1#usize :=
  ⟨⟨[⟨[0#usize], by decide⟩, ⟨[99#usize], by decide⟩, ⟨[2#usize], by decide⟩], by decide⟩,
    ⟨[1#usize, 0#usize, 1#usize], by decide⟩⟩

private def loopMap {IMAGE : Std.Usize} (substitution : WordSubstitution 3#usize IMAGE) :
    PathMap Unit Unit 1#usize 3#usize 1#usize 3#usize IMAGE :=
  ⟨loops, loops, Array.repeat 1#usize 0#usize, substitution⟩

private abbrev firstMap := loopMap firstSubstitution
private abbrev nextMap := loopMap nextSubstitution

private theorem index_cases {i : Nat} (bound : i < (3#usize).val) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp at bound
  omega

private theorem arrow_cases {arrow : Std.Usize} (bound : arrow.val < (3#usize).val) :
    arrow = 0#usize ∨ arrow = 1#usize ∨ arrow = 2#usize := by
  rcases index_cases bound with zero | one | two
  · exact .inl (UScalar.eq_of_val_eq zero)
  · exact .inr (.inl (UScalar.eq_of_val_eq one))
  · exact .inr (.inr (UScalar.eq_of_val_eq two))

private theorem loopMap_valid {IMAGE : Std.Usize} (substitution : WordSubstitution 3#usize IMAGE)
    (images : ImagesValid substitution)
    (wordValid : ∀ arrow, arrow.val < (3#usize).val → WordValid 3#usize (imageWord substitution arrow)) :
    PathMapWitness (loopMap substitution) := by
  refine ⟨loops_valid, images, ?_, ?_⟩
  · intro i bound
    simp [loopMap, Array.repeat_val]
  · intro arrow bound
    have rawBound : arrow.val < loops.arrows.val.length := by simpa [loops, Array.repeat_val] using bound
    have incidence : loops.arrows.val[arrow.val] = ⟨0#usize, 0#usize⟩ := by
      simp only [loops, Array.repeat_val, List.getElem_replicate]
    have endpoint : vertexImage (loopMap substitution).vertices 0#usize = 0#usize := rfl
    change (incidenceSystem loops.arrows.val).Path (imageWord substitution arrow)
      (vertexImage (loopMap substitution).vertices loops.arrows.val[arrow.val].source)
      (vertexImage (loopMap substitution).vertices loops.arrows.val[arrow.val].target)
    rw [incidence, endpoint]
    exact loops_connected _ (wordValid arrow bound)

private theorem first_valid : PathMapWitness firstMap := by
  apply loopMap_valid
  · intro i bound
    rcases index_cases bound with rfl | rfl | rfl <;> simp [firstSubstitution]
  · intro arrow bound
    rcases arrow_cases bound with rfl | rfl | rfl <;> simp [firstSubstitution, imageWord, WordValid]

private theorem next_valid : PathMapWitness nextMap := by
  apply loopMap_valid
  · intro i bound
    rcases index_cases bound with rfl | rfl | rfl <;> simp [nextSubstitution]
  · intro arrow bound
    rcases arrow_cases bound with rfl | rfl | rfl <;> simp [nextSubstitution, imageWord, WordValid]

private theorem composition_complete :
    ∃ output, PathMap.then_checked 1#usize firstMap nextMap true = ok (.Ok output) ∧
      MapCompositionWitness firstMap nextMap output := by
  apply then_checked_complete _ _ _ first_valid next_valid rfl
  intro arrow bound
  rcases arrow_cases bound with rfl | rfl | rfl <;>
    simp [loopMap, firstSubstitution, nextSubstitution, imageWord, expandedLength, weight]

private theorem input_complete {POINTS CAP : Std.Usize} (word : Slice Std.Usize)
    (cuts : Array Std.Usize POINTS) (size : Std.Usize) (length : word.val.length = size.val)
    (fits : word.val.length ≤ CAP.val) (wordValid : WordValid 3#usize word.val)
    (cutsValid : NerveCutsValid size cuts) :
    ∃ input : Nerve Unit 1#usize 3#usize POINTS CAP,
      StoredNerveValid input ∧ path.Path.new CAP loops 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path cuts = ok (.Ok input) ∧ input.path.quiv = loops ∧
      input.path.length = size ∧ storedPathWord input.path = word.val ∧ input.cuts = cuts := by
  obtain ⟨stored, pathRun, owner, _, _, storedLength, _, meaningful, _⟩ :=
    path_new_complete CAP loops 0#usize 0#usize word (by decide) fits (loops_connected _ wordValid)
  have lengthEq : stored.length = size := by
    apply UScalar.eq_of_val_eq
    rw [storedLength]
    exact length
  let input : Nerve Unit 1#usize 3#usize POINTS CAP := ⟨stored, cuts⟩
  have nerveRun : Nerve.new stored cuts = ok (.Ok input) :=
    (nerve_new_success_iff stored cuts input).mpr ⟨rfl, by simpa [lengthEq] using cutsValid⟩
  exact ⟨input, ⟨path_new_stored_valid _ _ _ _ _ pathRun, owner.symm ▸ loops_valid,
    ((nerve_new_success_iff _ _ _).mp nerveRun).2⟩, pathRun, nerveRun, owner,
    lengthEq, meaningful, rfl⟩

private def sourceWord : Slice Std.Usize := ⟨[0#usize, 1#usize], by simp; scalar_tac⟩
private def sourceCuts : Array Std.Usize 3#usize := ⟨[0#usize, 1#usize, 2#usize], by decide⟩

private theorem source_cuts_valid : NerveCutsValid 2#usize sourceCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    rcases index_cases bound with rfl | rfl | rfl <;> simp [sourceCuts, nerveCut]
  · intro i bound positive
    rcases index_cases bound with rfl | rfl | rfl <;> simp [sourceCuts, nerveCut] at *

/-- The same suffix request permits offsets one and two. Only two joins the
first map at the selected source cut, and its exact prefix retains the erased
occurrence. The actual staged and fused final results agree. -/
theorem earliest_suffix_lift_can_stick :
    ∃ (input : Nerve Unit 1#usize 3#usize 3#usize 2#usize)
      (middle : Nerve Unit 1#usize 3#usize 3#usize 3#usize)
      (output direct : Nerve Unit 1#usize 3#usize 3#usize 2#usize)
      (composed : PathMap Unit Unit 1#usize 3#usize 1#usize 3#usize 1#usize),
      path.Path.new 2#usize loops 0#usize sourceWord = ok (.Ok input.path) ∧
      Nerve.new input.path sourceCuts = ok (.Ok input) ∧
      PathMap.then_checked 1#usize firstMap nextMap true = ok (.Ok composed) ∧
      PathMap.map_nerve_checked 3#usize firstMap input true = ok (.Ok middle) ∧
      PathMap.map_nerve_checked 2#usize nextMap middle true = ok (.Ok output) ∧
      PathMap.map_nerve_checked 2#usize composed input true = ok (.Ok direct) ∧
      SameNerveObservation output direct ∧
      storedPathWord middle.path = [0#usize, 1#usize, 2#usize] ∧
      storedPathWord output.path = [0#usize, 2#usize] ∧
      (nerveCut middle.cuts 1).val = 2 ∧ (nerveCut output.cuts 1).val = 1 ∧
      ExactCutLift nextMap.substitution middle.path output.path 1 1 ∧
      (∀ b, ExactCutLift nextMap.substitution middle.path output.path b 1 → 1 ≤ b) ∧
      (¬ ∃ c, ExactCutLift firstMap.substitution input.path middle.path c 1) ∧
      ExactCutLift firstMap.substitution input.path middle.path 1 2 ∧
      ExactCutLift nextMap.substitution middle.path output.path 2 1 ∧
      ExactCutLift composed.substitution input.path direct.path 1 1 ∧
      (1#usize ∈ (storedPathWord middle.path).take 2 ∧
        1#usize ∉ (storedPathWord middle.path).take 1) := by
  obtain ⟨input, inputValid, pathRun, inputRun, aligned, _, inputWord, inputCuts⟩ :=
    input_complete (CAP := 2#usize) sourceWord sourceCuts 2#usize (by decide) (by decide)
      (by simp [sourceWord, WordValid]) source_cuts_valid
  have firstFits : expandedLength firstMap.substitution (storedPathWord input.path) ≤ (3#usize).val := by
    rw [inputWord]
    decide
  obtain ⟨middle, firstRun, mappedFirst⟩ := map_nerve_complete 3#usize firstMap first_valid loops_valid
    input inputValid aligned firstFits
  have middleWord : storedPathWord middle.path = [0#usize, 1#usize, 2#usize] := by
    have expanded : storedPathWord middle.path = expandedWord firstMap.substitution
        (storedPathWord input.path) := mappedFirst.mapping.word
    rw [expanded, inputWord]
    rfl
  have nextFits : expandedLength nextMap.substitution (storedPathWord middle.path) ≤ (2#usize).val := by
    rw [middleWord]
    decide
  obtain ⟨output, nextRun, mappedNext⟩ := map_nerve_complete 2#usize nextMap next_valid loops_valid
    middle mappedFirst.valid mappedFirst.mapping.owner nextFits
  have outputWord : storedPathWord output.path = [0#usize, 2#usize] := by
    have expanded : storedPathWord output.path = expandedWord nextMap.substitution
        (storedPathWord middle.path) := mappedNext.mapping.word
    rw [expanded, middleWord]
    rfl
  obtain ⟨composed, compositionRun, _⟩ := composition_complete
  obtain ⟨direct, directRun, agrees, lifts⟩ := map_nerve_staged_cut_lifts firstMap nextMap
    first_valid next_valid loops_valid loops_valid rfl composed true compositionRun input inputValid
    aligned middle true firstRun output true nextRun
  have inputOne : (nerveCut input.cuts 1).val = 1 := by rw [inputCuts]; rfl
  have middleOne : (nerveCut middle.cuts 1).val = 2 := by
    rw [mappedFirst.cuts 1 (by decide), inputOne, inputWord]
    rfl
  have outputOne : (nerveCut output.cuts 1).val = 1 := by
    rw [mappedNext.cuts 1 (by decide), middleOne, middleWord]
    rfl
  have directOne : (nerveCut direct.cuts 1).val = 1 := by rw [← agrees.cuts]; exact outputOne
  have suffix := exactCutLift_iff nextMap.substitution next_valid.imagesValid middle.path
    output.path mappedNext.mapping.word
  have earliest : ExactCutLift nextMap.substitution middle.path output.path 1 1 := by
    apply (suffix 1 1).mpr
    rw [middleWord]
    decide
  have least : ∀ b, ExactCutLift nextMap.substitution middle.path output.path b 1 → 1 ≤ b := by
    intro b exactLift
    by_contra! before
    have zero : b = 0 := by omega
    subst b
    have impossible := ((suffix 0 1).mp exactLift).2
    simp [expandedLength] at impossible
  have noJoin : ¬ ∃ c, ExactCutLift firstMap.substitution input.path middle.path c 1 := by
    rintro ⟨c, exactLift⟩
    obtain ⟨bound, cut⟩ := (exactCutLift_iff firstMap.substitution first_valid.imagesValid input.path
      middle.path mappedFirst.mapping.word c 1).mp exactLift
    have choices : c = 0 ∨ c = 1 ∨ c = 2 := by simp [inputWord, sourceWord] at bound; omega
    rcases choices with rfl | rfl | rfl <;>
      simp [inputWord, sourceWord, loopMap, firstSubstitution, expandedLength, weight] at cut
  obtain ⟨left, right, fused⟩ := lifts 1 (by decide)
  rw [inputOne, middleOne] at left
  rw [middleOne, outputOne] at right
  rw [inputOne, directOne] at fused
  refine ⟨input, middle, output, direct, composed, pathRun, inputRun, compositionRun, firstRun,
    nextRun, directRun, agrees, middleWord, outputWord, middleOne, outputOne, earliest, least,
    noJoin, left, right, fused, ?_, ?_⟩
  · exact left.transport (fun prefixWord => 1#usize ∈ prefixWord) (by rw [inputWord]; decide)
  · rw [middleWord]
    decide

private def singleWord (arrow : Std.Usize) : Slice Std.Usize := ⟨[arrow], by simp; scalar_tac⟩
private def singleCuts : Array Std.Usize 2#usize := ⟨[0#usize, 1#usize], by decide⟩

private theorem single_cuts_valid : NerveCutsValid 1#usize singleCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [singleCuts, nerveCut]
  · intro i bound positive
    have : i = 1 := by simp at bound; omega
    subst i
    decide

private theorem single_input_complete (arrow : Std.Usize) (bound : arrow.val < (3#usize).val) :
    ∃ input : Nerve Unit 1#usize 3#usize 2#usize 1#usize,
      StoredNerveValid input ∧ path.Path.new 1#usize loops 0#usize (singleWord arrow) = ok (.Ok input.path) ∧
      Nerve.new input.path singleCuts = ok (.Ok input) ∧ input.path.quiv = loops ∧
      input.path.length = 1#usize ∧ storedPathWord input.path = [arrow] ∧ input.cuts = singleCuts :=
  input_complete (singleWord arrow) singleCuts 1#usize (by rfl) (by simp [singleWord])
    (by simpa [singleWord, WordValid] using bound) single_cuts_valid

/-- The same source is refused by the staged intermediate bound with its exact
size payload and admitted by the fused map at final capacity one. -/
theorem intermediate_capacity_refuses_fitting_fusion :
    ∃ (input direct : Nerve Unit 1#usize 3#usize 2#usize 1#usize)
      (composed : PathMap Unit Unit 1#usize 3#usize 1#usize 3#usize 1#usize),
      path.Path.new 1#usize loops 0#usize (singleWord 0#usize) = ok (.Ok input.path) ∧
      Nerve.new input.path singleCuts = ok (.Ok input) ∧
      PathMap.then_checked 1#usize firstMap nextMap true = ok (.Ok composed) ∧
      PathMap.map_nerve_checked 1#usize firstMap input true =
        ok (.Err (.Expansion (.Capacity 2#usize 1#usize))) ∧
      PathMap.map_nerve_checked 1#usize composed input true = ok (.Ok direct) ∧
      storedPathWord direct.path = [0#usize] ∧ (nerveCut direct.cuts 1).val = 1 ∧
      ExactCutLift composed.substitution input.path direct.path 1 1 := by
  obtain ⟨input, inputValid, pathRun, inputRun, aligned, _, inputWord, inputCuts⟩ :=
    single_input_complete 0#usize (by decide)
  have firstLength : expandedLength firstMap.substitution (storedPathWord input.path) = 2 := by
    rw [inputWord]
    rfl
  obtain ⟨needed, neededValue, refused⟩ := map_nerve_capacity 1#usize firstMap input inputValid aligned
    (by rw [firstLength]; scalar_tac) (by rw [firstLength]; decide)
  have neededTwo : needed = 2#usize := UScalar.eq_of_val_eq (neededValue.trans firstLength)
  rw [neededTwo] at refused
  obtain ⟨composed, compositionRun, composition⟩ := composition_complete
  have wordValid := incidence_path_word_valid input.path.quiv inputValid.path.connected
  have composedWord : expandedWord composed.substitution (storedPathWord input.path) = [0#usize] := by
    rw [composition_expandedWord firstMap.substitution nextMap.substitution composed.substitution
      composition.substitution _ wordValid, inputWord]
    rfl
  have fits : expandedLength composed.substitution (storedPathWord input.path) ≤ (1#usize).val := by
    rw [← expandedWord_length composed.substitution composition.valid.imagesValid, composedWord]
    decide
  obtain ⟨direct, directRun, mapped⟩ := map_nerve_complete 1#usize composed composition.valid
    (composition.target ▸ loops_valid) input inputValid (aligned.trans composition.source.symm) fits
  have directWord : storedPathWord direct.path = [0#usize] := mapped.mapping.word.trans composedWord
  have directLength : direct.path.length.val = 1 := by
    rw [← storedPathWord_length direct.path mapped.valid.path, directWord]
    rfl
  have directOne : (nerveCut direct.cuts 1).val = 1 := by
    rw [show nerveCut direct.cuts 1 = direct.path.length from mapped.valid.cuts.last]
    exact directLength
  have inputOne : (nerveCut input.cuts 1).val = 1 := by rw [inputCuts]; rfl
  have selected := mapped.selectedCutLift composition.valid inputValid 1 (by decide)
  rw [inputOne, directOne] at selected
  exact ⟨input, direct, composed, pathRun, inputRun, compositionRun, refused, directRun,
    directWord, directOne, selected⟩

/-- Admitting the whole expanded word still leaves its interior boundary with
an empty source fibre. -/
theorem atomic_expansion_interior_has_no_cut :
    ∃ (input : Nerve Unit 1#usize 3#usize 2#usize 1#usize)
      (output : Nerve Unit 1#usize 3#usize 2#usize 2#usize),
      path.Path.new 1#usize loops 0#usize (singleWord 0#usize) = ok (.Ok input.path) ∧
      Nerve.new input.path singleCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 2#usize firstMap input true = ok (.Ok output) ∧
      storedPathWord output.path = [0#usize, 1#usize] ∧ 1 < output.path.length.val ∧
      ¬ ∃ c, ExactCutLift firstMap.substitution input.path output.path c 1 := by
  obtain ⟨input, inputValid, pathRun, inputRun, aligned, _, inputWord, _⟩ :=
    single_input_complete 0#usize (by decide)
  have fits : expandedLength firstMap.substitution (storedPathWord input.path) ≤ (2#usize).val := by
    rw [inputWord]
    decide
  obtain ⟨output, returned, mapped⟩ := map_nerve_complete 2#usize firstMap first_valid loops_valid
    input inputValid aligned fits
  have word : storedPathWord output.path = expandedWord firstMap.substitution (storedPathWord input.path) :=
    mapped.mapping.word
  have outputWord : storedPathWord output.path = [0#usize, 1#usize] := by
    rw [word, inputWord]
    rfl
  refine ⟨input, output, pathRun, inputRun, returned, outputWord, ?_, ?_⟩
  · rw [← storedPathWord_length output.path mapped.valid.path, outputWord]
    decide
  · rintro ⟨c, selected⟩
    obtain ⟨bound, cut⟩ := (exactCutLift_iff firstMap.substitution first_valid.imagesValid input.path
      output.path word c 1).mp selected
    have choices : c = 0 ∨ c = 1 := by simp [inputWord] at bound; omega
    rcases choices with rfl | rfl <;>
      simp [inputWord, loopMap, firstSubstitution, expandedLength, weight] at cut

/-- A repeated output cut at capacity zero can be the image of a retained,
nonempty source leg. Both source endpoints are selected independently. -/
theorem repeated_target_cut_retains_erased_leg :
    ∃ (input : Nerve Unit 1#usize 3#usize 2#usize 1#usize)
      (output : Nerve Unit 1#usize 3#usize 2#usize 0#usize),
      path.Path.new 1#usize loops 0#usize (singleWord 1#usize) = ok (.Ok input.path) ∧
      Nerve.new input.path singleCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 0#usize nextMap input true = ok (.Ok output) ∧
      storedPathWord output.path = [] ∧ (nerveCut output.cuts 0).val = (nerveCut output.cuts 1).val ∧
      ((storedPathWord input.path).drop (nerveCut input.cuts 0).val).take
        ((nerveCut input.cuts 1).val - (nerveCut input.cuts 0).val) = [1#usize] ∧
      ExactCutLift nextMap.substitution input.path output.path 0 0 ∧
      ExactCutLift nextMap.substitution input.path output.path 1 0 := by
  obtain ⟨input, inputValid, pathRun, inputRun, aligned, _, inputWord, inputCuts⟩ :=
    single_input_complete 1#usize (by decide)
  have fits : expandedLength nextMap.substitution (storedPathWord input.path) ≤ (0#usize).val := by
    rw [inputWord]
    decide
  obtain ⟨output, returned, mapped⟩ := map_nerve_complete 0#usize nextMap next_valid loops_valid
    input inputValid aligned fits
  have word : storedPathWord output.path =
      expandedWord nextMap.substitution (storedPathWord input.path) := mapped.mapping.word
  have outputWord : storedPathWord output.path = [] := by rw [word, inputWord]; rfl
  have outputLength : output.path.length.val = 0 := by
    rw [← storedPathWord_length output.path mapped.valid.path, outputWord]
    rfl
  have outputZero : (nerveCut output.cuts 0).val = 0 := by rw [mapped.valid.cuts.first]; rfl
  have outputOne : (nerveCut output.cuts 1).val = 0 := by
    rw [show nerveCut output.cuts 1 = output.path.length from mapped.valid.cuts.last]
    exact outputLength
  have inputZero : (nerveCut input.cuts 0).val = 0 := by rw [inputCuts]; rfl
  have inputOne : (nerveCut input.cuts 1).val = 1 := by rw [inputCuts]; rfl
  have first := mapped.selectedCutLift next_valid inputValid 0 (by decide)
  have last := mapped.selectedCutLift next_valid inputValid 1 (by decide)
  rw [inputZero, outputZero] at first
  rw [inputOne, outputOne] at last
  refine ⟨input, output, pathRun, inputRun, returned, outputWord, outputZero.trans outputOne.symm,
    ?_, first, last⟩
  rw [inputWord, inputZero, inputOne]
  rfl

private def malformedInput : path.Path Unit 1#usize 3#usize 1#usize :=
  ⟨loops, 0#usize, 0#usize, Array.repeat 1#usize 1#usize, 2#usize⟩

private def malformedOutput : path.Path Unit 1#usize 3#usize 0#usize :=
  ⟨loops, 0#usize, 0#usize, Array.repeat 0#usize 0#usize, 1#usize⟩

/-- A raw declared length can exceed the meaningful buffer. In either path,
the declared bound and saturated prefix equation can hold at an absent cut. -/
theorem declared_lengths_cannot_fabricate_boundaries :
    storedPathWord malformedOutput = expandedWord nextMap.substitution (storedPathWord malformedInput) ∧
    2 ≤ malformedInput.length.val ∧ 1 ≤ malformedOutput.length.val ∧
    expandedWord nextMap.substitution ((storedPathWord malformedInput).take 2) =
      (storedPathWord malformedOutput).take 0 ∧
    expandedWord nextMap.substitution ((storedPathWord malformedInput).take 1) =
      (storedPathWord malformedOutput).take 1 ∧
    ¬ ExactCutLift nextMap.substitution malformedInput malformedOutput 2 0 ∧
    ¬ ExactCutLift nextMap.substitution malformedInput malformedOutput 1 1 := by
  refine ⟨rfl, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro lift
    have impossible : 2 ≤ 1 := lift.sourceBound
    omega
  · intro lift
    have impossible : 1 ≤ 0 := lift.targetBound
    omega

end Minerva.Verification.Potentia.MapCutLiftExamples

/-- info: 'Minerva.Verification.Potentia.MapCutLiftExamples.earliest_suffix_lift_can_stick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCutLiftExamples.earliest_suffix_lift_can_stick
/-- info: 'Minerva.Verification.Potentia.MapCutLiftExamples.intermediate_capacity_refuses_fitting_fusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCutLiftExamples.intermediate_capacity_refuses_fitting_fusion
/-- info: 'Minerva.Verification.Potentia.MapCutLiftExamples.atomic_expansion_interior_has_no_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCutLiftExamples.atomic_expansion_interior_has_no_cut
/-- info: 'Minerva.Verification.Potentia.MapCutLiftExamples.repeated_target_cut_retains_erased_leg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCutLiftExamples.repeated_target_cut_retains_erased_leg
/-- info: 'Minerva.Verification.Potentia.MapCutLiftExamples.declared_lengths_cannot_fabricate_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCutLiftExamples.declared_lengths_cannot_fabricate_boundaries
