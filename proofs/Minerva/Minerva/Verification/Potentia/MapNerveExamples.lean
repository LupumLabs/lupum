import Minerva.Verification.Potentia.MapNerve

/-! Constructor-fed cut substitution, erasure and complete refusal controls. -/
namespace Minerva.Verification.Potentia.MapNerveExamples
open Aeneas Aeneas.Std Result potentia nerve word_substitution path_mapping
open MinervaOrder.Spine
open MinervaExtract.ResultModel.Dependent

private def carrier : quiver.Quiv Unit 4#usize 3#usize :=
  ⟨⟨[(), (), (), ()], by decide⟩,
    ⟨[⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩, ⟨2#usize, 3#usize⟩], by decide⟩, 0#u8⟩
private def vertices : Array Std.Usize 4#usize := ⟨[0#usize, 2#usize, 2#usize, 3#usize], by decide⟩
private def substitution : WordSubstitution 3#usize 2#usize :=
  ⟨⟨[⟨[0#usize, 1#usize], by decide⟩, ⟨[99#usize, 99#usize], by decide⟩,
       ⟨[2#usize, 99#usize], by decide⟩], by decide⟩,
    ⟨[2#usize, 0#usize, 1#usize], by decide⟩⟩
private def mapping : PathMap Unit Unit 4#usize 3#usize 4#usize 3#usize 2#usize :=
  ⟨carrier, carrier, vertices, substitution⟩
private def word : Slice Std.Usize := ⟨[0#usize, 1#usize, 2#usize], by simp; scalar_tac⟩
private def spineCuts : Array Std.Usize 4#usize := ⟨[0#usize, 1#usize, 2#usize, 3#usize], by decide⟩

private theorem carrier_bounds : QuiverValid carrier := by
  intro i bound
  have : i < 3 := by simpa using bound
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [carrier]
private theorem carrier_admitted : quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) :=
  (quiver_new_success_iff _ _ _).mpr ⟨rfl, carrier_bounds⟩
private theorem carrier_valid : QuiverValid carrier :=
  ((quiver_new_success_iff _ _ _).mp carrier_admitted).2

private theorem image_bounds : ImagesValid substitution := by
  intro i bound
  have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
  rcases this with rfl | rfl | rfl <;> simp [substitution]
private theorem images_admitted :
    WordSubstitution.new substitution.words substitution.lengths = ok (.Ok substitution) :=
  (new_success_iff _ _ _).mpr ⟨rfl, image_bounds⟩
private theorem images_valid : ImagesValid substitution :=
  ((new_success_iff _ _ _).mp images_admitted).2

private theorem mapping_bounds : PathMapWitness mapping := by
  refine ⟨carrier_valid, images_valid, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [mapping, vertices]
  · intro arrow bound
    have : arrow.val = 0 ∨ arrow.val = 1 ∨ arrow.val = 2 := by simp at bound; omega
    rcases this with zero | one | two
    · have same : arrow = 0#usize := UScalar.eq_of_val_eq zero
      subst arrow
      simp only [mapping, carrier, vertices, substitution, imageWord, vertexImage]
      apply LTS.Path.cons (q := 1#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · apply LTS.Path.cons (q := 2#usize)
        · exact ⟨by decide, rfl, rfl⟩
        · exact LTS.Path.nil _
    · have same : arrow = 1#usize := UScalar.eq_of_val_eq one
      subst arrow
      exact LTS.Path.nil _
    · have same : arrow = 2#usize := UScalar.eq_of_val_eq two
      subst arrow
      simp only [mapping, carrier, vertices, substitution, imageWord, vertexImage]
      apply LTS.Path.cons (q := 3#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · exact LTS.Path.nil _
private theorem mapping_admitted : PathMap.new carrier carrier vertices substitution = ok (.Ok mapping) :=
  (path_map_new_success_iff _ _ _ _ carrier_valid images_valid mapping).mpr ⟨rfl, mapping_bounds⟩
private theorem mapping_valid : PathMapWitness mapping :=
  ((path_map_new_success_iff _ _ _ _ carrier_valid images_valid mapping).mp mapping_admitted).2

private theorem word_connected : (incidenceSystem carrier.arrows.val).Path word.val 0#usize 3#usize := by
  apply LTS.Path.cons (q := 1#usize)
  · exact ⟨by decide, rfl, rfl⟩
  · apply LTS.Path.cons (q := 2#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · apply LTS.Path.cons (q := 3#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · exact LTS.Path.nil _

private theorem spine_valid : NerveCutsValid 3#usize spineCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [spineCuts, nerveCut]
  · intro i bound positive
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [spineCuts, nerveCut]

private theorem input_complete :
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize) (_ : StoredNerveValid input),
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      input.path.quiv = carrier ∧ input.path.source = 0#usize ∧ input.path.target = 3#usize ∧
      input.path.length = 3#usize ∧ storedPathWord input.path = word.val ∧ input.cuts = spineCuts := by
  obtain ⟨path, pathRun, owner, source, target, length, _, meaningful, _⟩ :=
    path_new_complete 3#usize carrier 0#usize 3#usize word (by decide) (by decide) word_connected
  change storedPathWord path = word.val at meaningful
  have lengthEq : path.length = 3#usize := UScalar.eq_of_val_eq (by
    simpa [word] using congrArg UScalar.val length)
  let input : Nerve Unit 4#usize 3#usize 4#usize 3#usize := ⟨path, spineCuts⟩
  have inputRun : Nerve.new path spineCuts = ok (.Ok input) :=
    (nerve_new_success_iff path spineCuts input).mpr ⟨rfl, by simpa [lengthEq] using spine_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  exact ⟨input, valid, pathRun, inputRun, owner, source, target, lengthEq, meaningful, rfl⟩

private theorem cuts_exact {POINTS : Std.Usize} (actual expected : Array Std.Usize POINTS)
    (entries : ∀ i, i < POINTS.val → (nerveCut actual i).val = (nerveCut expected i).val) :
    actual = expected := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i leftBound rightBound
    have within : i < POINTS.val := by simpa using leftBound
    apply UScalar.eq_of_val_eq
    simpa only [nerveCut_eq actual i within, nerveCut_eq expected i within] using entries i within


private def erasedWord : Slice Std.Usize := ⟨[1#usize], by simp; scalar_tac⟩
private def erasedCuts : Array Std.Usize 3#usize := ⟨[0#usize, 1#usize, 1#usize], by decide⟩
private theorem erased_cuts_valid : NerveCutsValid 1#usize erasedCuts := by
  refine ⟨by decide, ?_, ?_, rfl, rfl⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [erasedCuts, nerveCut]
  · intro i bound positive
    have : i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [erasedCuts, nerveCut]

private theorem erased_input_complete :
    ∃ (input : Nerve Unit 4#usize 3#usize 3#usize 1#usize) (_ : StoredNerveValid input),
      path.Path.new 1#usize carrier 1#usize erasedWord = ok (.Ok input.path) ∧
      Nerve.new input.path erasedCuts = ok (.Ok input) ∧
      input.path.quiv = carrier ∧ input.path.source = 1#usize ∧ input.path.target = 2#usize ∧
      input.path.length = 1#usize ∧ storedPathWord input.path = erasedWord.val ∧ input.cuts = erasedCuts := by
  have connected : (incidenceSystem carrier.arrows.val).Path erasedWord.val 1#usize 2#usize := by
    apply LTS.Path.cons (q := 2#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · exact LTS.Path.nil _
  obtain ⟨path, pathRun, owner, source, target, length, _, meaningful, _⟩ :=
    path_new_complete 1#usize carrier 1#usize 2#usize erasedWord (by decide) (by decide) connected
  change storedPathWord path = erasedWord.val at meaningful
  have lengthEq : path.length = 1#usize := UScalar.eq_of_val_eq (by
    simpa [erasedWord] using congrArg UScalar.val length)
  let input : Nerve Unit 4#usize 3#usize 3#usize 1#usize := ⟨path, erasedCuts⟩
  have inputRun : Nerve.new path erasedCuts = ok (.Ok input) :=
    (nerve_new_success_iff path erasedCuts input).mpr ⟨rfl, by simpa [lengthEq] using erased_cuts_valid⟩
  have valid : StoredNerveValid input :=
    ⟨path_new_stored_valid _ _ _ _ _ pathRun, by simpa [input, owner] using carrier_valid,
      ((nerve_new_success_iff _ _ _).mp inputRun).2⟩
  exact ⟨input, valid, pathRun, inputRun, owner, source, target, lengthEq, meaningful, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Actual constructors feed a certified nonuniform image and a dependent cut read. -/
theorem constructor_nonuniform_certified :
    quiver.Quiv.new carrier.vertices carrier.arrows = ok (.Ok carrier) ∧
    WordSubstitution.new substitution.words substitution.lengths = ok (.Ok substitution) ∧
    PathMap.new carrier carrier vertices substitution = ok (.Ok mapping) ∧
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (valid : StoredNerveValid input) (aligned : input.path.quiv = mapping.source)
      (output : {raw : Nerve Unit 4#usize 3#usize 4#usize 3#usize // NerveMappingWitness mapping input raw})
      (admitted : {raw : Nerve Unit 4#usize 3#usize 4#usize 3#usize //
        NerveWitness output.val.path output.val.cuts raw}),
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      certifyNerveMapping 3#usize ⟨mapping, mapping_valid⟩ carrier_valid input valid aligned true =
        ok (.Ok output) ∧
      output.val.path.quiv = carrier ∧ output.val.path.source = 0#usize ∧
      output.val.path.target = 3#usize ∧ output.val.path.length = 3#usize ∧
      storedPathWord output.val.path = [0#usize, 1#usize, 2#usize] ∧
      output.val.cuts.val = [0#usize, 2#usize, 2#usize, 3#usize] ∧
      certifyNerve output.val.path output.val.cuts = ok (.Ok admitted) ∧
      (nerveCutOffset admitted ⟨1, by decide⟩).val = 2 := by
  refine ⟨carrier_admitted, images_admitted, mapping_admitted, ?_⟩
  obtain ⟨input, valid, pathRun, inputRun, owner, source, target, length, meaningful, cuts⟩ := input_complete
  have aligned : input.path.quiv = mapping.source := owner
  have fits : expandedLength mapping.substitution (storedPathWord input.path) ≤ (3#usize).val := by
    rw [meaningful]
    simp [mapping, word, expandedLength, weight, substitution]
  obtain ⟨raw, returned, witness⟩ := map_nerve_complete 3#usize mapping mapping_valid carrier_valid
    input valid aligned fits
  have outLength : raw.path.length.val = expandedLength mapping.substitution (storedPathWord input.path) :=
    witness.mapping.length
  have outWord : storedPathWord raw.path = expandedWord mapping.substitution (storedPathWord input.path) :=
    witness.mapping.word
  let output : {raw : Nerve Unit 4#usize 3#usize 4#usize 3#usize // NerveMappingWitness mapping input raw} :=
    ⟨raw, witness⟩
  let admitted : {raw : Nerve Unit 4#usize 3#usize 4#usize 3#usize //
      NerveWitness output.val.path output.val.cuts raw} := ⟨raw, rfl, witness.valid.cuts⟩
  have exactCuts : raw.cuts = ⟨[0#usize, 2#usize, 2#usize, 3#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [witness.cuts i bound, meaningful, cuts]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [mapping, substitution, word, spineCuts, nerveCut, expandedLength, weight]
  refine ⟨input, valid, aligned, output, admitted, pathRun, inputRun,
    (certifyNerveMapping_success ⟨mapping, mapping_valid⟩ carrier_valid input valid aligned true output).mpr returned,
    witness.mapping.owner, ?_, ?_, ?_, ?_, congrArg Subtype.val exactCuts, ?_, ?_⟩
  · simpa [mapping, source, vertices, vertexImage] using witness.mapping.start
  · simpa [mapping, target, vertices, vertexImage] using witness.target
  · apply UScalar.eq_of_val_eq
    simpa [output, mapping, meaningful, word, expandedLength, weight, substitution] using outLength
  · simpa [output, mapping, meaningful, word, expandedWord, imageWord, substitution] using outWord
  · exact (certifyNerve_success output.val.path output.val.cuts admitted).mpr
      ((nerve_new_success_iff raw.path raw.cuts raw).mpr ⟨rfl, witness.valid.cuts⟩)
  · change (nerveCut raw.cuts 1).val = 2
    rw [exactCuts]
    rfl

/-- Erasing the sole occurrence gives an admitted zero-capacity repeated-cut nerve. -/
theorem erased_zero_capacity :
    ∃ (input : Nerve Unit 4#usize 3#usize 3#usize 1#usize) (_ : StoredNerveValid input)
      (output : Nerve Unit 4#usize 3#usize 3#usize 0#usize),
      path.Path.new 1#usize carrier 1#usize erasedWord = ok (.Ok input.path) ∧
      Nerve.new input.path erasedCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 0#usize mapping input true = ok (.Ok output) ∧
      StoredNerveValid output ∧ output.path.source = 2#usize ∧ output.path.target = 2#usize ∧
      output.path.length = 0#usize ∧ storedPathWord output.path = [] ∧
      output.cuts.val = [0#usize, 0#usize, 0#usize] := by
  obtain ⟨input, valid, pathRun, inputRun, owner, source, target, length, meaningful, cuts⟩ := erased_input_complete
  have fits : expandedLength mapping.substitution (storedPathWord input.path) ≤ (0#usize).val := by
    rw [meaningful]
    simp [mapping, erasedWord, expandedLength, weight, substitution]
  obtain ⟨output, returned, witness⟩ := map_nerve_complete 0#usize mapping mapping_valid carrier_valid
    input valid owner fits
  have outLength : output.path.length.val = expandedLength mapping.substitution (storedPathWord input.path) :=
    witness.mapping.length
  have outWord : storedPathWord output.path = expandedWord mapping.substitution (storedPathWord input.path) :=
    witness.mapping.word
  have exactCuts : output.cuts = ⟨[0#usize, 0#usize, 0#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [witness.cuts i bound, meaningful, cuts]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;>
      simp [mapping, substitution, erasedWord, erasedCuts, nerveCut, expandedLength, weight]
  refine ⟨input, valid, output, pathRun, inputRun, returned, witness.valid, ?_, ?_, ?_, ?_,
    congrArg Subtype.val exactCuts⟩
  · simpa [mapping, source, vertices, vertexImage] using witness.mapping.start
  · simpa [mapping, target, vertices, vertexImage] using witness.target
  · apply UScalar.eq_of_val_eq
    simpa [mapping, meaningful, erasedWord, expandedLength, weight, substitution] using outLength
  · simpa [mapping, meaningful, erasedWord, expandedWord, imageWord, substitution] using outWord

/-- The modeled rejected guard precedes even a zero-capacity aggregate check. -/
theorem rejected_guard_before_capacity :
    ∃ input : Nerve Unit 4#usize 3#usize 4#usize 3#usize,
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 0#usize mapping input false = ok (.Err (.Map .WrongQuiv)) := by
  obtain ⟨input, _, pathRun, inputRun, _⟩ := input_complete
  exact ⟨input, pathRun, inputRun, map_nerve_wrong_guard _ _ _⟩

/-- Capacity refusal and certificate erasure retain the full needed/capacity payload. -/
theorem aggregate_capacity_certificate :
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (valid : StoredNerveValid input) (aligned : input.path.quiv = mapping.source),
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 2#usize mapping input true =
        ok (.Err (.Expansion (.Capacity 3#usize 2#usize))) ∧
      chain (certifyNerveMapping 2#usize ⟨mapping, mapping_valid⟩ carrier_valid input valid aligned true)
        (fun output => ok (.Ok output.val)) = ok (.Err (.Expansion (.Capacity 3#usize 2#usize))) := by
  obtain ⟨input, valid, pathRun, inputRun, owner, _, _, _, meaningful, _⟩ := input_complete
  have needed : expandedLength mapping.substitution (storedPathWord input.path) = 3 := by
    rw [meaningful]
    simp [mapping, word, expandedLength, weight, substitution]
  obtain ⟨amount, amountValue, refused⟩ := map_nerve_capacity 2#usize mapping input valid owner
    (by rw [needed]; scalar_tac) (by rw [needed]; decide)
  have same : amount = 3#usize := UScalar.eq_of_val_eq (amountValue.trans needed)
  subst amount
  refine ⟨input, valid, owner, pathRun, inputRun, refused, ?_⟩
  rw [certifyNerveMapping_erases]
  exact refused

end Minerva.Verification.Potentia.MapNerveExamples

/-- info: 'Minerva.Verification.Potentia.MapNerveExamples.constructor_nonuniform_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveExamples.constructor_nonuniform_certified
/-- info: 'Minerva.Verification.Potentia.MapNerveExamples.erased_zero_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveExamples.erased_zero_capacity
/-- info: 'Minerva.Verification.Potentia.MapNerveExamples.rejected_guard_before_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveExamples.rejected_guard_before_capacity
/-- info: 'Minerva.Verification.Potentia.MapNerveExamples.aggregate_capacity_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveExamples.aggregate_capacity_certificate
