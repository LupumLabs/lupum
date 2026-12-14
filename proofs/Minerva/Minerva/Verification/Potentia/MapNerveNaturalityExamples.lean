import Minerva.Verification.Potentia.MapNerveNaturality
import Minerva.Verification.Potentia.MapCheckpoint

/-! Actual-route controls for trimming, repetition and independent capacities. -/
namespace Minerva.Verification.Potentia.MapNerveNaturalityExamples
open Aeneas Aeneas.Std Result potentia nerve word_substitution path_mapping
open MinervaOrder.Spine
open MinervaExtract.ResultModel.Dependent
open Minerva.Transition.CheckpointReplay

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

private def outer : affectus.simplex.SimplexMap 3#usize 4#usize :=
  ⟨⟨[1#usize, 2#usize, 3#usize], by decide⟩⟩
private def repeated : affectus.simplex.SimplexMap 5#usize 4#usize :=
  ⟨⟨[0#usize, 1#usize, 1#usize, 2#usize, 3#usize], by decide⟩⟩
private def erasedOuter : affectus.simplex.SimplexMap 2#usize 3#usize :=
  ⟨⟨[1#usize, 2#usize], by decide⟩⟩

private theorem outer_bounds : SimplexMapValid outer := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [outer, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [outer, simplexImage]
private theorem outer_admitted :
    affectus.simplex.SimplexMap.new 4#usize outer.images = ok (.Ok outer) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, outer_bounds⟩
private theorem outer_valid : SimplexMapValid outer :=
  ((simplex_new_success_iff _ _ _).mp outer_admitted).2

private theorem repeated_bounds : SimplexMapValid repeated := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [repeated, simplexImage]
  · intro i bound
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [repeated, simplexImage]
private theorem repeated_admitted :
    affectus.simplex.SimplexMap.new 4#usize repeated.images = ok (.Ok repeated) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, repeated_bounds⟩
private theorem repeated_valid : SimplexMapValid repeated :=
  ((simplex_new_success_iff _ _ _).mp repeated_admitted).2

private theorem erased_outer_bounds : SimplexMapValid erasedOuter := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i bound
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;> simp [erasedOuter, simplexImage]
  · intro i bound
    have : i = 0 := by simp at bound; omega
    rcases this with rfl
    simp [erasedOuter, simplexImage]
private theorem erased_outer_admitted :
    affectus.simplex.SimplexMap.new 3#usize erasedOuter.images = ok (.Ok erasedOuter) :=
  (simplex_new_success_iff _ _ _).mpr ⟨rfl, erased_outer_bounds⟩
private theorem erased_outer_valid : SimplexMapValid erasedOuter :=
  ((simplex_new_success_iff _ _ _).mp erased_outer_admitted).2

/-- Proper outer trimming subtracts the expanded beginning on both actual routes. -/
theorem outer_trim_naturality :
    affectus.simplex.SimplexMap.new 4#usize outer.images = ok (.Ok outer) ∧
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (mapped : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (selected left right : Nerve Unit 4#usize 3#usize 3#usize 3#usize),
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 3#usize mapping input true = ok (.Ok mapped) ∧
      Nerve.reindex input outer = ok selected ∧ Nerve.reindex mapped outer = ok left ∧
      PathMap.map_nerve_checked 3#usize mapping selected true = ok (.Ok right) ∧
      SameNerveObservation left right ∧ left.path.source = 2#usize ∧
      left.path.target = 3#usize ∧ left.path.length = 1#usize ∧
      storedPathWord left.path = [2#usize] ∧ left.cuts.val = [0#usize, 0#usize, 1#usize] := by
  refine ⟨outer_admitted, ?_⟩
  obtain ⟨input, valid, pathRun, inputRun, owner, _, target, _, meaningful, cuts⟩ := input_complete
  have fits : expandedLength mapping.substitution (storedPathWord input.path) ≤ (3#usize).val := by
    rw [meaningful]
    simp [mapping, word, expandedLength, weight, substitution]
  obtain ⟨mapped, selected, left, right, mappedRun, selectedRun, leftRun, rightRun, observation⟩ :=
    map_nerve_reindex_complete 3#usize mapping mapping_valid carrier_valid input valid owner outer outer_valid fits
  have mappedWitness := (map_nerve_success mapping mapping_valid carrier_valid input valid owner true mapped mappedRun).2
  have selectedWitness := nerve_reindex_success input valid outer outer_valid selected selectedRun
  have leftWitness := nerve_reindex_success mapped mappedWitness.valid outer outer_valid left leftRun
  have rightWitness := (map_nerve_success mapping mapping_valid carrier_valid selected selectedWitness.valid
    (selectedWitness.carrier.trans owner) true right rightRun).2
  have rightWord : storedPathWord right.path = expandedWord mapping.substitution (storedPathWord selected.path) :=
    rightWitness.mapping.word
  have selectedWord : storedPathWord selected.path = [1#usize, 2#usize] := by
    simpa [meaningful, cuts, word, outer, spineCuts, nerveSelectedCut, simplexImage, nerveCut] using selectedWitness.word
  have selectedSource : selected.path.source = 1#usize := by
    rw [selectedWitness.source]
    simp only [cuts, outer, spineCuts, nerveSelectedCut, simplexImage, nerveCut]
    simp only [pathObjectAt, owner, target, meaningful]
    rfl
  have selectedTarget : selected.path.target = 3#usize := by
    rw [selectedWitness.target]
    simp only [cuts, outer, spineCuts, nerveSelectedCut, simplexImage, nerveCut]
    simp only [pathObjectAt, owner, target, meaningful]
    rfl
  have exactCuts : left.cuts = ⟨[0#usize, 0#usize, 1#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [leftWitness.cuts i bound]
    change (nerveCut mapped.cuts (simplexImage outer.images i).val).val -
      (nerveCut mapped.cuts (simplexImage outer.images 0).val).val = _
    rw [mappedWitness.cuts _ (outer_valid.imageBound i bound), mappedWitness.cuts _ (by decide),
      meaningful, cuts]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;>
      simp [mapping, substitution, word, spineCuts, outer, simplexImage, nerveCut, expandedLength, weight]
  refine ⟨input, mapped, selected, left, right, pathRun, inputRun, mappedRun, selectedRun, leftRun, rightRun,
    observation, ?_, ?_, ?_, ?_, congrArg Subtype.val exactCuts⟩
  · rw [observation.source, rightWitness.mapping.start, selectedSource]
    rfl
  · rw [observation.target, rightWitness.target, selectedTarget]
    rfl
  · rw [observation.length]
    apply UScalar.eq_of_val_eq
    simpa [storedPathSlice, mapping, selectedWord, expandedLength, weight, substitution] using rightWitness.mapping.length
  · rw [observation.word]
    simpa [mapping, selectedWord, expandedWord, imageWord, substitution] using rightWord

/-- Repeated selections and erased images retain every repeated output cut. -/
theorem repeated_selection_naturality :
    affectus.simplex.SimplexMap.new 4#usize repeated.images = ok (.Ok repeated) ∧
    ∃ (input mapped : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (selected left right : Nerve Unit 4#usize 3#usize 5#usize 3#usize),
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 3#usize mapping input true = ok (.Ok mapped) ∧
      Nerve.reindex input repeated = ok selected ∧ Nerve.reindex mapped repeated = ok left ∧
      PathMap.map_nerve_checked 3#usize mapping selected true = ok (.Ok right) ∧
      SameNerveObservation left right ∧ storedPathWord left.path = [0#usize, 1#usize, 2#usize] ∧
      left.cuts.val = [0#usize, 2#usize, 2#usize, 2#usize, 3#usize] := by
  refine ⟨repeated_admitted, ?_⟩
  obtain ⟨input, valid, pathRun, inputRun, owner, _, _, _, meaningful, cuts⟩ := input_complete
  have fits : expandedLength mapping.substitution (storedPathWord input.path) ≤ (3#usize).val := by
    rw [meaningful]
    simp [mapping, word, expandedLength, weight, substitution]
  obtain ⟨mapped, selected, left, right, mappedRun, selectedRun, leftRun, rightRun, observation⟩ :=
    map_nerve_reindex_complete 3#usize mapping mapping_valid carrier_valid input valid owner repeated repeated_valid fits
  have mappedWitness := (map_nerve_success mapping mapping_valid carrier_valid input valid owner true mapped mappedRun).2
  have selectedWitness := nerve_reindex_success input valid repeated repeated_valid selected selectedRun
  have leftWitness := nerve_reindex_success mapped mappedWitness.valid repeated repeated_valid left leftRun
  have rightWitness := (map_nerve_success mapping mapping_valid carrier_valid selected selectedWitness.valid
    (selectedWitness.carrier.trans owner) true right rightRun).2
  have rightWord : storedPathWord right.path = expandedWord mapping.substitution (storedPathWord selected.path) :=
    rightWitness.mapping.word
  have selectedWord : storedPathWord selected.path = word.val := by
    simpa [meaningful, cuts, word, repeated, spineCuts, nerveSelectedCut, simplexImage, nerveCut] using selectedWitness.word
  have exactCuts : left.cuts = ⟨[0#usize, 2#usize, 2#usize, 2#usize, 3#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [leftWitness.cuts i bound]
    change (nerveCut mapped.cuts (simplexImage repeated.images i).val).val -
      (nerveCut mapped.cuts (simplexImage repeated.images 0).val).val = _
    rw [mappedWitness.cuts _ (repeated_valid.imageBound i bound), mappedWitness.cuts _ (by decide),
      meaningful, cuts]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at bound; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp [mapping, substitution, word, spineCuts, repeated, simplexImage, nerveCut, expandedLength, weight]
  refine ⟨input, mapped, selected, left, right, pathRun, inputRun, mappedRun, selectedRun, leftRun, rightRun,
    observation, ?_, congrArg Subtype.val exactCuts⟩
  rw [observation.word]
  simpa [mapping, selectedWord, word, expandedWord, imageWord, substitution] using rightWord

/-- Both actual routes remain admitted when an erased aggregate has zero capacity. -/
theorem zero_capacity_naturality :
    affectus.simplex.SimplexMap.new 3#usize erasedOuter.images = ok (.Ok erasedOuter) ∧
    ∃ (input : Nerve Unit 4#usize 3#usize 3#usize 1#usize)
      (mapped : Nerve Unit 4#usize 3#usize 3#usize 0#usize)
      (selected : Nerve Unit 4#usize 3#usize 2#usize 1#usize)
      (left right : Nerve Unit 4#usize 3#usize 2#usize 0#usize),
      path.Path.new 1#usize carrier 1#usize erasedWord = ok (.Ok input.path) ∧
      Nerve.new input.path erasedCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 0#usize mapping input true = ok (.Ok mapped) ∧
      Nerve.reindex input erasedOuter = ok selected ∧ Nerve.reindex mapped erasedOuter = ok left ∧
      PathMap.map_nerve_checked 0#usize mapping selected true = ok (.Ok right) ∧
      SameNerveObservation left right ∧ storedPathWord left.path = [] ∧
      left.cuts.val = [0#usize, 0#usize] := by
  refine ⟨erased_outer_admitted, ?_⟩
  obtain ⟨input, valid, pathRun, inputRun, owner, _, _, _, meaningful, cuts⟩ := erased_input_complete
  have fits : expandedLength mapping.substitution (storedPathWord input.path) ≤ (0#usize).val := by
    rw [meaningful]
    simp [mapping, erasedWord, expandedLength, weight, substitution]
  obtain ⟨mapped, selected, left, right, mappedRun, selectedRun, leftRun, rightRun, observation⟩ :=
    map_nerve_reindex_complete 0#usize mapping mapping_valid carrier_valid input valid owner erasedOuter erased_outer_valid fits
  have mappedWitness := (map_nerve_success mapping mapping_valid carrier_valid input valid owner true mapped mappedRun).2
  have selectedWitness := nerve_reindex_success input valid erasedOuter erased_outer_valid selected selectedRun
  have leftWitness := nerve_reindex_success mapped mappedWitness.valid erasedOuter erased_outer_valid left leftRun
  have rightWitness := (map_nerve_success mapping mapping_valid carrier_valid selected selectedWitness.valid
    (selectedWitness.carrier.trans owner) true right rightRun).2
  have rightWord : storedPathWord right.path = expandedWord mapping.substitution (storedPathWord selected.path) :=
    rightWitness.mapping.word
  have selectedWord : storedPathWord selected.path = [] := by
    simpa [meaningful, cuts, erasedWord, erasedOuter, erasedCuts, nerveSelectedCut, simplexImage, nerveCut] using selectedWitness.word
  have exactCuts : left.cuts = ⟨[0#usize, 0#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [leftWitness.cuts i bound]
    change (nerveCut mapped.cuts (simplexImage erasedOuter.images i).val).val -
      (nerveCut mapped.cuts (simplexImage erasedOuter.images 0).val).val = _
    rw [mappedWitness.cuts _ (erased_outer_valid.imageBound i bound), mappedWitness.cuts _ (by decide),
      meaningful, cuts]
    have : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases this with rfl | rfl <;>
      simp [mapping, substitution, erasedWord, erasedCuts, erasedOuter, simplexImage, nerveCut, expandedLength, weight]
  refine ⟨input, mapped, selected, left, right, pathRun, inputRun, mappedRun, selectedRun, leftRun, rightRun,
    observation, ?_, congrArg Subtype.val exactCuts⟩
  rw [observation.word]
  simpa [mapping, selectedWord, expandedWord] using rightWord

/-- A selected interval fits although the full aggregate has the exact capacity refusal. -/
theorem interval_fits_after_aggregate_refusal :
    ∃ (input : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (selected : Nerve Unit 4#usize 3#usize 3#usize 3#usize)
      (right : Nerve Unit 4#usize 3#usize 3#usize 1#usize),
      path.Path.new 3#usize carrier 0#usize word = ok (.Ok input.path) ∧
      Nerve.new input.path spineCuts = ok (.Ok input) ∧
      PathMap.map_nerve_checked 2#usize mapping input true =
        ok (.Err (.Expansion (.Capacity 3#usize 2#usize))) ∧
      Nerve.reindex input outer = ok selected ∧
      PathMap.map_nerve_checked 1#usize mapping selected true = ok (.Ok right) ∧
      StoredNerveValid right ∧ right.path.length = 1#usize ∧
      storedPathWord right.path = [2#usize] ∧ right.cuts.val = [0#usize, 0#usize, 1#usize] := by
  obtain ⟨input, valid, pathRun, inputRun, owner, _, _, _, meaningful, cuts⟩ := input_complete
  have needed : expandedLength mapping.substitution (storedPathWord input.path) = 3 := by
    rw [meaningful]
    simp [mapping, word, expandedLength, weight, substitution]
  obtain ⟨amount, amountValue, refused⟩ := map_nerve_capacity 2#usize mapping input valid owner
    (by rw [needed]; scalar_tac) (by rw [needed]; decide)
  have amountEq : amount = 3#usize := UScalar.eq_of_val_eq (amountValue.trans needed)
  subst amount
  obtain ⟨selected, selectedRun, selectedWitness⟩ := nerve_reindex_complete input valid outer outer_valid
  have selectedWord : storedPathWord selected.path = [1#usize, 2#usize] := by
    simpa [meaningful, cuts, word, outer, spineCuts, nerveSelectedCut, simplexImage, nerveCut] using selectedWitness.word
  have selectedCuts : selected.cuts = ⟨[0#usize, 1#usize, 2#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [selectedWitness.cuts i bound, cuts]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [spineCuts, outer, nerveSelectedCut, simplexImage, nerveCut]
  have fits : expandedLength mapping.substitution (storedPathWord selected.path) ≤ (1#usize).val := by
    rw [selectedWord]
    simp [mapping, substitution, expandedLength, weight]
  obtain ⟨right, rightRun, rightWitness⟩ := map_nerve_complete 1#usize mapping mapping_valid carrier_valid
    selected selectedWitness.valid (selectedWitness.carrier.trans owner) fits
  have rightWord : storedPathWord right.path = expandedWord mapping.substitution (storedPathWord selected.path) :=
    rightWitness.mapping.word
  have exactCuts : right.cuts = ⟨[0#usize, 0#usize, 1#usize], by decide⟩ := by
    apply cuts_exact
    intro i bound
    rw [rightWitness.cuts i bound, selectedWord, selectedCuts]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases this with rfl | rfl | rfl <;> simp [mapping, substitution, expandedLength, weight, nerveCut]
  refine ⟨input, selected, right, pathRun, inputRun, refused, selectedRun, rightRun,
    rightWitness.valid, ?_, ?_, congrArg Subtype.val exactCuts⟩
  · apply UScalar.eq_of_val_eq
    simpa [storedPathSlice, mapping, selectedWord, expandedLength, weight, substitution] using rightWitness.mapping.length
  · simpa [mapping, selectedWord, expandedWord, imageWord, substitution] using rightWord

private def checkpointStep (state : Bool) (arrow : Std.Usize) : Bool × Nat :=
  if arrow.val < 2 then (!state, if state then 2 else 1) else (state, 0)

/-- Both actual routes keep the same mapped observations. The two selections
on either side of the erased leg still have distinct inherited checkpoints. -/
theorem equal_mapped_cuts_separate_checkpoints :
    ∃ (input mapped : Nerve Unit 4#usize 3#usize 4#usize 3#usize)
      (selected left right : Nerve Unit 4#usize 3#usize 3#usize 3#usize),
      PathMap.map_nerve_checked 3#usize mapping input true = ok (.Ok mapped) ∧
      Nerve.reindex input outer = ok selected ∧ Nerve.reindex mapped outer = ok left ∧
      PathMap.map_nerve_checked 3#usize mapping selected true = ok (.Ok right) ∧
      SameNerveObservation left right ∧
      ExactCutLift mapping.substitution selected.path right.path 0 0 ∧
      ExactCutLift mapping.substitution selected.path right.path 1 0 ∧
      let inherited := (boundary checkpointStep false (storedPathWord input.path) 1).1
      boundary checkpointStep inherited (storedPathWord selected.path) 0 = (true, 0) ∧
      boundary checkpointStep inherited (storedPathWord selected.path) 1 = (false, 2) ∧
      ¬ ∃ read : Nat → Bool, ∀ i, i < (3#usize).val →
        read (nerveCut right.cuts i).val =
          (boundary checkpointStep inherited (storedPathWord selected.path) (nerveCut selected.cuts i).val).1 := by
  obtain ⟨input, valid, _, _, owner, _, _, _, rootWord, cuts⟩ := input_complete
  have fits : expandedLength mapping.substitution (storedPathWord input.path) ≤ (3#usize).val := by
    rw [rootWord]
    decide
  obtain ⟨mapped, selected, left, right, mapRun, trimRun, leftRun, rightRun, observes⟩ :=
    map_nerve_reindex_complete 3#usize mapping mapping_valid carrier_valid input valid owner outer outer_valid fits
  have trim := nerve_reindex_success input valid outer outer_valid selected trimRun
  have selectedWord : storedPathWord selected.path = [1#usize, 2#usize] := by
    simpa [rootWord, cuts, word, outer, spineCuts, nerveSelectedCut, simplexImage, nerveCut] using trim.word
  have localZero : (nerveCut selected.cuts 0).val = 0 := by
    rw [trim.cuts 0 (by decide), cuts]
    rfl
  have localOne : (nerveCut selected.cuts 1).val = 1 := by
    rw [trim.cuts 1 (by decide), cuts]
    rfl
  have first := map_nerve_reindexed_checkpoint mapping mapping_valid carrier_valid input valid owner
    outer outer_valid selected trimRun right true rightRun checkpointStep false 0 (by decide)
  have second := map_nerve_reindexed_checkpoint mapping mapping_valid carrier_valid input valid owner
    outer outer_valid selected trimRun right true rightRun checkpointStep false 1 (by decide)
  have firstLift := first.2
  have secondLift := second.2
  have readFirst := first.1
  have readSecond := second.1
  rw [localZero] at firstLift readFirst
  rw [localOne] at secondLift readSecond
  have targetZero := ((exactCutLift_iff mapping.substitution images_valid selected.path right.path
    firstLift.word _ _).mp firstLift).2
  have targetOne := ((exactCutLift_iff mapping.substitution images_valid selected.path right.path
    secondLift.word _ _).mp secondLift).2
  rw [selectedWord] at targetZero targetOne
  change (nerveCut right.cuts 0).val = 0 at targetZero
  change (nerveCut right.cuts 1).val = 0 at targetOne
  rw [targetZero] at firstLift
  rw [targetOne] at secondLift
  have start : (nerveSelectedCut input.cuts outer.images 0).val = 1 := by rw [cuts]; rfl
  have next : (nerveSelectedCut input.cuts outer.images 1).val = 2 := by rw [cuts]; rfl
  rw [start] at readFirst
  rw [start, next] at readSecond
  have firstValue :
      boundary checkpointStep (boundary checkpointStep false (storedPathWord input.path) 1).1
        (storedPathWord selected.path) 0 = (true, 0) := by
    rw [rootWord] at readFirst ⊢
    exact readFirst
  have secondValue :
      boundary checkpointStep (boundary checkpointStep false (storedPathWord input.path) 1).1
        (storedPathWord selected.path) 1 = (false, 2) := by
    rw [rootWord] at readSecond ⊢
    exact readSecond
  refine ⟨input, mapped, selected, left, right, mapRun, trimRun, leftRun, rightRun, observes,
    firstLift, secondLift, firstValue, secondValue, ?_⟩
  rintro ⟨read, agrees⟩
  have a := agrees 0 (by decide)
  have b := agrees 1 (by decide)
  rw [targetZero, localZero, firstValue] at a
  rw [targetOne, localOne, secondValue] at b
  cases a.symm.trans b

end Minerva.Verification.Potentia.MapNerveNaturalityExamples

/-- info: 'Minerva.Verification.Potentia.MapNerveNaturalityExamples.outer_trim_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveNaturalityExamples.outer_trim_naturality
/-- info: 'Minerva.Verification.Potentia.MapNerveNaturalityExamples.repeated_selection_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveNaturalityExamples.repeated_selection_naturality
/-- info: 'Minerva.Verification.Potentia.MapNerveNaturalityExamples.zero_capacity_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveNaturalityExamples.zero_capacity_naturality
/-- info: 'Minerva.Verification.Potentia.MapNerveNaturalityExamples.interval_fits_after_aggregate_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveNaturalityExamples.interval_fits_after_aggregate_refusal

/-- info: 'Minerva.Verification.Potentia.MapNerveNaturalityExamples.equal_mapped_cuts_separate_checkpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapNerveNaturalityExamples.equal_mapped_cuts_separate_checkpoints
