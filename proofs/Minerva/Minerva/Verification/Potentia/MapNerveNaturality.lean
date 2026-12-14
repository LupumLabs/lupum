import Minerva.Verification.Potentia.MapNerve
import Minerva.Verification.Potentia.NerveAction

/-! Substitution commutes with actual admitted nerve reindexing returns.
The route domains retain their separate aggregate capacity obligations. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result potentia nerve word_substitution path_mapping

private theorem nerve_cuts_eq {POINTS : Std.Usize} (left right : Array Std.Usize POINTS)
    (entries : ∀ i, i < POINTS.val → (nerveCut left i).val = (nerveCut right i).val) :
    left = right := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i leftBound rightBound
    have within : i < POINTS.val := by simpa using leftBound
    apply UScalar.eq_of_val_eq
    simpa only [nerveCut_eq left i within, nerveCut_eq right i within] using entries i within

private theorem interval_prefix_length {A IMAGE : Std.Usize}
    (s : WordSubstitution A IMAGE) (word : List Std.Usize)
    {begin middle end_ : Nat} (lower : begin ≤ middle) (upper : middle ≤ end_) :
    expandedLength s (((word.drop begin).take (end_ - begin)).take (middle - begin)) =
      expandedLength s (word.take middle) - expandedLength s (word.take begin) := by
  rw [List.take_take, Nat.min_eq_left (Nat.sub_le_sub_right upper begin)]
  exact expandedLength_subword s word lower

private theorem mapping_reindex_observation {T U : Type}
    {V A W B IMAGE POINTS SOURCE INPUT LEFT RIGHT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (input : Nerve T V A POINTS INPUT) (inputValid : StoredNerveValid input)
    (aligned : input.path.quiv = map.source)
    (simplex : affectus.simplex.SimplexMap SOURCE POINTS) (simplexValid : SimplexMapValid simplex)
    (mapped : Nerve U W B POINTS LEFT) (mappedWitness : NerveMappingWitness map input mapped)
    (selected : Nerve T V A SOURCE INPUT) (selectedWitness : NerveReindexWitness input simplex selected)
    (left : Nerve U W B SOURCE LEFT) (leftWitness : NerveReindexWitness mapped simplex left)
    (right : Nerve U W B SOURCE RIGHT) (rightWitness : NerveMappingWitness map selected right) :
    SameNerveObservation left right := by
  have firstBound : 0 < SOURCE.val := simplexValid.sourcePositive
  have lastBound : SOURCE.val - 1 < SOURCE.val := by omega
  have mappedCut : ∀ i, i < SOURCE.val →
      (nerveSelectedCut mapped.cuts simplex.images i).val =
        expandedLength map.substitution
          ((storedPathWord input.path).take (nerveSelectedCut input.cuts simplex.images i).val) := by
    intro i bound
    exact mappedWitness.cuts _ (simplexValid.imageBound i bound)
  have ordered : (nerveSelectedCut input.cuts simplex.images 0).val ≤
      (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val :=
    inputValid.cuts.monotone
      (simplexImage_monotone simplex simplexValid (Nat.zero_le _) lastBound)
      (simplexValid.imageBound _ lastBound)
  have firstCutBound : (nerveSelectedCut input.cuts simplex.images 0).val ≤ input.path.length.val :=
    inputValid.cuts.bounded _ (simplexValid.imageBound 0 firstBound)
  have lastCutBound : (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val ≤
      input.path.length.val := inputValid.cuts.bounded _ (simplexValid.imageBound _ lastBound)
  have mappedWord : storedPathWord mapped.path =
      expandedWord map.substitution (storedPathWord input.path) := mappedWitness.mapping.word
  have rightWord : storedPathWord right.path =
      expandedWord map.substitution (storedPathWord selected.path) := rightWitness.mapping.word
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact leftWitness.carrier.trans (mappedWitness.mapping.owner.trans rightWitness.mapping.owner.symm)
  · calc
      left.path.source = pathObjectAt mapped.path
          (expandedLength map.substitution
            ((storedPathWord input.path).take (nerveSelectedCut input.cuts simplex.images 0).val)) := by
        rw [leftWitness.source, mappedCut 0 firstBound]
      _ = vertexImage map.vertices (pathObjectAt input.path
          (nerveSelectedCut input.cuts simplex.images 0).val) :=
        NerveMappingWitness.objectAt map mapValid input inputValid aligned mapped mappedWitness _ firstCutBound
      _ = right.path.source := by rw [rightWitness.mapping.start, selectedWitness.source]
  · calc
      left.path.target = pathObjectAt mapped.path
          (expandedLength map.substitution ((storedPathWord input.path).take
            (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val)) := by
        rw [leftWitness.target, mappedCut _ lastBound]
      _ = vertexImage map.vertices (pathObjectAt input.path
          (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val) :=
        NerveMappingWitness.objectAt map mapValid input inputValid aligned mapped mappedWitness _ lastCutBound
      _ = right.path.target := by rw [rightWitness.target, selectedWitness.target]
  · apply UScalar.eq_of_val_eq
    rw [leftWitness.length, mappedCut _ lastBound, mappedCut 0 firstBound,
      rightWitness.mapping.length]
    change _ = expandedLength map.substitution (storedPathWord selected.path)
    rw [selectedWitness.word]
    exact (expandedLength_subword map.substitution (storedPathWord input.path) ordered).symm
  · rw [leftWitness.word, mappedWord, mappedCut _ lastBound, mappedCut 0 firstBound,
      rightWord, selectedWitness.word]
    exact (expandedWord_subword map.substitution mapValid.imagesValid
      (storedPathWord input.path) ordered).symm
  · apply nerve_cuts_eq
    intro i bound
    have lower : (nerveSelectedCut input.cuts simplex.images 0).val ≤
        (nerveSelectedCut input.cuts simplex.images i).val :=
      inputValid.cuts.monotone
        (simplexImage_monotone simplex simplexValid (Nat.zero_le i) bound)
        (simplexValid.imageBound i bound)
    have upper : (nerveSelectedCut input.cuts simplex.images i).val ≤
        (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val :=
      inputValid.cuts.monotone
        (simplexImage_monotone simplex simplexValid (by omega) lastBound)
        (simplexValid.imageBound _ lastBound)
    rw [leftWitness.cuts i bound, mappedCut i bound, mappedCut 0 firstBound,
      rightWitness.cuts i bound]
    rw [selectedWitness.cuts i bound, selectedWitness.word]
    exact (interval_prefix_length map.substitution (storedPathWord input.path) lower upper).symm

/-- Four actual successful returns agree on every meaningful stored nerve field. -/
theorem map_nerve_reindex_observation {T U : Type}
    {V A W B IMAGE POINTS SOURCE INPUT LEFT RIGHT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (targetValid : QuiverValid map.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.source)
    (simplex : affectus.simplex.SimplexMap SOURCE POINTS) (simplexValid : SimplexMapValid simplex)
    (mapped : Nerve U W B POINTS LEFT)
    (mappedRun : PathMap.map_nerve_checked LEFT map input true = ok (.Ok mapped))
    (selected : Nerve T V A SOURCE INPUT) (selectedRun : Nerve.reindex input simplex = ok selected)
    (left : Nerve U W B SOURCE LEFT) (leftRun : Nerve.reindex mapped simplex = ok left)
    (right : Nerve U W B SOURCE RIGHT)
    (rightRun : PathMap.map_nerve_checked RIGHT map selected true = ok (.Ok right)) :
    SameNerveObservation left right := by
  have mappedWitness := (map_nerve_success map mapValid targetValid input inputValid aligned
    true mapped mappedRun).2
  have selectedWitness := nerve_reindex_success input inputValid simplex simplexValid selected selectedRun
  have leftWitness := nerve_reindex_success mapped mappedWitness.valid simplex simplexValid left leftRun
  have selectedAligned := selectedWitness.carrier.trans aligned
  have rightWitness := (map_nerve_success map mapValid targetValid selected selectedWitness.valid
    selectedAligned true right rightRun).2
  exact mapping_reindex_observation map mapValid input inputValid aligned simplex simplexValid
    mapped mappedWitness selected selectedWitness left leftWitness right rightWitness

/-- Aggregate fitting supplies both admitted routes; trimming needs no larger capacity. -/
theorem map_nerve_reindex_complete {T U : Type}
    {V A W B IMAGE POINTS SOURCE INPUT : Std.Usize} (OUTPUT : Std.Usize)
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (targetValid : QuiverValid map.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.source)
    (simplex : affectus.simplex.SimplexMap SOURCE POINTS) (simplexValid : SimplexMapValid simplex)
    (fits : expandedLength map.substitution (storedPathWord input.path) ≤ OUTPUT.val) :
    ∃ (mapped : Nerve U W B POINTS OUTPUT) (selected : Nerve T V A SOURCE INPUT)
      (left right : Nerve U W B SOURCE OUTPUT),
      PathMap.map_nerve_checked OUTPUT map input true = ok (.Ok mapped) ∧
      Nerve.reindex input simplex = ok selected ∧ Nerve.reindex mapped simplex = ok left ∧
      PathMap.map_nerve_checked OUTPUT map selected true = ok (.Ok right) ∧ SameNerveObservation left right := by
  obtain ⟨mapped, mappedRun, mappedWitness⟩ := map_nerve_complete OUTPUT map mapValid targetValid
    input inputValid aligned fits
  obtain ⟨selected, selectedRun, selectedWitness⟩ := nerve_reindex_complete input inputValid simplex simplexValid
  obtain ⟨left, leftRun, _⟩ := nerve_reindex_complete mapped mappedWitness.valid simplex simplexValid
  have lastBound : SOURCE.val - 1 < SOURCE.val := by have := simplexValid.sourcePositive; omega
  have ordered : (nerveSelectedCut input.cuts simplex.images 0).val ≤
      (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val :=
    inputValid.cuts.monotone
      (simplexImage_monotone simplex simplexValid (Nat.zero_le _) lastBound)
      (simplexValid.imageBound _ lastBound)
  have endBound : (nerveSelectedCut input.cuts simplex.images (SOURCE.val - 1)).val ≤ input.path.length.val :=
    inputValid.cuts.bounded _ (simplexValid.imageBound _ lastBound)
  have selectedFits : expandedLength map.substitution (storedPathWord selected.path) ≤ OUTPUT.val := by
    rw [selectedWitness.word, expandedLength_subword map.substitution (storedPathWord input.path) ordered]
    have monotone := expandedLength_take_mono map.substitution (storedPathWord input.path) endBound
    have fullTake : (storedPathWord input.path).take input.path.length.val = storedPathWord input.path := by
      rw [← storedPathWord_length input.path inputValid.path]
      exact List.take_length
    rw [fullTake] at monotone
    exact (Nat.sub_le _ _).trans (monotone.trans fits)
  obtain ⟨right, rightRun, _⟩ := map_nerve_complete OUTPUT map mapValid targetValid selected
    selectedWitness.valid (selectedWitness.carrier.trans aligned) selectedFits
  exact ⟨mapped, selected, left, right, mappedRun, selectedRun, leftRun, rightRun,
    map_nerve_reindex_observation map mapValid targetValid input inputValid aligned simplex simplexValid
      mapped mappedRun selected selectedRun left leftRun right rightRun⟩

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.map_nerve_reindex_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_reindex_observation
/-- info: 'Minerva.Verification.Potentia.map_nerve_reindex_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_reindex_complete
