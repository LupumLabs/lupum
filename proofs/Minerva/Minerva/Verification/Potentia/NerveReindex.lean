import Minerva.Verification.Potentia.NerveAdmission
import Minerva.Verification.Potentia.PathSegment
import Minerva.Verification.Potentia.SimplexMap

/-! The generated nerve action trims the exact occurrence word and translates
every selected cut. Native owner identity remains a separate source boundary. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia nerve

/-- The nerve combines independent incidence and subdivision admission. -/
structure StoredNerveValid {T : Type} {V A POINTS CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) : Prop where
  path : StoredPathValid input.path
  quiver : QuiverValid input.path.quiv
  cuts : NerveCutsValid input.path.length input.cuts

/-- The stored offset selected by an actual vertex image. -/
def nerveSelectedCut {POINTS SOURCE : Std.Usize}
    (cuts : Array Std.Usize POINTS) (images : Array Std.Usize SOURCE) (i : Nat) : Std.Usize :=
  nerveCut cuts (simplexImage images i).val

private theorem reindex_cuts_loop_complete {POINTS SOURCE : Std.Usize}
    (cuts : Array Std.Usize POINTS) (images : Array Std.Usize SOURCE)
    (begin : Std.Usize) (selected : Array Std.Usize SOURCE) (position : Std.Usize)
    (imageBound : ∀ i, i < SOURCE.val → (simplexImage images i).val < POINTS.val)
    (lower : ∀ i, i < SOURCE.val → begin.val ≤ (nerveSelectedCut cuts images i).val)
    (retained : ∀ i, i < SOURCE.val → i < position.val →
      (nerveCut selected i).val = (nerveSelectedCut cuts images i).val - begin.val) :
    ∃ output, Nerve.reindex_cuts_loop cuts images begin selected position = ok output ∧
      ∀ i, i < SOURCE.val →
        (nerveCut output i).val = (nerveSelectedCut cuts images i).val - begin.val := by
  rw [Nerve.reindex_cuts_loop, loop.eq_1]
  simp only [Nerve.reindex_cuts_loop.body]
  by_cases before : position < SOURCE
  · have bound : position.val < SOURCE.val := by simpa using before
    have rawBound : position.val < images.val.length := by simpa using bound
    have middle := imageBound position.val bound
    obtain ⟨image, imageRun, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec images position (by simpa using bound))
    have imageEq := simplexImage_eq_getElem images position.val bound
    rw [imageEq] at middle
    have rawMiddle : images.val[position.val].val < cuts.val.length := by simpa using middle
    obtain ⟨cut, cutRun, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec cuts images.val[position.val] (by simpa using middle))
    have cutEq : nerveSelectedCut cuts images position.val = cuts.val[images.val[position.val].val] := by
      simp only [nerveSelectedCut, imageEq, nerveCut_eq cuts _ middle]
    have low := lower position.val bound
    rw [cutEq] at low
    obtain ⟨difference, differenceRun, differenceValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := cuts.val[images.val[position.val].val]) (y := begin) (by scalar_tac))
    have differenceVal : difference.val = cuts.val[images.val[position.val].val].val - begin.val :=
      differenceValue.1
    obtain ⟨updated, updateRun, updateValue⟩ := spec_imp_exists
      (Array.update_spec selected position difference (by simpa using bound))
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    have retained' : ∀ i, i < SOURCE.val → i < next.val →
        (nerveCut updated i).val = (nerveSelectedCut cuts images i).val - begin.val := by
      intro i within after
      rw [nerveCut_eq updated i within, updateValue]
      by_cases same : i = position.val
      · subst i
        simpa [List.getElem_set_self, cutEq] using differenceVal
      · simpa [List.getElem_set, same, Ne.symm same, nerveCut_eq selected i within] using
          retained i within (by omega)
    obtain ⟨output, run, exactCuts⟩ := reindex_cuts_loop_complete cuts images begin updated next
      imageBound lower retained'
    refine ⟨output, ?_, exactCuts⟩
    simp only [if_pos before, imageRun, cutRun, differenceRun, updateRun, increment, bind_tc_ok]
    exact run
  · refine ⟨selected, by simp [before], ?_⟩
    intro i within
    have after : SOURCE.val ≤ position.val := by simpa using before
    exact retained i within (by omega)
termination_by SOURCE.val - position.val
decreasing_by scalar_tac

/-- Production reindexing terminates and computes every translated cut. -/
theorem reindex_cuts_complete (T : Type) (V A CAP : Std.Usize) {POINTS SOURCE : Std.Usize}
    (cuts : Array Std.Usize POINTS) (images : Array Std.Usize SOURCE) (begin : Std.Usize)
    (imageBound : ∀ i, i < SOURCE.val → (simplexImage images i).val < POINTS.val)
    (lower : ∀ i, i < SOURCE.val → begin.val ≤ (nerveCut cuts (simplexImage images i).val).val) :
    ∃ output, Nerve.reindex_cuts T V A CAP cuts images begin = ok output ∧
      ∀ i, i < SOURCE.val → (nerveCut output i).val =
        (nerveCut cuts (simplexImage images i).val).val - begin.val := by
  exact reindex_cuts_loop_complete cuts images begin (Array.repeat SOURCE 0#usize) 0#usize
    imageBound lower (by simp)

/-- The actual output retains the carrier, selected occurrence interval, and all cuts. -/
structure NerveReindexWitness {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (map : affectus.simplex.SimplexMap SOURCE POINTS)
    (output : Nerve T V A SOURCE CAP) : Prop where
  carrier : output.path.quiv = input.path.quiv
  source : output.path.source = pathObjectAt input.path (nerveSelectedCut input.cuts map.images 0).val
  target : output.path.target =
    pathObjectAt input.path (nerveSelectedCut input.cuts map.images (SOURCE.val - 1)).val
  length : output.path.length.val =
    (nerveSelectedCut input.cuts map.images (SOURCE.val - 1)).val - (nerveSelectedCut input.cuts map.images 0).val
  word : storedPathWord output.path =
    ((storedPathWord input.path).drop (nerveSelectedCut input.cuts map.images 0).val).take
      ((nerveSelectedCut input.cuts map.images (SOURCE.val - 1)).val - (nerveSelectedCut input.cuts map.images 0).val)
  cuts : ∀ i, i < SOURCE.val → (nerveCut output.cuts i).val =
    (nerveSelectedCut input.cuts map.images i).val - (nerveSelectedCut input.cuts map.images 0).val
  valid : StoredNerveValid output

/-- Checked maps act totally on admitted nerves without increasing capacity. -/
theorem nerve_reindex_complete {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map) :
    ∃ output, Nerve.reindex input map = ok output ∧ NerveReindexWitness input map output := by
  have nonempty := mapValid.sourcePositive
  have lastBound : SOURCE.val - 1 < SOURCE.val := by omega
  let begin := nerveSelectedCut input.cuts map.images 0
  let end_ := nerveSelectedCut input.cuts map.images (SOURCE.val - 1)
  have orderedImages := simplexImage_monotone map mapValid (Nat.zero_le (SOURCE.val - 1)) lastBound
  have ordered : begin.val ≤ end_.val :=
    valid.cuts.monotone orderedImages (mapValid.imageBound _ lastBound)
  have endBound : end_.val ≤ input.path.length.val :=
    valid.cuts.bounded _ (mapValid.imageBound _ lastBound)
  have lower : ∀ i, i < SOURCE.val → begin.val ≤ (nerveSelectedCut input.cuts map.images i).val := by
    intro i bound
    exact valid.cuts.monotone (simplexImage_monotone map mapValid (Nat.zero_le i) bound)
      (mapValid.imageBound i bound)
  obtain ⟨segment, segmentRun, carrier, source, target, length, word, pathValid⟩ :=
    segment_stored_valid input.path valid.path valid.quiver begin end_ ordered endBound
  obtain ⟨cuts, cutsRun, cutsEq⟩ := reindex_cuts_complete T V A CAP input.cuts map.images begin
    mapValid.imageBound lower
  have firstArrayBound : 0 < map.images.val.length := by simpa using nonempty
  obtain ⟨firstImage, firstImageRun, rfl⟩ := spec_imp_exists
    (Array.index_usize_spec map.images 0#usize (by simpa using nonempty))
  have firstImageRun' : Array.index_usize map.images 0#usize = ok map.images.val[0] := by
    simpa using firstImageRun
  have firstBound := mapValid.imageBound 0 nonempty
  rw [simplexImage_eq_getElem map.images 0 nonempty] at firstBound
  have firstCutBound : map.images.val[0].val < input.cuts.val.length := by simpa using firstBound
  obtain ⟨firstCut, firstCutRun, rfl⟩ := spec_imp_exists
    (Array.index_usize_spec input.cuts map.images.val[0] (by simpa using firstBound))
  obtain ⟨last, lastRun, lastValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := SOURCE) (y := 1#usize) (by scalar_tac))
  have lastVal : last.val = SOURCE.val - 1 := lastValue.1
  have lastArrayBound : last.val < map.images.val.length := by simpa [lastVal] using lastBound
  obtain ⟨lastImage, lastImageRun, rfl⟩ := spec_imp_exists
    (Array.index_usize_spec map.images last (by simpa [lastVal] using lastBound))
  have lastImageBound := mapValid.imageBound last.val (by omega)
  rw [simplexImage_eq_getElem map.images last.val (by omega)] at lastImageBound
  have lastCutBound : map.images.val[last.val].val < input.cuts.val.length := by simpa using lastImageBound
  obtain ⟨lastCut, lastCutRun, rfl⟩ := spec_imp_exists
    (Array.index_usize_spec input.cuts map.images.val[last.val] (by simpa using lastImageBound))
  have beginEq : begin = input.cuts.val[map.images.val[0].val] := by
    simp only [begin, nerveSelectedCut, simplexImage_eq_getElem map.images 0 nonempty,
      nerveCut_eq input.cuts _ firstBound]
  have endEq : end_ = input.cuts.val[map.images.val[last.val].val] := by
    simp only [end_, nerveSelectedCut, ← lastVal, simplexImage_eq_getElem map.images last.val (by omega),
      nerveCut_eq input.cuts _ lastImageBound]
  let output : Nerve T V A SOURCE CAP := ⟨segment, cuts⟩
  have run : Nerve.reindex input map = ok output := by
    simp only [Nerve.reindex, affectus.simplex.SimplexMap.impl.images, bind_tc_ok,
      firstImageRun', firstCutRun, lastRun, lastImageRun, lastCutRun]
    rw [← beginEq, ← endEq, segmentRun]
    simp only [bind_tc_ok, cutsRun]
    rfl
  refine ⟨output, run, ⟨carrier, source, target, length, word, cutsEq, ?_⟩⟩
  refine ⟨pathValid, ?_, ⟨nonempty, ?_, ?_, ?_, ?_⟩⟩
  · rw [carrier]; exact valid.quiver
  · intro i bound
    have upper := valid.cuts.monotone
      (simplexImage_monotone map mapValid (by omega : i ≤ SOURCE.val - 1) lastBound)
      (mapValid.imageBound _ lastBound)
    rw [cutsEq i bound, length]
    exact Nat.sub_le_sub_right upper begin.val
  · intro i bound positive
    have step := valid.cuts.monotone
      (simplexImage_monotone map mapValid (by omega : i - 1 ≤ i) bound)
      (mapValid.imageBound i bound)
    rw [cutsEq (i - 1) (by omega), cutsEq i bound]
    exact Nat.sub_le_sub_right step begin.val
  · apply UScalar.eq_of_val_eq
    simpa [output, begin, nerveSelectedCut] using cutsEq 0 nonempty
  · apply UScalar.eq_of_val_eq
    simpa [output, length, begin, end_, nerveSelectedCut] using cutsEq (SOURCE.val - 1) lastBound

/-- Every actual successful action has the full reindexing witness. -/
theorem nerve_reindex_success {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map)
    (output : Nerve T V A SOURCE CAP) (returned : Nerve.reindex input map = ok output) :
    NerveReindexWitness input map output := by
  obtain ⟨actual, run, witness⟩ := nerve_reindex_complete input valid map mapValid
  have same : actual = output := by simpa [run] using returned
  simpa [same] using witness

/-- The selected occurrence interval never exceeds the input's total budget. -/
theorem nerve_reindex_nonincreasing {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map)
    (output : Nerve T V A SOURCE CAP) (returned : Nerve.reindex input map = ok output) :
    output.path.length.val ≤ input.path.length.val := by
  have witness := nerve_reindex_success input valid map mapValid output returned
  rw [witness.length]
  have nonempty := mapValid.sourcePositive
  have lastBound : SOURCE.val - 1 < SOURCE.val := by omega
  exact (Nat.sub_le _ _).trans (valid.cuts.bounded _ (mapValid.imageBound _ lastBound))

/-- Refine the complete returned nerve, preserving the generated outer channels. -/
def certifyNerveReindex {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map) :
    Result {output : Nerve T V A SOURCE CAP // NerveReindexWitness input map output} :=
  match run : Nerve.reindex input map with
  | .ok output => .ok ⟨output, nerve_reindex_success input valid map mapValid output run⟩
  | .fail error => .fail error
  | .div => .div

/-- Erasure recovers the entire actual action, including every stored field. -/
theorem certifyNerveReindex_erases {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map) :
    (do let output ← certifyNerveReindex input valid map mapValid; ok output.val) =
      Nerve.reindex input map := by
  unfold certifyNerveReindex
  split <;> simp_all

/-- The certificate describes the same value returned by production reindexing. -/
theorem certifyNerveReindex_success {T : Type} {V A POINTS SOURCE CAP : Std.Usize}
    (input : Nerve T V A POINTS CAP) (valid : StoredNerveValid input)
    (map : affectus.simplex.SimplexMap SOURCE POINTS) (mapValid : SimplexMapValid map)
    (output : {raw : Nerve T V A SOURCE CAP // NerveReindexWitness input map raw}) :
    certifyNerveReindex input valid map mapValid = ok output ↔
      Nerve.reindex input map = ok output.val := by
  unfold certifyNerveReindex
  split <;> simp_all [Subtype.ext_iff]

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.StoredNerveValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.StoredNerveValid

/-- info: 'Minerva.Verification.Potentia.nerveSelectedCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerveSelectedCut

/-- info: 'Minerva.Verification.Potentia.reindex_cuts_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.reindex_cuts_complete

/-- info: 'Minerva.Verification.Potentia.NerveReindexWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveReindexWitness

/-- info: 'Minerva.Verification.Potentia.nerve_reindex_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerve_reindex_complete

/-- info: 'Minerva.Verification.Potentia.nerve_reindex_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerve_reindex_success

/-- info: 'Minerva.Verification.Potentia.nerve_reindex_nonincreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerve_reindex_nonincreasing

/-- info: 'Minerva.Verification.Potentia.certifyNerveReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerveReindex

/-- info: 'Minerva.Verification.Potentia.certifyNerveReindex_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerveReindex_erases

/-- info: 'Minerva.Verification.Potentia.certifyNerveReindex_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerveReindex_success

/-- info: 'potentia.nerve.Nerve.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.nerve.Nerve.reindex
