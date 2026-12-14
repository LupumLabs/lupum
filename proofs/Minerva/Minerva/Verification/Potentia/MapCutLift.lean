import Minerva.Verification.Potentia.MapComposition
import Minerva.Verification.Potentia.MapNerve
import Minerva.Verification.Potentia.NerveAction

/-! Exact selected cuts on complete generated paths. Staged agreement uses a
single returned intermediate nerve and keeps both stage admissions. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result potentia nerve path_mapping word_substitution

/-- A chosen pair of boundaries in the actual stored words, with the exact
image of the whole source word and the exact image of its selected prefix.
Mapping evidence supplies incidence and carrier alignment. -/
structure ExactCutLift {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (substitution : WordSubstitution A IMAGE) (input : path.Path T V A INPUT)
    (output : path.Path U W B OUTPUT) (sourceCut targetCut : Nat) : Prop where
  sourceBound : sourceCut ≤ (storedPathWord input).length
  targetBound : targetCut ≤ (storedPathWord output).length
  word : storedPathWord output = expandedWord substitution (storedPathWord input)
  prefixWord : expandedWord substitution ((storedPathWord input).take sourceCut) =
    (storedPathWord output).take targetCut

/-- On a fixed complete image, the prefix sum characterizes every exact lift of
a selected offset, including the case of an empty fibre. -/
theorem exactCutLift_iff {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (substitution : WordSubstitution A IMAGE) (images : ImagesValid substitution)
    (input : path.Path T V A INPUT) (output : path.Path U W B OUTPUT)
    (word : storedPathWord output = expandedWord substitution (storedPathWord input))
    (sourceCut targetCut : Nat) :
    ExactCutLift substitution input output sourceCut targetCut ↔
      sourceCut ≤ (storedPathWord input).length ∧
        targetCut = expandedLength substitution ((storedPathWord input).take sourceCut) := by
  constructor
  · intro lift
    refine ⟨lift.sourceBound, ?_⟩
    rw [← expandedWord_length substitution images, lift.prefixWord, List.length_take,
      Nat.min_eq_left lift.targetBound]
  · rintro ⟨sourceBound, rfl⟩
    have prefixWord := expandedWord_take substitution images (storedPathWord input) sourceCut
    rw [← word] at prefixWord
    refine ⟨sourceBound, ?_, word, prefixWord⟩
    rw [← expandedWord_length substitution images, prefixWord]
    exact List.length_take_le' _ _

/-- Transport a read-only qualification along the exact selected prefix. The
qualification family may also close over the selected positions and paths. -/
def ExactCutLift.transport {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    {substitution : WordSubstitution A IMAGE} {input : path.Path T V A INPUT}
    {output : path.Path U W B OUTPUT} {sourceCut targetCut : Nat}
    (lift : ExactCutLift substitution input output sourceCut targetCut)
    (Qualified : List Std.Usize → Sort u)
    (qualification : Qualified (expandedWord substitution ((storedPathWord input).take sourceCut))) :
    Qualified ((storedPathWord output).take targetCut) :=
  lift.prefixWord ▸ qualification

/-- The two exact boundaries compose using the very same path and offset on
both sides of the intermediate cut. -/
theorem ExactCutLift.compose {T U X : Type}
    {V A W B IMAGE Z C NEXT COMPOSED INPUT MIDDLE OUTPUT : Std.Usize}
    {first : WordSubstitution A IMAGE} {next : WordSubstitution B NEXT}
    {composed : WordSubstitution A COMPOSED}
    (composition : CompositionWitness first next composed)
    {input : path.Path T V A INPUT} {middle : path.Path U W B MIDDLE}
    {output : path.Path X Z C OUTPUT} (sourceValid : WordValid A (storedPathWord input))
    {c b d : Nat} (firstLift : ExactCutLift first input middle c b)
    (nextLift : ExactCutLift next middle output b d) :
    ExactCutLift composed input output c d := by
  refine ⟨firstLift.sourceBound, nextLift.targetBound, ?_, ?_⟩
  · rw [nextLift.word, firstLift.word,
      composition_expandedWord first next composed composition _ sourceValid]
  · have prefixValid : WordValid A ((storedPathWord input).take c) :=
      fun arrow member => sourceValid arrow (List.mem_of_mem_take member)
    rw [composition_expandedWord first next composed composition _ prefixValid,
      firstLift.prefixWord, nextLift.prefixWord]

/-- For a selected composite cut, the retained first image word determines a
unique intermediate offset. Both lift equations use that same word. -/
theorem exactCutLift_comp_iff {T U X : Type}
    {V A W B IMAGE Z C NEXT COMPOSED INPUT MIDDLE OUTPUT : Std.Usize}
    {first : WordSubstitution A IMAGE} {next : WordSubstitution B NEXT}
    {composed : WordSubstitution A COMPOSED} (composition : CompositionWitness first next composed)
    {input : path.Path T V A INPUT} {middle : path.Path U W B MIDDLE}
    {output : path.Path X Z C OUTPUT} (sourceValid : WordValid A (storedPathWord input))
    (firstImages : ImagesValid first)
    (middleWord : storedPathWord middle = expandedWord first (storedPathWord input))
    (outputWord : storedPathWord output = expandedWord next (storedPathWord middle))
    (c d : Nat) :
    ExactCutLift composed input output c d ↔ ∃! b : Nat,
      ExactCutLift first input middle c b ∧ ExactCutLift next middle output b d := by
  constructor
  · intro lift
    let b := expandedLength first ((storedPathWord input).take c)
    let characterize := exactCutLift_iff first firstImages input middle middleWord
    have firstLift : ExactCutLift first input middle c b :=
      (characterize c b).mpr ⟨lift.sourceBound, rfl⟩
    have prefixValid : WordValid A ((storedPathWord input).take c) :=
      fun arrow member => sourceValid arrow (List.mem_of_mem_take member)
    have secondLift : ExactCutLift next middle output b d := by
      refine ⟨firstLift.targetBound, lift.targetBound, outputWord, ?_⟩
      rw [← firstLift.prefixWord,
        ← composition_expandedWord first next composed composition _ prefixValid]
      exact lift.prefixWord
    exact ⟨b, ⟨firstLift, secondLift⟩,
      fun other evidence => ((characterize c other).mp evidence.1).2⟩
  · rintro ⟨_, ⟨firstLift, nextLift⟩, _⟩
    exact firstLift.compose composition sourceValid nextLift

/-- Each stored output cut names the exact prefix from the source entry at the
same tuple index. Erasure can repeat an output offset without changing that index. -/
theorem NerveMappingWitness.selectedCutLift {T U : Type}
    {V A W B IMAGE POINTS INPUT OUTPUT : Std.Usize}
    {map : PathMap T U V A W B IMAGE} (mapValid : PathMapWitness map)
    {input : Nerve T V A POINTS INPUT} (inputValid : StoredNerveValid input)
    {output : Nerve U W B POINTS OUTPUT} (mapping : NerveMappingWitness map input output)
    (i : Nat) (bound : i < POINTS.val) :
    ExactCutLift map.substitution input.path output.path
      (nerveCut input.cuts i).val (nerveCut output.cuts i).val := by
  apply (exactCutLift_iff map.substitution mapValid.imagesValid input.path output.path
    mapping.mapping.word _ _).mpr
  rw [storedPathWord_length input.path inputValid.path]
  exact ⟨inputValid.cuts.bounded i bound, mapping.cuts i bound⟩

/-- Successful staged mapping admits the fused route at the same final capacity.
The exact final word and cut tuple agree, and the selected lifts retain each
stage's prefix on the actual intermediate. -/
theorem map_nerve_staged_cut_lifts {T U X : Type}
    {V A W B IMAGE Z C NEXT COMPOSED POINTS INPUT MIDDLE OUTPUT : Std.Usize}
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next)
    (middleValid : QuiverValid first.target) (outputValid : QuiverValid next.target)
    (sameCarrier : first.target = next.source)
    (composed : PathMap T X V A Z C COMPOSED) (compositionGuard : Bool)
    (compositionRun : PathMap.then_checked COMPOSED first next compositionGuard = ok (.Ok composed))
    (input : Nerve T V A POINTS INPUT) (inputValid : StoredNerveValid input)
    (aligned : input.path.quiv = first.source)
    (middle : Nerve U W B POINTS MIDDLE) (firstGuard : Bool)
    (firstRun : PathMap.map_nerve_checked MIDDLE first input firstGuard = ok (.Ok middle))
    (output : Nerve X Z C POINTS OUTPUT) (nextGuard : Bool)
    (nextRun : PathMap.map_nerve_checked OUTPUT next middle nextGuard = ok (.Ok output)) :
    ∃ direct : Nerve X Z C POINTS OUTPUT,
      PathMap.map_nerve_checked OUTPUT composed input true = ok (.Ok direct) ∧
      SameNerveObservation output direct ∧
      ∀ i, i < POINTS.val →
        ExactCutLift first.substitution input.path middle.path
          (nerveCut input.cuts i).val (nerveCut middle.cuts i).val ∧
        ExactCutLift next.substitution middle.path output.path
          (nerveCut middle.cuts i).val (nerveCut output.cuts i).val ∧
        ExactCutLift composed.substitution input.path direct.path
          (nerveCut input.cuts i).val (nerveCut direct.cuts i).val := by
  have composition := (then_checked_success first next firstValid nextValid compositionGuard
    composed compositionRun).2.2
  have mappedFirst := (map_nerve_success first firstValid middleValid input inputValid aligned
    firstGuard middle firstRun).2
  have mappedNext := (map_nerve_success next nextValid outputValid middle mappedFirst.valid
    (mappedFirst.mapping.owner.trans sameCarrier) nextGuard output nextRun).2
  have sourceWordValid := incidence_path_word_valid input.path.quiv inputValid.path.connected
  have middleWord : storedPathWord middle.path =
      expandedWord first.substitution (storedPathWord input.path) := mappedFirst.mapping.word
  have finalWord : storedPathWord output.path =
      expandedWord composed.substitution (storedPathWord input.path) := by
    rw [composition_expandedWord first.substitution next.substitution composed.substitution
      composition.substitution _ sourceWordValid, ← middleWord]
    exact mappedNext.mapping.word
  have finalLength : output.path.length.val =
      expandedLength composed.substitution (storedPathWord input.path) := by
    rw [← expandedWord_length composed.substitution composition.valid.imagesValid,
      ← finalWord, storedPathWord_length output.path mappedNext.valid.path]
  obtain ⟨direct, directRun, mappedDirect⟩ := map_nerve_complete OUTPUT composed composition.valid
    (composition.target ▸ outputValid) input inputValid (aligned.trans composition.source.symm)
    (finalLength ▸ mappedNext.mapping.bounded)
  have selectedFirst := mappedFirst.selectedCutLift firstValid inputValid
  have selectedNext := mappedNext.selectedCutLift nextValid mappedFirst.valid
  have selectedDirect := mappedDirect.selectedCutLift composition.valid inputValid
  refine ⟨direct, directRun, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun i bound => ⟨selectedFirst i bound, selectedNext i bound, selectedDirect i bound⟩⟩
  · exact mappedNext.mapping.owner.trans (mappedDirect.mapping.owner.trans composition.target).symm
  · rw [mappedNext.mapping.start, mappedFirst.mapping.start, mappedDirect.mapping.start,
      composition.vertices, composedVertices_image first.vertices next.vertices _ inputValid.path.sourceBound]
  · have bound := incidence_path_target_bound input.path.quiv inputValid.quiver
      inputValid.path.connected inputValid.path.sourceBound
    rw [mappedNext.target, mappedFirst.target, mappedDirect.target, composition.vertices,
      composedVertices_image first.vertices next.vertices _ bound]
  · exact UScalar.eq_of_val_eq (finalLength.trans mappedDirect.mapping.length.symm)
  · exact finalWord.trans mappedDirect.mapping.word.symm
  · apply Subtype.ext
    apply List.ext_getElem
    · simp
    · intro i leftBound rightBound
      have within : i < POINTS.val := by simpa using leftBound
      have staged := (selectedFirst i within).compose composition.substitution sourceWordValid
        (selectedNext i within)
      have cut := (exactCutLift_iff composed.substitution composition.valid.imagesValid input.path
        output.path finalWord _ _).mp staged
      apply UScalar.eq_of_val_eq
      simpa only [nerveCut_eq output.cuts i within, nerveCut_eq direct.cuts i within] using
        cut.2.trans (mappedDirect.cuts i within).symm

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.ExactCutLift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.ExactCutLift
/-- info: 'Minerva.Verification.Potentia.exactCutLift_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.exactCutLift_iff
/-- info: 'Minerva.Verification.Potentia.ExactCutLift.transport' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.ExactCutLift.transport
/-- info: 'Minerva.Verification.Potentia.ExactCutLift.compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.ExactCutLift.compose
/-- info: 'Minerva.Verification.Potentia.exactCutLift_comp_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.exactCutLift_comp_iff
/-- info: 'Minerva.Verification.Potentia.NerveMappingWitness.selectedCutLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveMappingWitness.selectedCutLift
/-- info: 'Minerva.Verification.Potentia.map_nerve_staged_cut_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_staged_cut_lifts
