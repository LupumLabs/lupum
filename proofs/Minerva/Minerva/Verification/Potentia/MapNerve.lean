import Minerva.Verification.Potentia.Mapping
import Minerva.Verification.Potentia.NerveReindex

/-! Returned aggregate substitution and every prefix cut. Native owner
comparison and snapshot correspondence remain separate source obligations. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia nerve word_substitution path_mapping
open MinervaOrder.Spine

/-- A finite slice of exactly the meaningful stored occurrence prefix. -/
def storedPathSlice {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) : Slice Std.Usize :=
  ⟨storedPathWord path, by
    have size := List.length_take_le' path.length.val path.word.val
    have storage := path.word.property
    dsimp [storedPathWord]
    scalar_tac⟩

/-- Admitted stored words expose this exact slice through the generated accessor. -/
theorem storedPathSlice_complete {T : Type} {V A CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (valid : StoredPathValid path) :
    potentia.path.Path.arrow_indices path = ok (storedPathSlice path) := by
  unfold potentia.path.Path.arrow_indices
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp [Array.to_slice, List.slice, storedPathSlice, storedPathWord, valid.lengthBound]

private theorem incidence_endpoint_unique
    {incidences : List quiver.Incidence} {word : List Std.Usize}
    {source one two : Std.Usize}
    (first : (incidenceSystem incidences).Path word source one)
    (second : (incidenceSystem incidences).Path word source two) : one = two := by
  induction first generalizing two with
  | nil source =>
      cases second
      rfl
  | @cons arrow source middle one word step tail ih =>
      cases second with
      | @cons _ _ other _ _ otherStep otherTail =>
          obtain ⟨_, _, oneTarget⟩ := step
          obtain ⟨_, _, twoTarget⟩ := otherStep
          have same : middle = other := oneTarget.symm.trans twoTarget
          apply ih
          rw [← same] at otherTail
          exact otherTail

/-- The mapped prefix ends at the mapped actual source occurrence object. -/
theorem mapped_pathObjectAt {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (input : potentia.path.Path T V A INPUT) (inputValid : StoredPathValid input)
    (aligned : input.quiv = map.source)
    (output : potentia.path.Path U W B OUTPUT) (outputValid : StoredPathValid output)
    (owner : output.quiv = map.target)
    (start : output.source = vertexImage map.vertices input.source)
    (word : storedPathWord output = expandedWord map.substitution (storedPathWord input))
    (position : Nat) (bound : position ≤ input.length.val) :
    pathObjectAt output (expandedLength map.substitution ((storedPathWord input).take position)) =
      vertexImage map.vertices (pathObjectAt input position) := by
  have connectedPrefix := (pathObjectAt_split input inputValid position bound).1
  rw [aligned] at connectedPrefix
  have mapped := mapped_incidence_path map mapValid connectedPrefix
  have lengthBound : expandedLength map.substitution ((storedPathWord input).take position) ≤
      output.length.val := by
    have monotone := expandedLength_take_mono map.substitution (storedPathWord input)
      (begin := position) (end_ := input.length.val) bound
    have fullTake : (storedPathWord input).take input.length.val = storedPathWord input := by
      rw [← storedPathWord_length input inputValid]
      exact List.take_length
    rw [fullTake] at monotone
    have outputLength := storedPathWord_length output outputValid
    rw [word, expandedWord_length map.substitution mapValid.imagesValid] at outputLength
    omega
  have actual := (pathObjectAt_split output outputValid _ lengthBound).1
  rw [owner, start, word, ← expandedWord_take map.substitution mapValid.imagesValid] at actual
  exact incidence_endpoint_unique actual mapped

/-- Evidence retains the actual aggregate path, every cut and output admission. -/
structure NerveMappingWitness {T U : Type} {V A W B IMAGE POINTS INPUT OUTPUT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (input : Nerve T V A POINTS INPUT)
    (output : Nerve U W B POINTS OUTPUT) : Prop where
  mapping : MappingWitness INPUT map input.path.source (storedPathSlice input.path) output.path
  target : output.path.target = vertexImage map.vertices input.path.target
  cuts : ∀ i, i < POINTS.val → (nerveCut output.cuts i).val =
    expandedLength map.substitution ((storedPathWord input.path).take (nerveCut input.cuts i).val)
  valid : StoredNerveValid output

/-- A returned mapping witness identifies the mapped actual occurrence object. -/
theorem NerveMappingWitness.objectAt {T U : Type}
    {V A W B IMAGE POINTS INPUT OUTPUT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (input : Nerve T V A POINTS INPUT) (inputValid : StoredNerveValid input)
    (aligned : input.path.quiv = map.source) (output : Nerve U W B POINTS OUTPUT)
    (witness : NerveMappingWitness map input output)
    (position : Nat) (bound : position ≤ input.path.length.val) :
    pathObjectAt output.path
        (expandedLength map.substitution ((storedPathWord input.path).take position)) =
      vertexImage map.vertices (pathObjectAt input.path position) :=
  mapped_pathObjectAt map mapValid input.path inputValid.path aligned output.path
    witness.valid.path witness.mapping.owner witness.mapping.start witness.mapping.word position bound

private theorem map_cuts_loop_complete {A IMAGE POINTS : Std.Usize}
    (s : WordSubstitution A IMAGE) (word : Slice Std.Usize)
    (sourceCuts cuts : Array Std.Usize POINTS) (position : Std.Usize)
    (valid : WordValid A word.val) (fits : expandedLength s word.val ≤ Std.Usize.max)
    (cutBound : ∀ i, i < POINTS.val → (nerveCut sourceCuts i).val ≤ word.val.length)
    (retained : ∀ i, i < POINTS.val → i < position.val → (nerveCut cuts i).val =
      expandedLength s (word.val.take (nerveCut sourceCuts i).val)) :
    ∃ output, PathMap.map_cuts_loop s word sourceCuts cuts position = ok (.Ok output) ∧
      ∀ i, i < POINTS.val → (nerveCut output i).val =
        expandedLength s (word.val.take (nerveCut sourceCuts i).val) := by
  rw [PathMap.map_cuts_loop, loop.eq_1]
  simp only [PathMap.map_cuts_loop.body]
  by_cases before : position < POINTS
  · have within : position.val < POINTS.val := by simpa using before
    have rawBound : position.val < sourceCuts.val.length := by simpa using within
    obtain ⟨cut, cutRun, rfl⟩ := spec_imp_exists
      (Array.index_usize_spec sourceCuts position (by simpa using within))
    have cutEq := nerveCut_eq sourceCuts position.val within
    have bounded := cutBound position.val within
    rw [cutEq] at bounded
    obtain ⟨front, frontRun, frontWord, _⟩ := spec_imp_exists
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := sourceCuts.val[position.val] } word (by scalar_tac))
    have frontEq : front.val = word.val.take sourceCuts.val[position.val].val := by
      simpa only [List.slice, Nat.sub_zero, List.drop_zero] using frontWord
    have frontValid : WordValid A front.val := by
      intro arrow member
      rw [frontEq] at member
      exact valid arrow (List.mem_of_mem_take member)
    have frontFits : expandedLength s front.val ≤ Std.Usize.max := by
      rw [frontEq]
      have monotone := expandedLength_take_mono s word.val
        (begin := sourceCuts.val[position.val].val) (end_ := word.val.length) bounded
      rw [List.take_length] at monotone
      exact monotone.trans fits
    obtain ⟨amount, amountRun, amountValue⟩ := expanded_len_complete s front frontValid frontFits
    obtain ⟨updated, updateRun, updateValue⟩ := spec_imp_exists
      (Array.update_spec cuts position amount (by simpa using within))
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = position.val + 1 := by simpa using nextValue
    have retained' : ∀ i, i < POINTS.val → i < next.val → (nerveCut updated i).val =
        expandedLength s (word.val.take (nerveCut sourceCuts i).val) := by
      intro i bound after
      rw [nerveCut_eq updated i bound, updateValue]
      by_cases same : i = position.val
      · subst i
        simpa [List.getElem_set_self, cutEq, frontEq] using amountValue
      · simpa [List.getElem_set, same, Ne.symm same, nerveCut_eq cuts i bound] using
          retained i bound (by omega)
    obtain ⟨output, run, exactCuts⟩ := map_cuts_loop_complete s word sourceCuts updated next
      valid fits cutBound retained'
    refine ⟨output, ?_, exactCuts⟩
    simp only [if_pos before, cutRun, Slice.index_SliceIndexRangeToUsizeSliceInst,
      frontRun, amountRun, core.result.Result.Insts.CoreOpsTry.branch, updateRun, increment, bind_tc_ok]
    exact run
  · refine ⟨cuts, by simp [before], ?_⟩
    intro i bound
    have after : POINTS.val ≤ position.val := by simpa using before
    exact retained i bound (by omega)
termination_by POINTS.val - position.val
decreasing_by scalar_tac

/-- The actual cuts-only helper terminates and computes every complete prefix size. -/
theorem map_cuts_complete (T U : Type) (V W B : Std.Usize) {A IMAGE POINTS : Std.Usize}
    (s : WordSubstitution A IMAGE) (word : Slice Std.Usize) (sourceCuts : Array Std.Usize POINTS)
    (valid : WordValid A word.val) (fits : expandedLength s word.val ≤ Std.Usize.max)
    (cutBound : ∀ i, i < POINTS.val → (nerveCut sourceCuts i).val ≤ word.val.length) :
    ∃ output, PathMap.map_cuts T U V W B s word sourceCuts = ok (.Ok output) ∧
      ∀ i, i < POINTS.val → (nerveCut output i).val =
        expandedLength s (word.val.take (nerveCut sourceCuts i).val) := by
  exact map_cuts_loop_complete s word sourceCuts (Array.repeat POINTS 0#usize) 0#usize
    valid fits cutBound (by simp)

/-- The supplied rejected carrier guard refuses before every accessor or numeric call. -/
theorem map_nerve_wrong_guard {T U : Type} {V A W B IMAGE POINTS INPUT : Std.Usize}
    (OUTPUT : Std.Usize) (map : PathMap T U V A W B IMAGE)
    (input : Nerve T V A POINTS INPUT) :
    PathMap.map_nerve_checked OUTPUT map input false = ok (.Err (.Map .WrongQuiv)) := rfl

/-- An admitted aggregate fitting the chosen output completes with every translated cut. -/
theorem map_nerve_complete {T U : Type} {V A W B IMAGE POINTS INPUT : Std.Usize}
    (OUTPUT : Std.Usize) (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (targetValid : QuiverValid map.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.source)
    (fits : expandedLength map.substitution (storedPathWord input.path) ≤ OUTPUT.val) :
    ∃ output : Nerve U W B POINTS OUTPUT,
      PathMap.map_nerve_checked OUTPUT map input true = ok (.Ok output) ∧
      NerveMappingWitness map input output := by
  have connected := inputValid.path.connected
  rw [aligned] at connected
  have inputCapacity : (storedPathSlice input.path).val.length ≤ INPUT.val := by
    change (storedPathWord input.path).length ≤ INPUT.val
    rw [storedPathWord_length input.path inputValid.path]
    exact inputValid.path.lengthBound
  obtain ⟨mapped, mapRun, owner, start, finish, length, capacity, word⟩ :=
    map_word_complete INPUT OUTPUT map mapValid input.path.source input.path.target
      (storedPathSlice input.path) inputValid.path.sourceBound inputCapacity connected fits
  have sourceBound : mapped.source.val < W.val := by
    rw [start]
    simpa only [vertexImage, dif_pos inputValid.path.sourceBound] using
      mapValid.verticesValid input.path.source.val inputValid.path.sourceBound
  have pathValid : StoredPathValid mapped := by
    refine ⟨sourceBound, capacity, ?_⟩
    change (incidenceSystem mapped.quiv.arrows.val).Path
      (mapped.word.val.take mapped.length.val) mapped.source mapped.target
    rw [owner, start, finish, word]
    exact mapped_incidence_path map mapValid connected
  have cutBound : ∀ i, i < POINTS.val → (nerveCut input.cuts i).val ≤
      (storedPathSlice input.path).val.length := by
    intro i bound
    change (nerveCut input.cuts i).val ≤ (storedPathWord input.path).length
    rw [storedPathWord_length input.path inputValid.path]
    exact inputValid.cuts.bounded i bound
  obtain ⟨cuts, cutsRun, cutsEq⟩ := map_cuts_complete T U V W B map.substitution
    (storedPathSlice input.path) input.cuts (incidence_path_word_valid map.source connected)
    (by scalar_tac) cutBound
  let output : Nerve U W B POINTS OUTPUT := ⟨mapped, cuts⟩
  have returned : PathMap.map_nerve_checked OUTPUT map input true = ok (.Ok output) := by
    simp [PathMap.map_nerve_checked, Nerve.impl.path, potentia.path.Path.impl.source,
      quiver.Vertex.impl.index, storedPathSlice_complete input.path inputValid.path,
      mapRun, Nerve.impl.cuts, cutsRun, output,
      core.result.Result.Insts.CoreOpsTry.branch]
  have fullTake : (storedPathWord input.path).take input.path.length.val = storedPathWord input.path := by
    rw [← storedPathWord_length input.path inputValid.path]
    exact List.take_length
  have mappedLength : mapped.length.val =
      expandedLength map.substitution (storedPathWord input.path) := length
  have translatedCuts : ∀ i, i < POINTS.val → (nerveCut cuts i).val =
      expandedLength map.substitution
        ((storedPathWord input.path).take (nerveCut input.cuts i).val) := cutsEq
  have cutValid : NerveCutsValid mapped.length cuts := by
    refine ⟨inputValid.cuts.nonempty, ?_, ?_, ?_, ?_⟩
    · intro i bound
      rw [translatedCuts i bound, mappedLength]
      have monotone := expandedLength_take_mono map.substitution (storedPathWord input.path)
        (inputValid.cuts.bounded i bound)
      rw [fullTake] at monotone
      exact monotone
    · intro i bound positive
      rw [translatedCuts (i - 1) (by omega), translatedCuts i bound]
      exact expandedLength_take_mono map.substitution (storedPathWord input.path)
        (inputValid.cuts.adjacent i bound positive)
    · apply UScalar.eq_of_val_eq
      rw [translatedCuts 0 inputValid.cuts.nonempty, inputValid.cuts.first]
      simp [expandedLength]
    · apply UScalar.eq_of_val_eq
      rw [translatedCuts (POINTS.val - 1) (by have := inputValid.cuts.nonempty; omega),
        inputValid.cuts.last, fullTake, mappedLength]
  exact ⟨output, returned,
    map_word_success map mapValid _ _ mapped mapRun, finish, cutsEq,
    pathValid, by change QuiverValid mapped.quiv; rw [owner]; exact targetValid, cutValid⟩

/-- Successful helper inversion retains the same complete nerve and establishes its guard. -/
theorem map_nerve_success {T U : Type} {V A W B IMAGE POINTS INPUT OUTPUT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (targetValid : QuiverValid map.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.source)
    (sameCarrier : Bool) (output : Nerve U W B POINTS OUTPUT)
    (returned : PathMap.map_nerve_checked OUTPUT map input sameCarrier = ok (.Ok output)) :
    sameCarrier = true ∧ NerveMappingWitness map input output := by
  cases sameCarrier with
  | false => simp only [map_nerve_wrong_guard] at returned; cases returned
  | true =>
      have original := returned
      simp only [PathMap.map_nerve_checked, Nerve.impl.path, potentia.path.Path.impl.source,
        quiver.Vertex.impl.index, storedPathSlice_complete input.path inputValid.path,
        bind_tc_ok, ite_true] at returned
      cases mapRun : PathMap.map_word INPUT OUTPUT map input.path.source (storedPathSlice input.path) with
      | fail error => simp [mapRun] at returned
      | div => simp [mapRun] at returned
      | ok result => cases result with
        | Err error =>
            simp [mapRun, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from] at returned
        | Ok mapped =>
            have witness := map_word_success map mapValid _ _ mapped mapRun
            have fits : expandedLength map.substitution (storedPathWord input.path) ≤ OUTPUT.val := by
              change expandedLength map.substitution (storedPathSlice input.path).val ≤ OUTPUT.val
              rw [← witness.length]
              exact witness.bounded
            obtain ⟨actual, run, evidence⟩ := map_nerve_complete OUTPUT map mapValid targetValid
              input inputValid aligned fits
            have same : actual = output := by
              simpa only [original, Result.ok.injEq, core.result.Result.Ok.injEq] using run.symm
            exact ⟨rfl, same ▸ evidence⟩

/-- Under admitted inputs the exact helper domain is an accepted guard and full aggregate fit. -/
theorem map_nerve_exists_iff {T U : Type} {V A W B IMAGE POINTS INPUT : Std.Usize}
    (OUTPUT : Std.Usize) (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (targetValid : QuiverValid map.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.source) (sameCarrier : Bool) :
    (∃ output, PathMap.map_nerve_checked OUTPUT map input sameCarrier = ok (.Ok output)) ↔
      sameCarrier = true ∧ expandedLength map.substitution (storedPathWord input.path) ≤ OUTPUT.val := by
  constructor
  · rintro ⟨output, returned⟩
    obtain ⟨guard, witness⟩ := map_nerve_success map mapValid targetValid input inputValid aligned
      sameCarrier output returned
    refine ⟨guard, ?_⟩
    change expandedLength map.substitution (storedPathSlice input.path).val ≤ OUTPUT.val
    rw [← witness.mapping.length]
    exact witness.mapping.bounded
  · rintro ⟨rfl, fits⟩
    obtain ⟨output, returned, _⟩ := map_nerve_complete OUTPUT map mapValid targetValid input inputValid aligned fits
    exact ⟨output, returned⟩

/-- Representable oversized aggregates retain the exact full capacity refusal. -/
theorem map_nerve_capacity {T U : Type} {V A W B IMAGE POINTS INPUT : Std.Usize}
    (OUTPUT : Std.Usize) (map : PathMap T U V A W B IMAGE)
    (input : Nerve T V A POINTS INPUT) (inputValid : StoredNerveValid input)
    (aligned : input.path.quiv = map.source)
    (representable : expandedLength map.substitution (storedPathWord input.path) ≤ Std.Usize.max)
    (tooLong : OUTPUT.val < expandedLength map.substitution (storedPathWord input.path)) :
    ∃ needed, needed.val = expandedLength map.substitution (storedPathWord input.path) ∧
      PathMap.map_nerve_checked OUTPUT map input true =
        ok (.Err (.Expansion (.Capacity needed OUTPUT))) := by
  have connected := inputValid.path.connected
  rw [aligned] at connected
  have inputCapacity : (storedPathSlice input.path).val.length ≤ INPUT.val := by
    change (storedPathWord input.path).length ≤ INPUT.val
    rw [storedPathWord_length input.path inputValid.path]
    exact inputValid.path.lengthBound
  obtain ⟨sourcePath, sourceRun, _, _, _, _, _, _, sourceIndices⟩ :=
    quiver_path_complete INPUT map.source input.path.source input.path.target
      (storedPathSlice input.path) inputValid.path.sourceBound inputCapacity connected
  obtain ⟨needed, exactLength, refused⟩ := expand_capacity OUTPUT map.substitution
    (storedPathSlice input.path) (incidence_path_word_valid map.source connected) representable tooLong
  have mapRefused : PathMap.map_word INPUT OUTPUT map input.path.source (storedPathSlice input.path) =
      ok (.Err (.Expansion (.Capacity needed OUTPUT))) := by
    simp only [PathMap.map_word, sourceRun, sourceIndices, refused, bind_tc_ok]
  refine ⟨needed, exactLength, ?_⟩
  simp [PathMap.map_nerve_checked, Nerve.impl.path, potentia.path.Path.impl.source,
    quiver.Vertex.impl.index, storedPathSlice_complete input.path inputValid.path, mapRefused,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

open MinervaExtract.ResultModel.Dependent

/-- Refine the actual helper return without changing any outcome channel. -/
def certifyNerveMapping {T U : Type} {V A W B IMAGE POINTS INPUT : Std.Usize}
    (OUTPUT : Std.Usize) (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (targetValid : QuiverValid map.val.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.val.source) (sameCarrier : Bool) :
    Computation {output : Nerve U W B POINTS OUTPUT // NerveMappingWitness map.val input output}
      PathMapError :=
  certify (NerveMappingWitness map.val input) (PathMap.map_nerve_checked OUTPUT map.val input sameCarrier)
    (fun output returned => (map_nerve_success map.val map.property targetValid input inputValid aligned
      sameCarrier output returned).2)

/-- Erasure preserves the complete returned buffer, typed refusal, outer failure and divergence. -/
theorem certifyNerveMapping_erases {T U : Type} {V A W B IMAGE POINTS INPUT : Std.Usize}
    (OUTPUT : Std.Usize) (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (targetValid : QuiverValid map.val.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.val.source) (sameCarrier : Bool) :
    chain (certifyNerveMapping OUTPUT map targetValid input inputValid aligned sameCarrier)
      (fun output => ok (.Ok output.val)) = PathMap.map_nerve_checked OUTPUT map.val input sameCarrier := by
  exact certify_erases _ _ _

/-- Certified success contains exactly the actual returned nerve. -/
theorem certifyNerveMapping_success {T U : Type} {V A W B IMAGE POINTS INPUT OUTPUT : Std.Usize}
    (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (targetValid : QuiverValid map.val.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.val.source) (sameCarrier : Bool)
    (output : {raw : Nerve U W B POINTS OUTPUT // NerveMappingWitness map.val input raw}) :
    certifyNerveMapping OUTPUT map targetValid input inputValid aligned sameCarrier = ok (.Ok output) ↔
      PathMap.map_nerve_checked OUTPUT map.val input sameCarrier = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.storedPathSlice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.storedPathSlice
/-- info: 'Minerva.Verification.Potentia.storedPathSlice_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.storedPathSlice_complete
/-- info: 'Minerva.Verification.Potentia.mapped_pathObjectAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.mapped_pathObjectAt
/-- info: 'Minerva.Verification.Potentia.NerveMappingWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveMappingWitness
/-- info: 'Minerva.Verification.Potentia.NerveMappingWitness.objectAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveMappingWitness.objectAt
/-- info: 'Minerva.Verification.Potentia.map_cuts_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_cuts_complete
/-- info: 'Minerva.Verification.Potentia.map_nerve_wrong_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_wrong_guard
/-- info: 'Minerva.Verification.Potentia.map_nerve_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_complete
/-- info: 'Minerva.Verification.Potentia.map_nerve_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_success
/-- info: 'Minerva.Verification.Potentia.map_nerve_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_exists_iff
/-- info: 'Minerva.Verification.Potentia.map_nerve_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_capacity
/-- info: 'Minerva.Verification.Potentia.certifyNerveMapping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerveMapping
/-- info: 'Minerva.Verification.Potentia.certifyNerveMapping_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerveMapping_erases
/-- info: 'Minerva.Verification.Potentia.certifyNerveMapping_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerveMapping_success
/-- info: 'potentia.path_mapping.PathMap.map_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.path_mapping.PathMap.map_cuts
/-- info: 'potentia.path_mapping.PathMap.map_nerve_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.path_mapping.PathMap.map_nerve_checked
