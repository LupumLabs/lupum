import Minerva.Verification.Potentia.MapAdmission

/-! Extending admitted generator images to actual receiver-bound path mapping. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia word_substitution path_mapping
open MinervaOrder.Spine

/-- Every occurrence of a connected incidence path is a valid source index. -/
theorem incidence_path_word_valid {T : Type} {V A : Std.Usize}
    (q : quiver.Quiv T V A) {word : List Std.Usize} {source target : Std.Usize}
    (path : (incidenceSystem q.arrows.val).Path word source target) : WordValid A word := by
  induction path with
  | nil source => simp [WordValid]
  | @cons arrow source next target word step tail ih =>
      intro item member
      rcases List.mem_cons.mp member with same | rest
      · subst item
        simpa using step.1
      · exact ih item rest

/-- Pointwise image incidence extends along complete words, preserving both
endpoints even when images erase or expand generators. -/
theorem mapped_incidence_path {T U : Type} {V A W B IMAGE : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (valid : PathMapWitness map)
    {word : List Std.Usize} {source target : Std.Usize}
    (path : (incidenceSystem map.source.arrows.val).Path word source target) :
    (incidenceSystem map.target.arrows.val).Path (expandedWord map.substitution word)
      (vertexImage map.vertices source) (vertexImage map.vertices target) := by
  induction path with
  | nil source => exact LTS.Path.nil _
  | @cons arrow source next target word step tail ih =>
      obtain ⟨bound, sourceEq, targetEq⟩ := step
      have image := valid.paths arrow (by simpa using bound)
      rw [sourceEq, targetEq] at image
      exact image.append ih

/-- The actual mapping call completes when its source word is admitted and its
full substituted word fits. It retains the exact target carrier, both mapped
endpoints, the full output length and every substituted occurrence. -/
theorem map_word_complete {T U : Type} {V A W B IMAGE : Std.Usize}
    (INPUT OUTPUT : Std.Usize) (map : PathMap T U V A W B IMAGE)
    (valid : PathMapWitness map) (source target : Std.Usize) (word : Slice Std.Usize)
    (sourceBound : source.val < V.val) (inputCapacity : word.val.length ≤ INPUT.val)
    (path : (incidenceSystem map.source.arrows.val).Path word.val source target)
    (outputCapacity : expandedLength map.substitution word.val ≤ OUTPUT.val) :
    ∃ output : potentia.path.Path U W B OUTPUT,
      PathMap.map_word INPUT OUTPUT map source word = ok (.Ok output) ∧
      output.quiv = map.target ∧ output.source = vertexImage map.vertices source ∧
      output.target = vertexImage map.vertices target ∧
      output.length.val = expandedLength map.substitution word.val ∧
      output.length.val ≤ OUTPUT.val ∧
      output.word.val.take output.length.val = expandedWord map.substitution word.val := by
  obtain ⟨sourcePath, sourceRun, _, _, _, _, _, _, sourceIndices⟩ :=
    quiver_path_complete INPUT map.source source target word sourceBound inputCapacity path
  obtain ⟨expanded, expansionRun, exactLength, bounds, exactWord⟩ :=
    expand_complete OUTPUT map.substitution valid.imagesValid word
      (incidence_path_word_valid map.source path) outputCapacity
  obtain ⟨indices, indicesRun, indicesValue⟩ := arrow_indices_complete expanded bounds
  have indicesWord : indices.val = expandedWord map.substitution word.val := indicesValue.trans exactWord
  have indicesLength : indices.val.length = expandedLength map.substitution word.val := by
    rw [indicesWord, expandedWord_length map.substitution valid.imagesValid]
  have connected := mapped_incidence_path map valid path
  rw [← indicesWord] at connected
  have mappedSourceBound : (vertexImage map.vertices source).val < W.val := by
    simpa [vertexImage, sourceBound] using valid.verticesValid source.val sourceBound
  obtain ⟨output, targetRun, owner, start, finish, length, capacity, copied, _⟩ :=
    quiver_path_complete OUTPUT map.target _ _ indices mappedSourceBound
      (by rw [indicesLength]; exact outputCapacity) connected
  obtain ⟨mappedSource, sourceLookup, sourceValue⟩ := spec_imp_exists
    (Array.index_usize_spec map.vertices source (by simpa using sourceBound))
  have mappedSourceEq : mappedSource = vertexImage map.vertices source := by
    simpa [vertexImage, sourceBound] using sourceValue
  refine ⟨output, ?_, owner, start, finish, ?_, capacity, copied.trans indicesWord⟩
  · simp only [PathMap.map_word, sourceRun, sourceIndices, expansionRun, sourceLookup,
      indicesRun, mappedSourceEq, targetRun, bind_tc_ok]
  · rw [length]
    exact indicesLength

/-- Evidence on one actual mapped path, retaining its source admission and
its exact substitution data as well as both endpoint obligations. -/
structure MappingWitness {T U : Type} {V A W B IMAGE OUTPUT : Std.Usize}
    (INPUT : Std.Usize) (map : PathMap T U V A W B IMAGE) (source : Std.Usize)
    (input : Slice Std.Usize) (output : potentia.path.Path U W B OUTPUT) : Prop where
  sourceBound : source.val < V.val
  inputCapacity : input.val.length ≤ INPUT.val
  admitted : ∃ target, (incidenceSystem map.source.arrows.val).Path input.val source target ∧
    output.target = vertexImage map.vertices target
  owner : output.quiv = map.target
  start : output.source = vertexImage map.vertices source
  length : output.length.val = expandedLength map.substitution input.val
  bounded : output.length.val ≤ OUTPUT.val
  word : output.word.val.take output.length.val = expandedWord map.substitution input.val

/-- Successful mapping itself supplies source admission and the complete output
specification; callers need not predict the source endpoint or either capacity. -/
theorem map_word_success {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (valid : PathMapWitness map)
    (source : Std.Usize) (word : Slice Std.Usize) (output : potentia.path.Path U W B OUTPUT)
    (returned : PathMap.map_word INPUT OUTPUT map source word = ok (.Ok output)) :
    MappingWitness INPUT map source word output := by
  cases sourceRun : quiver.Quiv.path INPUT map.source source word with
  | fail error => simp [PathMap.map_word, sourceRun] at returned
  | div => simp [PathMap.map_word, sourceRun] at returned
  | ok result => cases result with
    | Err error => simp [PathMap.map_word, sourceRun] at returned
    | Ok sourcePath =>
      obtain ⟨owner, start, sourceBound, length, capacity, copied, path⟩ :=
        path_new_success INPUT map.source source word sourcePath sourceRun
      have inputCapacity : word.val.length ≤ INPUT.val := by simpa [length] using capacity
      obtain ⟨canonicalSource, canonicalRun, _, _, _, _, _, _, sourceIndices⟩ :=
        quiver_path_complete INPUT map.source source sourcePath.target word sourceBound inputCapacity path
      have sameSource : canonicalSource = sourcePath := by
        simpa only [sourceRun, Result.ok.injEq, core.result.Result.Ok.injEq] using canonicalRun.symm
      subst canonicalSource
      have original := returned
      simp only [PathMap.map_word, sourceRun, sourceIndices, bind_tc_ok] at returned
      cases expansionRun : WordSubstitution.expand OUTPUT map.substitution word with
      | fail error => simp [expansionRun] at returned
      | div => simp [expansionRun] at returned
      | ok result => cases result with
        | Err error => simp [expansionRun] at returned
        | Ok expanded =>
          obtain ⟨_, exactLength, bounds, _⟩ :=
            expand_success map.substitution valid.imagesValid word expanded expansionRun
          obtain ⟨canonical, run, outputOwner, outputStart, outputTarget, outputLength, outputBound, outputWord⟩ :=
            map_word_complete INPUT OUTPUT map valid source sourcePath.target word sourceBound
              inputCapacity path (by omega)
          have same : canonical = output := by
            simpa only [original, Result.ok.injEq, core.result.Result.Ok.injEq] using run.symm
          subst canonical
          exact ⟨sourceBound, inputCapacity, ⟨sourcePath.target, path, outputTarget⟩,
            outputOwner, outputStart, outputLength, outputBound, outputWord⟩

/-- The exact successful domain of receiver-bound mapping: an admitted source
word and a full substituted word fitting its independently chosen buffer. -/
theorem map_word_exists_iff {T U : Type} {V A W B IMAGE : Std.Usize}
    (INPUT OUTPUT : Std.Usize) (map : PathMap T U V A W B IMAGE) (valid : PathMapWitness map)
    (source : Std.Usize) (word : Slice Std.Usize) :
    (∃ output, PathMap.map_word INPUT OUTPUT map source word = ok (.Ok output)) ↔
      source.val < V.val ∧ word.val.length ≤ INPUT.val ∧
      (∃ target, (incidenceSystem map.source.arrows.val).Path word.val source target) ∧
      expandedLength map.substitution word.val ≤ OUTPUT.val := by
  constructor
  · rintro ⟨output, returned⟩
    have evidence := map_word_success map valid source word output returned
    obtain ⟨target, path, _⟩ := evidence.admitted
    exact ⟨evidence.sourceBound, evidence.inputCapacity, ⟨target, path⟩,
      by rw [← evidence.length]; exact evidence.bounded⟩
  · rintro ⟨sourceBound, inputCapacity, ⟨target, path⟩, outputCapacity⟩
    obtain ⟨output, returned, _⟩ := map_word_complete INPUT OUTPUT map valid source target word
      sourceBound inputCapacity path outputCapacity
    exact ⟨output, returned⟩

open MinervaExtract.ResultModel.Dependent

/-- A checked map can refine its actual receiver-bound mapping return. -/
def certifyMapping {T U : Type} {V A W B IMAGE : Std.Usize} (INPUT OUTPUT : Std.Usize)
    (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (source : Std.Usize) (input : Slice Std.Usize) :
    Computation {output : potentia.path.Path U W B OUTPUT // MappingWitness INPUT map.val source input output}
      PathMapError :=
  certify (MappingWitness INPUT map.val source input) (PathMap.map_word INPUT OUTPUT map.val source input)
    (fun output returned => map_word_success map.val map.property source input output returned)

/-- Erasure preserves successful paths, Rust refusal, outer failure and divergence. -/
theorem certifyMapping_erases {T U : Type} {V A W B IMAGE : Std.Usize} (INPUT OUTPUT : Std.Usize)
    (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (source : Std.Usize) (input : Slice Std.Usize) :
    chain (certifyMapping INPUT OUTPUT map source input) (fun output => ok (.Ok output.val)) =
      PathMap.map_word INPUT OUTPUT map.val source input := by
  exact certify_erases _ _ _

/-- A refined return contains exactly the path returned by the actual call. -/
theorem certifyMapping_success {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (source : Std.Usize) (input : Slice Std.Usize)
    (output : {raw : potentia.path.Path U W B OUTPUT // MappingWitness INPUT map.val source input raw}) :
    certifyMapping INPUT OUTPUT map source input = ok (.Ok output) ↔
      PathMap.map_word INPUT OUTPUT map.val source input = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

/-- A path on a quiver with bounded incidence ends at an available vertex. -/
theorem incidence_path_target_bound {T : Type} {V A : Std.Usize}
    (q : quiver.Quiv T V A) (valid : QuiverValid q)
    {word : List Std.Usize} {source target : Std.Usize}
    (path : (incidenceSystem q.arrows.val).Path word source target)
    (sourceBound : source.val < V.val) : target.val < V.val := by
  induction path with
  | nil source => exact sourceBound
  | @cons arrow source next target word step tail ih =>
      obtain ⟨bound, _, targetEq⟩ := step
      apply ih
      have nextBound := (valid arrow.val (by simpa using bound)).2
      simpa only [targetEq] using nextBound

/-- The mapped endpoint is usable by a dependent consumer indexed by the actual
number of target vertices. It is the stored endpoint, not a reselected vertex. -/
def mappedTarget {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    {source : Std.Usize} {input : Slice Std.Usize}
    (output : {raw : potentia.path.Path U W B OUTPUT // MappingWitness INPUT map.val source input raw}) : Fin W.val :=
  ⟨output.val.target.val, by
    obtain ⟨target, path, endpoint⟩ := output.property.admitted
    have targetBound := incidence_path_target_bound map.val.source map.property.sourceValid
      path output.property.sourceBound
    rw [endpoint]
    simpa [vertexImage, targetBound] using map.property.verticesValid target.val targetBound⟩

/-- The dependent endpoint preserves the actual returned numeric slot. -/
theorem mappedTarget_val {T U : Type} {V A W B IMAGE INPUT OUTPUT : Std.Usize}
    (map : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    {source : Std.Usize} {input : Slice Std.Usize}
    (output : {raw : potentia.path.Path U W B OUTPUT // MappingWitness INPUT map.val source input raw}) :
    (mappedTarget map output).val = output.val.target.val := rfl

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.incidence_path_word_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.incidence_path_word_valid
/-- info: 'Minerva.Verification.Potentia.mapped_incidence_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.mapped_incidence_path
/-- info: 'Minerva.Verification.Potentia.map_word_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_word_complete
/-- info: 'Minerva.Verification.Potentia.MappingWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MappingWitness
/-- info: 'Minerva.Verification.Potentia.map_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_word_success
/-- info: 'Minerva.Verification.Potentia.map_word_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_word_exists_iff
/-- info: 'Minerva.Verification.Potentia.certifyMapping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyMapping
/-- info: 'Minerva.Verification.Potentia.certifyMapping_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyMapping_erases
/-- info: 'Minerva.Verification.Potentia.certifyMapping_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyMapping_success
/-- info: 'Minerva.Verification.Potentia.incidence_path_target_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.incidence_path_target_bound
/-- info: 'Minerva.Verification.Potentia.mappedTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.mappedTarget
/-- info: 'Minerva.Verification.Potentia.mappedTarget_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.mappedTarget_val
