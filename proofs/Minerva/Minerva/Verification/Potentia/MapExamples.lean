import Minerva.Verification.Potentia.Mapping

namespace Minerva.Verification.Potentia.MapExamples
open Aeneas Aeneas.Std Result potentia word_substitution path_mapping
open MinervaOrder.Spine
open MinervaExtract.ResultModel.Dependent

private def source : quiver.Quiv Unit 2#usize 2#usize :=
  ⟨⟨[(), ()], by decide⟩, ⟨[⟨0#usize, 1#usize⟩, ⟨1#usize, 1#usize⟩], by decide⟩, 0#u8⟩
private def target : quiver.Quiv Unit 3#usize 2#usize :=
  ⟨⟨[(), (), ()], by decide⟩, ⟨[⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩], by decide⟩, 0#u8⟩
private def vertices : Array Std.Usize 2#usize := ⟨[0#usize, 2#usize], by decide⟩
private def substitution : WordSubstitution 2#usize 2#usize :=
  ⟨⟨[⟨[0#usize, 1#usize], by decide⟩, ⟨[99#usize, 99#usize], by decide⟩], by decide⟩,
    ⟨[2#usize, 0#usize], by decide⟩⟩
private def mapping : PathMap Unit Unit 2#usize 2#usize 3#usize 2#usize 2#usize :=
  ⟨source, target, vertices, substitution⟩

private theorem mapping_valid : PathMapWitness mapping := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i bound
    have : i < 2 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [mapping, source, vertices, substitution]
  · intro i bound
    have : i < 2 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [mapping, source, vertices, substitution]
  · intro i bound
    have : i < 2 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [mapping, source, vertices, substitution]
  · intro arrow bound
    have : arrow.val < 2 := by simpa using bound
    rcases (show arrow.val = 0 ∨ arrow.val = 1 by omega) with zero | one
    · have same : arrow = 0#usize := UScalar.eq_of_val_eq zero
      subst arrow
      simp only [mapping, source, target, vertices, substitution, imageWord, vertexImage]
      apply LTS.Path.cons (q := 1#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · apply LTS.Path.cons (q := 2#usize)
        · exact ⟨by decide, rfl, rfl⟩
        · exact LTS.Path.nil _
    · have same : arrow = 1#usize := UScalar.eq_of_val_eq one
      subst arrow
      exact LTS.Path.nil _

/-- The actual constructor admits a composite image and an erased loop. -/
theorem composite_image_admission :
    PathMap.new source target vertices substitution = ok (.Ok mapping) := by
  exact (path_map_new_success_iff source target vertices substitution
    mapping_valid.sourceValid mapping_valid.imagesValid mapping).mpr ⟨rfl, mapping_valid⟩

/-- Source incidence evidence comes from the actual constructor return and is
consumed directly by map admission, alongside the actual image certificate. -/
theorem constructors_feed_map :
    ∃ (q : {raw : quiver.Quiv Unit 2#usize 2#usize // QuiverValid raw})
      (images : {raw : WordSubstitution 2#usize 2#usize // ImagesValid raw})
      (map : {raw : PathMap Unit Unit 2#usize 2#usize 3#usize 2#usize 2#usize // PathMapWitness raw}),
      certifyQuiver source.vertices source.arrows = ok (.Ok q) ∧
      certifyImages substitution.words substitution.lengths = ok (.Ok images) ∧
      certifyPathMap q target vertices images = ok (.Ok map) ∧ map.val = mapping := by
  let q := (⟨source, mapping_valid.sourceValid⟩ : {raw // QuiverValid raw})
  let images := (⟨substitution, mapping_valid.imagesValid⟩ : {raw // ImagesValid raw})
  let map := (⟨mapping, mapping_valid⟩ : {raw // PathMapWitness raw})
  refine ⟨q, images, map, ?_, ?_, ?_, rfl⟩
  · apply (certifyQuiver_success source.vertices source.arrows q).mpr
    exact (quiver_new_success_iff source.vertices source.arrows source).mpr
      ⟨rfl, mapping_valid.sourceValid⟩
  · apply (certifyImages_success substitution.words substitution.lengths images).mpr
    exact (new_success_iff substitution.words substitution.lengths substitution).mpr
      ⟨rfl, mapping_valid.imagesValid⟩
  · exact (certifyPathMap_success q target vertices images map).mpr composite_image_admission

private def input : Slice Std.Usize := ⟨[0#usize, 1#usize, 1#usize], by simp; scalar_tac⟩
private theorem input_path : (incidenceSystem source.arrows.val).Path input.val 0#usize 1#usize := by
  apply LTS.Path.cons (q := 1#usize)
  · exact ⟨by decide, rfl, rfl⟩
  · apply LTS.Path.cons (q := 1#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · apply LTS.Path.cons (q := 1#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · exact LTS.Path.nil _
private theorem input_length : expandedLength substitution input.val = 2 := by
  simp [expandedLength, weight, substitution, input]

/-- Expansion and repeated erasure retain the full target word; its stored
endpoint is read through the dependent target-vertex type. -/
theorem mapped_composite_and_erasure :
    ∃ output : {raw : potentia.path.Path Unit 3#usize 2#usize 2#usize //
        MappingWitness 3#usize mapping 0#usize input raw},
      certifyMapping 3#usize 2#usize ⟨mapping, mapping_valid⟩ 0#usize input = ok (.Ok output) ∧
      output.val.word.val.take output.val.length.val = [0#usize, 1#usize] ∧
      mappedTarget ⟨mapping, mapping_valid⟩ output = (⟨2, by decide⟩ : Fin 3) := by
  obtain ⟨raw, returned, owner, start, finish, length, bounded, word⟩ :=
    map_word_complete 3#usize 2#usize mapping mapping_valid 0#usize 1#usize input
      (by decide) (by decide) input_path (by simp [mapping, input_length])
  let output : {raw : potentia.path.Path Unit 3#usize 2#usize 2#usize //
      MappingWitness 3#usize mapping 0#usize input raw} :=
    ⟨raw, map_word_success mapping mapping_valid 0#usize input raw returned⟩
  refine ⟨output, (certifyMapping_success ⟨mapping, mapping_valid⟩ 0#usize input output).mpr returned, ?_, ?_⟩
  · rw [output.property.word]
    simp [expandedWord, imageWord, mapping, substitution, input]
  · apply Fin.ext
    change raw.target.val = 2
    rw [finish]
    rfl

/-- Empty generator images produce an identity within zero output capacity. -/
theorem erased_loop_zero_capacity :
    ∃ output : potentia.path.Path Unit 3#usize 2#usize 0#usize,
      PathMap.map_word 2#usize 0#usize mapping 1#usize
        (⟨[1#usize, 1#usize], by simp; scalar_tac⟩ : Slice Std.Usize) = ok (.Ok output) ∧
      output.source = 2#usize ∧ output.target = 2#usize ∧ output.length.val = 0 := by
  let word : Slice Std.Usize := ⟨[1#usize, 1#usize], by simp; scalar_tac⟩
  have path : (incidenceSystem source.arrows.val).Path word.val 1#usize 1#usize := by
    apply LTS.Path.cons (q := 1#usize)
    · exact ⟨by decide, rfl, rfl⟩
    · apply LTS.Path.cons (q := 1#usize)
      · exact ⟨by decide, rfl, rfl⟩
      · exact LTS.Path.nil _
  have length : expandedLength substitution word.val = 0 := by
    simp [expandedLength, weight, word, substitution]
  obtain ⟨output, returned, _, start, finish, outputLength, _⟩ :=
    map_word_complete 2#usize 0#usize mapping mapping_valid 1#usize 1#usize word
      (by decide) (by decide) path (by simp [mapping, length])
  exact ⟨output, returned, start, finish, outputLength.trans length⟩

/-- Erasing an arrow between distinct mapped endpoints is refused by the actual
constructor; a bounded empty word alone does not satisfy incidence. -/
theorem erased_nonloop_refused (output : PathMap Unit Unit 2#usize 2#usize 3#usize 2#usize 2#usize) :
    PathMap.new source target vertices
      (⟨substitution.words, ⟨[0#usize, 0#usize], by decide⟩⟩ : WordSubstitution 2#usize 2#usize) ≠
        ok (.Ok output) := by
  intro returned
  have valid : ImagesValid (⟨substitution.words, ⟨[0#usize, 0#usize], by decide⟩⟩ : WordSubstitution 2#usize 2#usize) := by
    intro i bound
    have : i < 2 := by simpa using bound
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  obtain ⟨rfl, witness⟩ := (path_map_new_success_iff source target vertices _
    mapping_valid.sourceValid valid output).mp returned
  have disconnected := witness.paths 0#usize (by decide)
  have impossible : (incidenceSystem target.arrows.val).Path [] 0#usize 2#usize := disconnected
  have equal := (LTS.Path.nil_iff _).mp impossible
  have : (0 : Nat) = 2 := congrArg UScalar.val equal
  omega

/-- Target-path admission never truncates an oversized substitution: the
mapping call retains the full required expansion size in its refusal. -/
theorem expansion_capacity_refusal :
    ∃ needed, needed.val = 2 ∧
      PathMap.map_word 3#usize 1#usize mapping 0#usize input =
        ok (.Err (.Expansion (.Capacity needed 1#usize))) := by
  obtain ⟨sourcePath, sourceRun, _, _, _, _, _, _, sourceIndices⟩ :=
    quiver_path_complete 3#usize source 0#usize 1#usize input (by decide) (by decide) input_path
  obtain ⟨needed, length, refused⟩ := expand_capacity 1#usize substitution input
    (incidence_path_word_valid source input_path) (by rw [input_length]; scalar_tac)
    (by rw [input_length]; decide)
  refine ⟨needed, length.trans input_length, ?_⟩
  simp only [PathMap.map_word, mapping, sourceRun, sourceIndices, refused, bind_tc_ok]

example (_raw : potentia.path.Path Unit 3#usize 2#usize 2#usize) : True := by
  fail_if_success
    have wrong := mappedTarget ⟨mapping, mapping_valid⟩ _raw
  trivial

end Minerva.Verification.Potentia.MapExamples

/-- info: 'Minerva.Verification.Potentia.MapExamples.composite_image_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapExamples.composite_image_admission
/-- info: 'Minerva.Verification.Potentia.MapExamples.mapped_composite_and_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapExamples.mapped_composite_and_erasure
/-- info: 'Minerva.Verification.Potentia.MapExamples.erased_loop_zero_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapExamples.erased_loop_zero_capacity
/-- info: 'Minerva.Verification.Potentia.MapExamples.erased_nonloop_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapExamples.erased_nonloop_refused
/-- info: 'Minerva.Verification.Potentia.MapExamples.expansion_capacity_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapExamples.expansion_capacity_refusal

/-- info: 'Minerva.Verification.Potentia.MapExamples.constructors_feed_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapExamples.constructors_feed_map
