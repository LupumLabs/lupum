import Minerva.Verification.Potentia.MapComposition

namespace Minerva.Verification.Potentia.MapCompositionExamples
open Aeneas Aeneas.Std Result potentia path_mapping

/-- The actual certified composite supplies the map invariant required by the
existing mapping consumer. Its returned path supplies a dependent target vertex
on the final carrier, retaining the twice-mapped endpoint and complete word. -/
theorem composition_feeds_dependent_target {T U X : Type}
    {V A W B IMAGE Z C NEXT : Std.Usize} (COMPOSED INPUT OUTPUT : Std.Usize)
    (first : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (next : {raw : PathMap U X W B Z C NEXT // PathMapWitness raw})
    (same : first.val.target = next.val.source) (fits : MapCompositionFits COMPOSED first.val next.val)
    (source target : Std.Usize) (word : Slice Std.Usize)
    (sourceBound : source.val < V.val) (inputCapacity : word.val.length ≤ INPUT.val)
    (path : (incidenceSystem first.val.source.arrows.val).Path word.val source target)
    (capacity : expandedLength next.val.substitution (expandedWord first.val.substitution word.val) ≤ OUTPUT.val) :
    ∃ (composed : {raw : PathMap T X V A Z C COMPOSED // MapCompositionWitness first.val next.val raw})
      (output : {raw : potentia.path.Path X Z C OUTPUT // MappingWitness INPUT composed.val source word raw}),
      certifyMapComposition COMPOSED first next true = ok (.Ok composed) ∧
      certifyMapping INPUT OUTPUT ⟨composed.val, composed.property.valid⟩ source word = ok (.Ok output) ∧
      (mappedTarget ⟨composed.val, composed.property.valid⟩ output).val =
        (vertexImage next.val.vertices (vertexImage first.val.vertices target)).val ∧
      output.val.word.val.take output.val.length.val =
        expandedWord next.val.substitution (expandedWord first.val.substitution word.val) := by
  obtain ⟨raw, compositionRun, witness⟩ := then_checked_complete COMPOSED first.val next.val
    first.property next.property same fits
  let composed : {raw : PathMap T X V A Z C COMPOSED // MapCompositionWitness first.val next.val raw} :=
    ⟨raw, witness⟩
  obtain ⟨mapped, mappingRun, _, _, finish, _, exactWord⟩ :=
    then_checked_map_word_complete INPUT OUTPUT first.val next.val first.property next.property true raw
      compositionRun source target word sourceBound inputCapacity path capacity
  let output : {raw : potentia.path.Path X Z C OUTPUT // MappingWitness INPUT composed.val source word raw} :=
    ⟨mapped, map_word_success composed.val composed.property.valid source word mapped mappingRun⟩
  refine ⟨composed, output, ?_, ?_, ?_, exactWord⟩
  · exact (certifyMapComposition_success first next true composed).mpr compositionRun
  · exact (certifyMapping_success ⟨composed.val, composed.property.valid⟩ source word output).mpr mappingRun
  · exact congrArg UScalar.val finish

/-- Refinement preserves early carrier refusal even when both maps are admitted;
it does not manufacture a composite witness from either input certificate. -/
theorem foreign_guard_preserves_refusal {T U X : Type}
    {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (first : {raw : PathMap T U V A W B IMAGE // PathMapWitness raw})
    (next : {raw : PathMap U X W B Z C NEXT // PathMapWitness raw}) :
    certifyMapComposition OUTPUT first next false = ok (.Err (.Map .WrongQuiv)) := rfl

end Minerva.Verification.Potentia.MapCompositionExamples

/-- info: 'Minerva.Verification.Potentia.MapCompositionExamples.composition_feeds_dependent_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCompositionExamples.composition_feeds_dependent_target
/-- info: 'Minerva.Verification.Potentia.MapCompositionExamples.foreign_guard_preserves_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.MapCompositionExamples.foreign_guard_preserves_refusal
