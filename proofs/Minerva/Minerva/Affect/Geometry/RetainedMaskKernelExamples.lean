import Minerva.Affect.Geometry.RetainedMaskKernel
import Minerva.Affect.Geometry.RetainedPartitionTransportExamples

/-! Context injectivity and retained-mask faithfulness are separate properties. -/

namespace Minerva.Affect.Geometry.RetainedPartition.KernelExamples

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual Examples

local instance : Category Examples.World := Preorder.smallCategory Examples.World

/-- An injective pure context inclusion realizes only the retained zero tag. -/
def selectZero : UnitContext ⟶ TaggedContext Unit where
  app _ := ↾fun _ => (0, ())
  naturality _ _ _ := rfl

theorem selectZero_injective (world : Examples.World) :
    Function.Injective (selectZero.app world) := by
  intro left right _
  cases left
  cases right
  rfl

/-- Full evidence reconstruction still commutes after this restriction. -/
theorem reconstruction_still_commutes (X : Algebra (TaggedContext Unit).Elements) :
    (partsSubstituteIso selectZero (terminalTag Unit) X).hom ≫
      (partitionAlgebraIso (substitute selectZero (terminalTag Unit))
        ((Algebra.reindex selectZero).obj X)).inv =
    (Algebra.reindex selectZero).map (partitionAlgebraIso (terminalTag Unit) X).inv :=
  reconstruct_substitute _ _ _

/-- The missing tag has no realization in the context image, regardless of the algebra. -/
theorem one_not_realized (X : Algebra (TaggedContext Unit).Elements) :
    ¬ ∃ c : UnitContext.Elements,
      ∃ x : X.A.obj ((CategoryOfElements.map selectZero).obj c),
        tag (terminalTag Unit) ((CategoryOfElements.map selectZero).obj c) = 1 ∧
          x ≠ Algebra.bottom X ((CategoryOfElements.map selectZero).obj c) := by
  rintro ⟨c, x, atLabel, _⟩
  change (0 : Fin 3) = 1 at atLabel
  cases atLabel

/-- Distinct masks coincide after restriction, by the exact nonbottom-realization kernel. -/
theorem masks_collapse_after_restriction (X : Algebra (TaggedContext Unit).Elements) :
    ¬ Function.Injective (fun keep : Fin 3 → Bool =>
      (phase (substitute selectZero (terminalTag Unit)) keep).cutHom
        ((Algebra.reindex selectZero).obj X)) := by
  intro faithful
  apply unseen_masks_distinct
  apply faithful
  apply (mask_cut_eq_iff _ _ noTags onlyTwo).mpr
  rintro label ⟨c, x, atLabel, _⟩
  change (0 : Fin 3) = label at atLabel
  cases atLabel
  rfl

/-- The original inhabited free model is faithful; its injective context restriction is not. -/
theorem faithful_before_collapsed_after :
    Function.Injective (fun keep : Fin 3 → Bool =>
      (phase (terminalTag Unit) keep).cutHom (monad.free.obj UnitValues)) ∧
    ¬ Function.Injective (fun keep : Fin 3 → Bool =>
      (phase (substitute selectZero (terminalTag Unit)) keep).cutHom
        ((Algebra.reindex selectZero).obj (monad.free.obj UnitValues))) :=
  ⟨complete_tags_free_masks_faithful, masks_collapse_after_restriction _⟩

/-- The existing noninjective payload projection retains all tag witnesses and thus retains faithfulness. -/
theorem forgetBit_masks_faithful : Function.Injective (fun keep : Fin 3 → Bool =>
    (phase (substitute TransportExamples.forgetBit (terminalTag Unit)) keep).cutHom
      ((Algebra.reindex TransportExamples.forgetBit).obj (monad.free.obj UnitValues))) := by
  apply (mask_operator_injective_substitute_iff _ _ _).mpr
  intro label
  let c : (TaggedContext Bool).Elements := ⟨false, label, false⟩
  obtain ⟨x, nonbottom⟩ := PersistentObservation.free_nonbottom UnitValues (fun _ => ⟨()⟩)
    ((CategoryOfElements.map TransportExamples.forgetBit).obj c)
  exact ⟨c, x, rfl, nonbottom⟩

/-- Noninjectivity of a context map does not obstruct faithful mask operators. -/
theorem noninjective_context_faithful_masks :
    ¬ Function.Injective (TransportExamples.forgetBit.app false) ∧
      Function.Injective (fun keep : Fin 3 → Bool =>
        (phase (substitute TransportExamples.forgetBit (terminalTag Unit)) keep).cutHom
          ((Algebra.reindex TransportExamples.forgetBit).obj (monad.free.obj UnitValues))) :=
  ⟨TransportExamples.forgetBit_not_injective, forgetBit_masks_faithful⟩

end Minerva.Affect.Geometry.RetainedPartition.KernelExamples

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.selectZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.selectZero

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.selectZero_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.selectZero_injective

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.reconstruction_still_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.reconstruction_still_commutes

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.one_not_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.one_not_realized

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.masks_collapse_after_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.masks_collapse_after_restriction

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.faithful_before_collapsed_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.faithful_before_collapsed_after

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.forgetBit_masks_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.forgetBit_masks_faithful

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.KernelExamples.noninjective_context_faithful_masks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.KernelExamples.noninjective_context_faithful_masks
