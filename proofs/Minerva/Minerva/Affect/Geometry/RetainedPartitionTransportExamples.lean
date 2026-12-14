import Minerva.Affect.Geometry.RetainedPartitionTransport
import Minerva.Affect.Geometry.RetainedPartitionExamples

/-! A real world advance and a noninjective pure context map preserve full reconstruction. -/

namespace Minerva.Affect.Geometry.RetainedPartition.TransportExamples

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual Examples

local instance : Category Examples.World := Preorder.smallCategory Examples.World

def current (label : Fin 3) (payload : Bool) : (TaggedContext Bool).Elements :=
  ⟨false, label, payload⟩

def future (label : Fin 3) (payload : Bool) : (TaggedContext Bool).Elements :=
  ⟨true, label, payload⟩

/-- The retained tag and payload stay fixed while the ambient world advances. -/
def advance (label : Fin 3) (payload : Bool) : current label payload ⟶ future label payload :=
  CategoryOfElements.homMk _ _ (homOfLE (show (false : Bool) ≤ true by decide)) rfl

theorem advance_changes_world (label : Fin 3) (payload : Bool) :
    (⟨false, label, payload⟩ : (TaggedContext Bool).Elements).1 ≠
      (⟨true, label, payload⟩ : (TaggedContext Bool).Elements).1 := by
  change (false : Bool) ≠ true
  decide

/-- Reconstruction commutes with this actual false-to-true arrow, for arbitrary full evidence. -/
theorem advancing_reconstruction (label : Fin 3) (payload : Bool)
    (X : Algebra (TaggedContext Bool).Elements)
    (parts : (partsAlgebra (terminalTag Bool) X).A.obj ⟨false, label, payload⟩) :
    (partitionAlgebraIso (terminalTag Bool) X).inv.f.app ⟨true, label, payload⟩
        ((partsAlgebra (terminalTag Bool) X).A.map (advance label payload) parts) =
      X.A.map (advance label payload)
        ((partitionAlgebraIso (terminalTag Bool) X).inv.f.app ⟨false, label, payload⟩ parts) :=
  reconstruct_map _ _ _ _

/-- The inverse preserves arbitrary future-profile action on the full free algebra. -/
theorem free_reconstruction_action (c : (TaggedContext Unit).Elements)
    (R : Behavior (partsAlgebra (terminalTag Unit) (monad.free.obj UnitValues)).A c) :
    (partitionAlgebraIso (terminalTag Unit) (monad.free.obj UnitValues)).inv.f.app c
        ((partsAlgebra (terminalTag Unit) (monad.free.obj UnitValues)).a.app c R) =
      (monad.free.obj UnitValues).a.app c
        (R.map (partitionAlgebraIso (terminalTag Unit) (monad.free.obj UnitValues)).inv.f) :=
  reconstruct_action _ _ _ _

/-- Pure context substitution may forget the payload coordinate. -/
def forgetBit : TaggedContext Bool ⟶ TaggedContext Unit where
  app _ := ↾fun value => (value.1, ())
  naturality _ _ _ := rfl

theorem forgetBit_not_injective : ¬ Function.Injective (forgetBit.app false) := by
  intro injective
  have same := injective (show forgetBit.app false (0, false) = forgetBit.app false (0, true) from rfl)
  have impossible := congrArg Prod.snd same
  cases impossible

theorem forgetBit_preserves_tag : substitute forgetBit (terminalTag Unit) = terminalTag Bool := rfl

/-- No injectivity premise is needed: the splitting square preserves the reindexed target algebra. -/
theorem forgetting_split_square (X : Algebra (TaggedContext Unit).Elements) :
    (Algebra.reindex forgetBit).map (splitHom (terminalTag Unit) X) ≫
        (partsSubstituteIso forgetBit (terminalTag Unit) X).hom =
      splitHom (substitute forgetBit (terminalTag Unit)) ((Algebra.reindex forgetBit).obj X) :=
  split_substitute _ _ _

/-- The same noninjective substitution commutes with full evidence reconstruction. -/
theorem forgetting_reconstruct_square (X : Algebra (TaggedContext Unit).Elements) :
    (partsSubstituteIso forgetBit (terminalTag Unit) X).hom ≫
        (partitionAlgebraIso (substitute forgetBit (terminalTag Unit))
          ((Algebra.reindex forgetBit).obj X)).inv =
      (Algebra.reindex forgetBit).map (partitionAlgebraIso (terminalTag Unit) X).inv :=
  reconstruct_substitute _ _ _

end Minerva.Affect.Geometry.RetainedPartition.TransportExamples

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.current

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.future

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.advance

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.advance_changes_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.advance_changes_world

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.advancing_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.advancing_reconstruction

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.free_reconstruction_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.free_reconstruction_action

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetBit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetBit

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetBit_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetBit_not_injective

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetBit_preserves_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetBit_preserves_tag

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetting_split_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetting_split_square

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetting_reconstruct_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.TransportExamples.forgetting_reconstruct_square
