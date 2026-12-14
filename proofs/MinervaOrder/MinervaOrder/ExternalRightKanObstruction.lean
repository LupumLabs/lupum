import MinervaOrder.FunctorToTypesDependentProduct
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-! The restriction square for the disjoint points of `0 → 1` is invertible,
while its right-adjoint mate is not. This is the external restriction layer;
identification with the generic diagram-slice dependent product is separate. -/

namespace MinervaOrder.ExternalRightKanObstruction

open CategoryTheory

abbrev World := Fin 2
abbrev Diagram := World ⥤ Type
abbrev EmptyDiagram := Discrete Empty ⥤ Type

private def topArrow (w : World) : w ⟶ (1 : World) := homOfLE (Fin.le_last w)

abbrev atTop : Diagram ⥤ Type := (evaluation World (Type)).obj 1
abbrev atBottom : Diagram ⥤ Type := (evaluation World (Type)).obj 0

abbrev constant : Type ⥤ Diagram := Functor.const World

/-- Restriction to the terminal stage has the constant diagram as right adjoint. -/
def topAdjunction : atTop ⊣ constant :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F X =>
        { toFun := fun f =>
            { app := fun w => F.map (topArrow w) ≫ f
              naturality := by
                intro w v g
                change F.map g ≫ (F.map (topArrow v) ≫ f) =
                  (F.map (topArrow w) ≫ f) ≫ 𝟙 X
                rw [Category.comp_id, ← Category.assoc, ← F.map_comp]
                congr 2 }
          invFun := fun f => f.app 1
          left_inv := by
            intro f
            change F.map (topArrow 1) ≫ f = f
            have h : topArrow 1 = 𝟙 (1 : World) := Subsingleton.elim _ _
            simp [h]
          right_inv := by
            intro f
            ext w x
            exact f.naturality_apply (topArrow w) x } }

abbrev emptyRestriction : Type ⥤ EmptyDiagram := Functor.const (Discrete Empty)
abbrev emptyProduct : EmptyDiagram ⥤ Type := (Functor.const EmptyDiagram).obj Unit

/-- Restriction to the empty category has the terminal type as right adjoint. -/
def emptyAdjunction : emptyRestriction ⊣ emptyProduct :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X F =>
        { toFun := fun _ => ↾fun _ => ()
          invFun := fun _ => { app := fun w => Empty.elim w.as }
          left_inv := by
            intro f
            ext w
            exact Empty.elim w.as
          right_inv := by
            intro f
            ext x
            apply Unit.ext } }

/-- Both routes forget every component after selecting a different endpoint. -/
def restrictionSquare : TwoSquare atBottom atTop emptyRestriction emptyRestriction :=
  TwoSquare.mk _ _ _ _ { app := fun F => { app := fun w => Empty.elim w.as } }

def restrictionSquareIso : atBottom ⋙ emptyRestriction ≅ atTop ⋙ emptyRestriction where
  hom := restrictionSquare.natTrans
  inv := { app := fun F => { app := fun w => Empty.elim w.as } }
  hom_inv_id := by
    ext F w
    exact Empty.elim w.as
  inv_hom_id := by
    ext F w
    exact Empty.elim w.as

/-- The computation agrees with the library's chosen evaluation right adjoint. -/
noncomputable def computedRightAdjointIso :
    evaluationRightAdjoint (Type) (1 : World) ≅ constant :=
  Adjunction.rightAdjointUniq (evaluationAdjunctionLeft (Type) (1 : World)) topAdjunction

/-- The actual mate of the restriction square under the two checked adjunctions. -/
def comparison : constant ⋙ atBottom ⟶ emptyRestriction ⋙ emptyProduct :=
  (mateEquiv topAdjunction emptyAdjunction restrictionSquare).natTrans

theorem comparison_apply (X : Type) (x : X) : comparison.app X x = () := rfl

theorem comparison_not_injective : ¬Function.Injective (comparison.app Bool) := by
  intro injective
  have same : comparison.app Bool false = comparison.app Bool true := Unit.ext _ _
  have impossible : false = true := injective same
  cases impossible

theorem comparison_bool_not_iso : ¬IsIso (comparison.app Bool) := by
  intro h
  exact comparison_not_injective ((mono_iff_injective (comparison.app Bool)).mp inferInstance)

theorem comparison_not_iso : ¬IsIso comparison := by
  intro h
  exact comparison_bool_not_iso (by infer_instance)

/-- Changing to the library's chosen right adjoint does not repair the mate. -/
noncomputable def canonicalComparison :
    evaluationRightAdjoint (Type) (1 : World) ⋙ atBottom ⟶
      emptyRestriction ⋙ emptyProduct :=
  (mateEquiv (evaluationAdjunctionLeft (Type) (1 : World))
    emptyAdjunction restrictionSquare).natTrans

private theorem no_iso_to_unit {X : Type} (e : X ≅ Bool) (f : X ⟶ Unit) : ¬IsIso f := by
  intro h
  have injective := (mono_iff_injective f).mp inferInstance
  have inv_injective := (mono_iff_injective e.inv).mp inferInstance
  have same : e.inv false = e.inv true := injective (Unit.ext _ _)
  have impossible : false = true := inv_injective same
  cases impossible

theorem canonicalComparison_bool_not_iso : ¬IsIso (canonicalComparison.app Bool) :=
  no_iso_to_unit ((Functor.isoWhiskerRight computedRightAdjointIso atBottom).app Bool)
    (canonicalComparison.app Bool)

theorem canonicalComparison_not_iso : ¬IsIso canonicalComparison := by
  intro h
  exact canonicalComparison_bool_not_iso (by infer_instance)

end MinervaOrder.ExternalRightKanObstruction


/-- info: 'MinervaOrder.ExternalRightKanObstruction.topAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.topAdjunction

/-- info: 'MinervaOrder.ExternalRightKanObstruction.emptyAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.emptyAdjunction

/-- info: 'MinervaOrder.ExternalRightKanObstruction.restrictionSquareIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.restrictionSquareIso

/-- info: 'MinervaOrder.ExternalRightKanObstruction.computedRightAdjointIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.computedRightAdjointIso

/-- info: 'MinervaOrder.ExternalRightKanObstruction.comparison_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.comparison_apply

/-- info: 'MinervaOrder.ExternalRightKanObstruction.comparison_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.comparison_not_injective

/-- info: 'MinervaOrder.ExternalRightKanObstruction.comparison_bool_not_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.comparison_bool_not_iso

/-- info: 'MinervaOrder.ExternalRightKanObstruction.comparison_not_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.comparison_not_iso

/-- info: 'MinervaOrder.ExternalRightKanObstruction.canonicalComparison_bool_not_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.canonicalComparison_bool_not_iso

/-- info: 'MinervaOrder.ExternalRightKanObstruction.canonicalComparison_not_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ExternalRightKanObstruction.canonicalComparison_not_iso
