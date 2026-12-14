import MinervaOrder.FutureEvidenceOrdinaryAgreement
import MinervaOrder.FunctorToTypesUnit

/-!
# Ordinary sequencing through the dependent extension

The canonical unit context and constant free algebra retain the existing signed
extension. Removing their unit coordinates recovers the chosen monad's bind.
-/

namespace Minerva.Affect.OrdinarySequencing

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension OrdinaryAgreement

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}

def unitWorld : C ⥤ (base (C := C)).Elements where
  obj c := ⟨c, PUnit.unit⟩
  map f := CategoryOfElements.homMk _ _ f rfl

theorem unitWorld_projection : unitWorld ⋙ CategoryOfElements.π base = 𝟭 C := rfl

/-- Unit insertion retains the entire future profile in both directions. -/
def unitProfileEquiv (B : C ⥤ Type u) (c : C) :
    Behavior B c ≃ Behavior (values B) ⟨c, PUnit.unit⟩ where
  toFun R := R.precompose (CategoryOfElements.π base)
  invFun R := R.precompose unitWorld
  left_inv R := by
    apply Behavior.ext
    intro d f
    rfl
  right_inv R := by
    apply Behavior.ext
    rintro ⟨d, ⟨⟩⟩ f
    rfl

noncomputable def liftMap (k : A ⟶ FutureEvidence.diagram B) :
    values A ⟶ FutureEvidence.diagram (values B) :=
  Functor.whiskerLeft (CategoryOfElements.π base) k ≫
    comparison (CategoryOfElements.π base) B

noncomputable def family (A B : C ⥤ Type u) :
    PositiveFamily (emptyNegativeTail A)
      (constantMotive (emptyTail A) (monad.free.obj (values B))) :=
  PositiveFamily.constant (emptyNegativeTail A) (monad.free.obj (values B))

theorem unit_square (A : C ⥤ Type u) :
    unit A ≫ (FunctorToTypesUnit.displayIso (FutureEvidence.diagram A)).hom =
      (FunctorToTypesUnit.displayIso A).hom ≫ unitLift (emptyTail A) :=
  FunctorToTypesUnit.displayIso_substitution _ _

/-- Evaluate the existing extension after inserting and then removing unit coordinates. -/
noncomputable def extendMap (k : A ⟶ FutureEvidence.diagram B) :
    FutureEvidence.diagram A ⟶ FutureEvidence.diagram B where
  app c := ↾fun R => (unitProfileEquiv B c).symm
    ((extend (family A B) (body (monad.free.obj (values B)) (liftMap k))).app
      ((CategoryOfElements.map (FunctorToTypesUnit.displayIso (FutureEvidence.diagram A)).hom).obj
        ⟨c, R⟩) PUnit.unit)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Behavior.ext
    intro e g
    let source : (totalFunctor (emptyTail A)).Elements := ⟨c, ⟨R, PUnit.unit⟩⟩
    let target : (totalFunctor (emptyTail A)).Elements :=
      ⟨d, ⟨R.restrict f, PUnit.unit⟩⟩
    have moved := (extend (family A B)
      (body (monad.free.obj (values B)) (liftMap k))).naturality_apply
        (CategoryOfElements.homMk source target f rfl) PUnit.unit
    exact congrArg (fun S => S.app (unitWorld.map g)) moved

/-- Equality uses the actual multiplication, at every future endpoint. -/
theorem extendMap_eq (k : A ⟶ FutureEvidence.diagram B) :
    extendMap k = monad.map k ≫ monad.μ.app B := by
  classical
  ext c R
  apply Behavior.ext
  intro d f
  change (((extend (PositiveFamily.constant (emptyNegativeTail A)
      (monad.free.obj (values B)))
      (body (monad.free.obj (values B)) (liftMap k))).app
        ⟨c, ⟨R, PUnit.unit⟩⟩ PUnit.unit).precompose unitWorld).app f = _
  rw [agreement_apply]
  change (((R.app f).image (fun a =>
    (k.app d a).precompose (c := ⟨d, PUnit.unit⟩) (CategoryOfElements.π base))).biUnion
      (fun S : Behavior (values B) (unitWorld.obj d) => S.app (𝟙 _))) =
    ((R.app f).image (k.app d)).biUnion (fun S => S.app (𝟙 d))
  simp only [Finset.image_biUnion]
  rfl

theorem unit_extendMap (k : A ⟶ FutureEvidence.diagram B) :
    unit A ≫ extendMap k = k := by
  rw [extendMap_eq]
  change unit A ≫ (map k ≫ multiplication B) = k
  rw [← Category.assoc, ← unit_natural, Category.assoc]
  rw [show unit (FutureEvidence.diagram B) ≫ multiplication B = 𝟙 _ from monad.left_unit B,
    Category.comp_id]

end Minerva.Affect.OrdinarySequencing

/-- info: 'Minerva.Affect.OrdinarySequencing.unitWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.unitWorld

/-- info: 'Minerva.Affect.OrdinarySequencing.unitWorld_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.unitWorld_projection

/-- info: 'Minerva.Affect.OrdinarySequencing.unitProfileEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.unitProfileEquiv

/-- info: 'Minerva.Affect.OrdinarySequencing.liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.liftMap

/-- info: 'Minerva.Affect.OrdinarySequencing.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.family

/-- info: 'Minerva.Affect.OrdinarySequencing.unit_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.unit_square

/-- info: 'Minerva.Affect.OrdinarySequencing.extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.extendMap

/-- info: 'Minerva.Affect.OrdinarySequencing.extendMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.extendMap_eq

/-- info: 'Minerva.Affect.OrdinarySequencing.unit_extendMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OrdinarySequencing.unit_extendMap
