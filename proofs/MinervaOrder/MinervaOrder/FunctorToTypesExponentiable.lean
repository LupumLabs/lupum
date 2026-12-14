/-
Mathlib exponentiable-morphism packaging for Type-valued diagrams.
-/
import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
import MinervaOrder.FunctorToTypesDependentProduct

namespace MinervaOrder

namespace FunctorToTypesExponentiable

open CategoryTheory
open FunctorToTypesDependentProduct

universe w v u

variable {C : Type u} [Category.{v} C]
variable [Small.{w} C] [LocallySmall.{w} C]

/-- The canonical dependent product is right adjoint to any functorial
choice of pullback along the same diagram morphism. -/
noncomputable def chosenPullbackDependentProductAdjunction
    {E B : C ⥤ Type w} (p : E ⟶ B) [ChosenPullbacksAlong p] :
    ChosenPullbacksAlong.pullback p ⊣ diagramDependentProduct p :=
  (pullbackDependentProductAdjunction p).ofNatIsoLeft
    (ChosenPullbacksAlong.pullbackIsoOverPullback p).symm

/-- Package the canonical diagram dependent product as Mathlib's
`ExponentiableMorphism`, without selecting a global pullback instance. -/
@[implicit_reducible]
noncomputable def diagramExponentiableMorphism
    {E B : C ⥤ Type w} (p : E ⟶ B) [ChosenPullbacksAlong p] :
    ExponentiableMorphism p :=
  ⟨diagramDependentProduct p,
    chosenPullbackDependentProductAdjunction p⟩

/-- Every packaged pushforward of a diagram morphism is canonically
isomorphic to the right-Kan-extension dependent product. -/
noncomputable def pushforwardIsoDiagramDependentProduct
    {E B : C ⥤ Type w} (p : E ⟶ B)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    ExponentiableMorphism.pushforward p ≅ diagramDependentProduct p :=
  Adjunction.rightAdjointUniq
    (ExponentiableMorphism.pullbackPushforwardAdj p)
    (chosenPullbackDependentProductAdjunction p)

/-- The pushforward comparison preserves dependent coevaluation. -/
@[reassoc]
theorem unit_pushforwardIsoDiagramDependentProduct_hom
    {E B : C ⥤ Type w} (p : E ⟶ B)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    (ExponentiableMorphism.pullbackPushforwardAdj p).unit ≫
        (ChosenPullbacksAlong.pullback p).whiskerLeft
          (pushforwardIsoDiagramDependentProduct p).hom =
      (chosenPullbackDependentProductAdjunction p).unit := by
  rw [pushforwardIsoDiagramDependentProduct,
    Adjunction.unit_rightAdjointUniq_hom]

/-- The pushforward comparison preserves dependent evaluation. -/
@[reassoc]
theorem pushforwardIsoDiagramDependentProduct_hom_counit
    {E B : C ⥤ Type w} (p : E ⟶ B)
    [ChosenPullbacksAlong p] [ExponentiableMorphism p] :
    Functor.whiskerRight
        (pushforwardIsoDiagramDependentProduct p).hom
        (ChosenPullbacksAlong.pullback p) ≫
        (chosenPullbackDependentProductAdjunction p).counit =
      (ExponentiableMorphism.pullbackPushforwardAdj p).counit := by
  rw [pushforwardIsoDiagramDependentProduct,
    Adjunction.rightAdjointUniq_hom_counit]

/-- The packaged pushforward of an identity factors canonically through
the identity law for diagram dependent products. -/
noncomputable def pushforwardIdViaDependentProduct
    (B : C ⥤ Type w) [ChosenPullbacksAlong (𝟙 B)]
    [ExponentiableMorphism (𝟙 B)] :
    ExponentiableMorphism.pushforward (𝟙 B) ≅ 𝟭 (Over B) :=
  pushforwardIsoDiagramDependentProduct (𝟙 B) ≪≫
    diagramDependentProductIdIso B

/-- The packaged pushforward of a composite factors canonically through
the composition law for diagram dependent products. -/
noncomputable def pushforwardCompViaDependentProduct
    {E B A : C ⥤ Type w} (p : E ⟶ B) (q : B ⟶ A)
    [ChosenPullbacksAlong p] [ChosenPullbacksAlong q]
    [ChosenPullbacksAlong (p ≫ q)]
    [ExponentiableMorphism p] [ExponentiableMorphism q]
    [ExponentiableMorphism (p ≫ q)] :
    ExponentiableMorphism.pushforward (p ≫ q) ≅
      ExponentiableMorphism.pushforward p ⋙
        ExponentiableMorphism.pushforward q :=
  pushforwardIsoDiagramDependentProduct (p ≫ q) ≪≫
    diagramDependentProductCompIso p q ≪≫
    Functor.isoWhiskerRight
      (pushforwardIsoDiagramDependentProduct p).symm
      (diagramDependentProduct q) ≪≫
    Functor.isoWhiskerLeft (ExponentiableMorphism.pushforward p)
      (pushforwardIsoDiagramDependentProduct q).symm

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.diagramExponentiableMorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms diagramExponentiableMorphism

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.pushforwardIsoDiagramDependentProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pushforwardIsoDiagramDependentProduct

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.pushforwardCompViaDependentProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pushforwardCompViaDependentProduct

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.unit_pushforwardIsoDiagramDependentProduct_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unit_pushforwardIsoDiagramDependentProduct_hom

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.pushforwardIsoDiagramDependentProduct_hom_counit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pushforwardIsoDiagramDependentProduct_hom_counit

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.unit_pushforwardIsoDiagramDependentProduct_hom_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unit_pushforwardIsoDiagramDependentProduct_hom_assoc

/-- info: 'MinervaOrder.FunctorToTypesExponentiable.pushforwardIsoDiagramDependentProduct_hom_counit_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pushforwardIsoDiagramDependentProduct_hom_counit_assoc

end FunctorToTypesExponentiable

end MinervaOrder
