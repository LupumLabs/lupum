/-
Classification of world reindexing that preserves dependent products.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import MinervaOrder.FunctorToTypesDependentProductExponential
import MinervaOrder.WorldReindexingDependentProduct
import MinervaOrder.WorldReindexingExponentialNecessity

namespace MinervaOrder

namespace WorldReindexingDependentProductClassification

open CategoryTheory CategoryTheory.Limits
open FunctorToTypesDependentProduct
open FunctorToTypesDependentProductExponential
open WorldReindexingCategory WorldReindexingDependentProduct

noncomputable section

universe u

variable {α β : Type u}
variable [Preorder α] [Preorder β] [Finite α] [Finite β]

/-- World reindexing preserves dependent products when every canonical
right mate is invertible. -/
def PreservesDependentProducts (f : α →o β) : Prop :=
  ∀ (A : WorldDiagram.{u} β) (p : Over A),
    IsIso (worldDependentProductComparisonMate f A p)

/-- Essential surjectivity suffices for dependent-product preservation. -/
theorem preservesDependentProducts_of_essentiallySurjective
    (f : α →o β) (h : WorldReindexing.EssentiallySurjective f) :
    PreservesDependentProducts f :=
  fun A p ↦ worldDependentProductComparisonMate_isIso f h A p

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def postStarIso (f : α →o β)
    (X Y : WorldDiagram.{u} β) :
    (Over.post (worldReindex f)).obj ((Over.star X).obj Y) ≅
      (Over.star ((worldReindex f).obj X)).obj ((worldReindex f).obj Y) := by
  letI : (worldReindex f).IsRightAdjoint :=
    (worldDiagramAdjunction.{u} f).isRightAdjoint
  exact Over.isoMk
    (PreservesLimitPair.iso (worldReindex f) X Y)
    (by simp)

/-- An invertible dependent-product mate at a terminal projection induces
the corresponding exponential comparison. -/
noncomputable def exponentialComparisonIsoOfMate
    (f : α →o β) (X Y : WorldDiagram.{u} β)
    [IsIso (worldDependentProductComparisonMate f
      (⊤_ (WorldDiagram.{u} β)) (Over.mk (terminal.from X)))] :
    (worldReindex f).obj
        ((FunctorToTypes.rightAdj.{0} X).obj Y) ≅
      (FunctorToTypes.rightAdj.{0} ((worldReindex f).obj X)).obj
        ((worldReindex f).obj Y) := by
  letI : (worldReindex f).IsRightAdjoint :=
    (worldDiagramAdjunction.{u} f).isRightAdjoint
  let targetTerminal : IsTerminal (⊤_ (WorldDiagram.{u} β)) :=
    terminalIsTerminal
  let sourceTerminal : IsTerminal
      ((worldReindex f).obj (⊤_ (WorldDiagram.{u} β))) :=
    targetTerminal.isTerminalObj (worldReindex f)
  let targetProjection : X ⟶ ⊤_ (WorldDiagram.{u} β) := terminal.from X
  let sourceProjection := (worldReindex f).map targetProjection
  let mateIso := asIso (worldDependentProductComparisonMate f
    (⊤_ (WorldDiagram.{u} β)) (Over.mk targetProjection))
  let dependentProductComparison :=
    mateIso.app ((Over.star X).obj Y) ≪≫
      (diagramDependentProduct sourceProjection).mapIso (postStarIso f X Y)
  let underlyingComparison :=
    (Over.forget ((worldReindex f).obj
      (⊤_ (WorldDiagram.{u} β)))).mapIso dependentProductComparison
  exact
    ((worldReindex f).mapIso
      ((dependentProductExponentialIso targetTerminal targetProjection).app Y)).symm ≪≫
    underlyingComparison ≪≫
    (dependentProductExponentialIso sourceTerminal sourceProjection).app
      ((worldReindex f).obj Y)

/-- Dependent-product preservation forces essential surjectivity. -/
theorem essentiallySurjective_of_preservesDependentProducts
    (f : α →o β) (h : PreservesDependentProducts f) :
    WorldReindexing.EssentiallySurjective f := by
  by_contra hEssentiallySurjective
  obtain ⟨missing, obstruction⟩ :=
    WorldReindexingExponentialNecessity.not_essentiallySurjective_exponential_counterexample
      f hEssentiallySurjective
  letI := h (⊤_ (WorldDiagram.{u} β))
    (Over.mk (terminal.from
      (WorldReindexingExponentialNecessity.targetX f missing)))
  exact obstruction.false
    (exponentialComparisonIsoOfMate f
      (WorldReindexingExponentialNecessity.targetX f missing)
      (WorldReindexingExponentialNecessity.targetY f missing))

/-- World reindexing preserves dependent products exactly for essentially
surjective outcome maps. -/
theorem preservesDependentProducts_iff_essentiallySurjective
    (f : α →o β) :
    PreservesDependentProducts f ↔
      WorldReindexing.EssentiallySurjective f :=
  ⟨essentiallySurjective_of_preservesDependentProducts f,
    preservesDependentProducts_of_essentiallySurjective f⟩

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.WorldReindexingDependentProductClassification.preservesDependentProducts_iff_essentiallySurjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms preservesDependentProducts_iff_essentiallySurjective

/-- info: 'MinervaOrder.WorldReindexingDependentProductClassification.preservesDependentProducts_of_essentiallySurjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms preservesDependentProducts_of_essentiallySurjective

/-- info: 'MinervaOrder.WorldReindexingDependentProductClassification.essentiallySurjective_of_preservesDependentProducts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms essentiallySurjective_of_preservesDependentProducts

end

end WorldReindexingDependentProductClassification

end MinervaOrder
