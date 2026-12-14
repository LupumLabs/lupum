/-
Categorical world reindexing.

This module lifts the order adjunction from `WorldReindexing` to
Type-valued world diagrams. The left adjoint is precomposition with
canonical world inverse image; the right adjoint is semantic
reindexing by direct image. Essential surjectivity makes the counit an
isomorphism. Stable Frobenius and dependent-product preservation remain
separate obligations; `WorldReindexingFrobenius` discharges the former.
-/
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import MinervaOrder.WorldReindexing

namespace MinervaOrder

namespace WorldReindexingCategory

open CategoryTheory

universe u

variable {α β : Type*}

/-- Type-valued covariant diagrams on finite Hoare worlds. -/
abbrev WorldDiagram (α : Type*) [Preorder α] [Finite α] :=
  WorldReindexing.World α ⥤ Type u

/-- The world map as a functor between its thin categories. -/
def worldMapFunctor [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) :
    WorldReindexing.World α ⥤ WorldReindexing.World β :=
  (WorldReindexing.worldMap_galoisConnection f).monotone_l.functor

/-- Canonical world inverse image as a functor between thin categories. -/
def worldPreimageFunctor [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) :
    WorldReindexing.World β ⥤ WorldReindexing.World α :=
  (WorldReindexing.worldMap_galoisConnection f).monotone_u.functor

/-- The base-category adjunction induced by lower-set direct and inverse image. -/
def worldBaseAdjunction [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) : worldMapFunctor f ⊣ worldPreimageFunctor f := by
  exact (WorldReindexing.worldMap_galoisConnection f).adjunction

/-- Semantic reindexing is precomposition with the direct-image world map. -/
def worldReindex [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) : WorldDiagram β ⥤ WorldDiagram α :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (worldMapFunctor f)

/-- The canonical left adjoint is precomposition with world inverse image. -/
def worldPush [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) : WorldDiagram α ⥤ WorldDiagram β :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (worldPreimageFunctor f)

/-- The order adjunction lifts pointwise to Type-valued world diagrams. -/
def worldDiagramAdjunction [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) : worldPush f ⊣ worldReindex f :=
  (worldBaseAdjunction f).whiskerLeft (Type u)

/-- Essential surjectivity makes every component of the base counit
invertible. -/
theorem worldBaseCounit_isIso [Preorder α] [Preorder β]
    [Finite α] [Finite β] (f : α →o β)
    (h : WorldReindexing.EssentiallySurjective f)
    (target : WorldReindexing.World β) :
    IsIso ((worldBaseAdjunction f).counit.app target) := by
  letI : (worldPreimageFunctor f).Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  letI : (worldPreimageFunctor f).Full :=
    { map_surjective := fun {source target} arrow => by
        have hpreimage :
            WorldReindexing.worldPreimage f source ≤
              WorldReindexing.worldPreimage f target := arrow.le
        have htarget : source ≤ target := by
          rw [← WorldReindexing.worldMap_worldPreimage f h source,
            ← WorldReindexing.worldMap_worldPreimage f h target]
          exact WorldReindexing.lowerMap_mono f.antisymmetrization hpreimage
        exact ⟨homOfLE htarget, Subsingleton.elim _ _⟩ }
  infer_instance

/-- Essential surjectivity is exactly pointwise invertibility of the
base adjunction counit. -/
theorem essentiallySurjective_iff_worldBaseCounit_isIso
    [Preorder α] [Preorder β] [Finite α] [Finite β] (f : α →o β) :
    WorldReindexing.EssentiallySurjective f ↔
      ∀ target, IsIso ((worldBaseAdjunction f).counit.app target) := by
  constructor
  · exact fun h target => worldBaseCounit_isIso f h target
  · intro h
    rw [WorldReindexing.essentiallySurjective_iff_worldMap_worldPreimage]
    intro target
    haveI := h target
    change WorldReindexing.worldMap f
      (WorldReindexing.worldPreimage f target) = target
    exact (asIso ((worldBaseAdjunction f).counit.app target)).to_eq

/-- Essential surjectivity makes the diagram adjunction counit a
natural isomorphism. -/
theorem worldDiagramCounit_isIso [Preorder α] [Preorder β]
    [Finite α] [Finite β] (f : α →o β)
    (h : WorldReindexing.EssentiallySurjective f)
    (target : WorldDiagram.{u} β) :
    IsIso ((worldDiagramAdjunction.{u} f).counit.app target) := by
  haveI : ∀ world,
      IsIso (((worldDiagramAdjunction.{u} f).counit.app target).app world) :=
    fun world => by
      dsimp [worldDiagramAdjunction]
      haveI := worldBaseCounit_isIso f h world
      change IsIso (target.map ((worldBaseAdjunction f).counit.app world))
      infer_instance
  exact NatIso.isIso_of_isIso_app _

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.WorldReindexingCategory.worldDiagramCounit_isIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingCategory.worldDiagramCounit_isIso

/-- info: 'MinervaOrder.WorldReindexingCategory.worldBaseCounit_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingCategory.worldBaseCounit_isIso

/-- info: 'MinervaOrder.WorldReindexingCategory.essentiallySurjective_iff_worldBaseCounit_isIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingCategory.essentiallySurjective_iff_worldBaseCounit_isIso

end WorldReindexingCategory

end MinervaOrder
