/-
Dependent-product comparison for stable-Frobenius adjunctions.

This module isolates the mate argument from the existence of dependent
products. Given right adjoints to the two pullback functors, stable
Frobenius identifies their composites with the sliced right adjoint.
-/
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.Over.Pullback
import MinervaOrder.FunctorToTypesDependentProduct
import MinervaOrder.WorldReindexingFrobenius

namespace MinervaOrder

namespace WorldReindexingDependentProduct

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace StableFrobenius

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable [HasPullbacks C] [HasPullbacks D]
variable {L : Functor C D} {R : Functor D C}

private noncomputable def isoOfIsIsoProof {X Y : D} (f : X ⟶ Y)
    (h : IsIso f) : X ≅ Y := by
  letI := h
  exact asIso f

/-- The left adjoint induced on the slice over `A`. -/
def slicedLeft (adj : L ⊣ R) (A : D) : Functor (Over (R.obj A)) (Over A) :=
  Over.post L ⋙ Over.map (adj.counit.app A)

/-- Stable Frobenius as a natural comparison between sliced pullback
functors. -/
noncomputable def comparisonNatTrans (adj : L ⊣ R) (A : D)
    (p : Over A) :
    Over.pullback (R.map p.hom) ⋙ slicedLeft adj p.left ⟶
      slicedLeft adj A ⋙ Over.pullback p.hom where
  app B := Over.homMk
    (WorldReindexingFrobenius.StableFrobenius.comparison adj A B p)
    (by
      change WorldReindexingFrobenius.StableFrobenius.comparison
          adj A B p ≫ pullback.snd _ _ =
        L.map (pullback.snd B.hom (R.map p.hom)) ≫
          adj.counit.app p.left
      exact pullback.lift_snd _ _ _)
  naturality B B' g := by
    ext
    change
      L.map (pullback.lift
          (pullback.fst B.hom (R.map p.hom) ≫ g.left)
          (pullback.snd B.hom (R.map p.hom)) _) ≫
        WorldReindexingFrobenius.StableFrobenius.comparison adj A B' p =
      WorldReindexingFrobenius.StableFrobenius.comparison adj A B p ≫
        pullback.lift
          (pullback.fst (L.map B.hom ≫ adj.counit.app A) p.hom ≫
            L.map g.left)
          (pullback.snd (L.map B.hom ≫ adj.counit.app A) p.hom) _
    apply pullback.hom_ext
    · simp only [WorldReindexingFrobenius.StableFrobenius.comparison,
        Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, ← L.map_comp]
    · simp only [WorldReindexingFrobenius.StableFrobenius.comparison,
        Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, ← L.map_comp, pullback.lift_snd]

/-- Pointwise stable Frobenius upgrades to a natural isomorphism. -/
noncomputable def comparisonNatIso (adj : L ⊣ R)
    (h : WorldReindexingFrobenius.StableFrobenius.IsStablyFrobenius adj)
    (A : D) (p : Over A) :
    Over.pullback (R.map p.hom) ⋙ slicedLeft adj p.left ≅
      slicedLeft adj A ⋙ Over.pullback p.hom :=
  NatIso.ofComponents
    (fun B ↦ by
      exact Over.isoMk
        (isoOfIsIsoProof
          (WorldReindexingFrobenius.StableFrobenius.comparison adj A B p)
          (h A B p))
        (by
          change WorldReindexingFrobenius.StableFrobenius.comparison
              adj A B p ≫ ((slicedLeft adj A ⋙
                Over.pullback p.hom).obj B).hom =
            ((Over.pullback (R.map p.hom) ⋙
              slicedLeft adj p.left).obj B).hom
          exact Over.w ((comparisonNatTrans adj A p).app B)))
    (fun {B B'} g ↦ by
      change
        ((Over.pullback (R.map p.hom) ⋙ slicedLeft adj p.left).map g) ≫
            (comparisonNatTrans adj A p).app B' =
          (comparisonNatTrans adj A p).app B ≫
            ((slicedLeft adj A ⋙ Over.pullback p.hom).map g)
      exact (comparisonNatTrans adj A p).naturality g)

/-- The right mate of the stable-Frobenius comparison. The adjunction
arguments make the two dependent products explicit. -/
noncomputable def dependentProductComparisonMate (adj : L ⊣ R)
    (A : D) (p : Over A)
    {mappedPi : Functor (Over (R.obj p.left)) (Over (R.obj A))}
    (mappedPiAdj : Over.pullback (R.map p.hom) ⊣ mappedPi)
    {pi : Functor (Over p.left) (Over A)}
    (piAdj : Over.pullback p.hom ⊣ pi) :
    pi ⋙ Over.post R ⟶ Over.post R ⋙ mappedPi := by
  let mappedCompositeAdj :=
    mappedPiAdj.comp (Over.postAdjunctionRight (Y := p.left) adj)
  let compositeAdj :=
    (Over.postAdjunctionRight (Y := A) adj).comp piAdj
  exact conjugateEquiv compositeAdj mappedCompositeAdj
    (comparisonNatTrans adj A p)

/-- Stable Frobenius makes the canonical dependent-product mate invertible. -/
theorem dependentProductComparisonMate_isIso (adj : L ⊣ R)
    (h : WorldReindexingFrobenius.StableFrobenius.IsStablyFrobenius adj)
    (A : D) (p : Over A)
    {mappedPi : Functor (Over (R.obj p.left)) (Over (R.obj A))}
    (mappedPiAdj : Over.pullback (R.map p.hom) ⊣ mappedPi)
    {pi : Functor (Over p.left) (Over A)}
    (piAdj : Over.pullback p.hom ⊣ pi) :
    IsIso (dependentProductComparisonMate adj A p mappedPiAdj piAdj) := by
  letI : IsIso (comparisonNatTrans adj A p) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro B
    change IsIso ((comparisonNatIso adj h A p).hom.app B)
    infer_instance
  dsimp only [dependentProductComparisonMate]
  exact conjugateEquiv_iso _ _ (comparisonNatTrans adj A p)

/-- Stable Frobenius presents the inverse mate in the conventional
preservation direction. -/
noncomputable def dependentProductComparisonIso (adj : L ⊣ R)
    (h : WorldReindexingFrobenius.StableFrobenius.IsStablyFrobenius adj)
    (A : D) (p : Over A)
    {mappedPi : Functor (Over (R.obj p.left)) (Over (R.obj A))}
    (mappedPiAdj : Over.pullback (R.map p.hom) ⊣ mappedPi)
    {pi : Functor (Over p.left) (Over A)}
    (piAdj : Over.pullback p.hom ⊣ pi) :
    Over.post R ⋙ mappedPi ≅ pi ⋙ Over.post R := by
  letI := dependentProductComparisonMate_isIso
    adj h A p mappedPiAdj piAdj
  exact (asIso (dependentProductComparisonMate adj A p mappedPiAdj piAdj)).symm

end StableFrobenius

open FunctorToTypesDependentProduct WorldReindexingCategory

variable {α β : Type*}

/-- Finite Hoare worlds are small at every diagram universe. -/
noncomputable instance smallWorld (γ : Type*) [Preorder γ] [Finite γ] :
    Small.{u} (WorldReindexing.World γ) := by
  letI := Fintype.ofFinite γ
  letI : Small.{u} γ :=
    small_of_injective (Fintype.equivFin γ).injective
  letI : Small.{u} (Antisymmetrization γ (· ≤ ·)) := by
    change Small.{u} (Quotient (AntisymmRel.setoid γ (· ≤ ·)))
    infer_instance
  exact small_of_injective
    (f := fun world : WorldReindexing.World γ =>
      (world : Set (Antisymmetrization γ (· ≤ ·))))
    (by intro left right h; exact SetLike.ext' h)

/-- The canonical dependent-product comparison for any world map. -/
noncomputable def worldDependentProductComparisonMate
    [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) (A : WorldDiagram.{u} β) (p : Over A) :
    diagramDependentProduct p.hom ⋙ Over.post (worldReindex f) ⟶
      Over.post (worldReindex f) ⋙
        diagramDependentProduct ((worldReindex f).map p.hom) :=
  StableFrobenius.dependentProductComparisonMate
    (worldDiagramAdjunction.{u} f) A p
    (pullbackDependentProductAdjunction ((worldReindex f).map p.hom))
    (pullbackDependentProductAdjunction p.hom)

/-- Essential surjectivity makes the canonical world comparison invertible. -/
theorem worldDependentProductComparisonMate_isIso
    [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) (h : WorldReindexing.EssentiallySurjective f)
    (A : WorldDiagram.{u} β) (p : Over A) :
    IsIso (worldDependentProductComparisonMate f A p) :=
  StableFrobenius.dependentProductComparisonMate_isIso
    (worldDiagramAdjunction.{u} f)
    (WorldReindexingFrobenius.worldAdjunction_isStablyFrobenius.{u} f h)
    A p
    (pullbackDependentProductAdjunction ((worldReindex f).map p.hom))
    (pullbackDependentProductAdjunction p.hom)

/-- Admissible world reindexing preserves the canonical dependent products. -/
noncomputable def worldDependentProductComparisonIso
    [Preorder α] [Preorder β] [Finite α] [Finite β]
    (f : α →o β) (h : WorldReindexing.EssentiallySurjective f)
    (A : WorldDiagram.{u} β) (p : Over A) :
    Over.post (worldReindex f) ⋙
        diagramDependentProduct ((worldReindex f).map p.hom) ≅
      diagramDependentProduct p.hom ⋙ Over.post (worldReindex f) :=
  by
    letI := worldDependentProductComparisonMate_isIso f h A p
    exact (asIso (worldDependentProductComparisonMate f A p)).symm

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.WorldReindexingDependentProduct.StableFrobenius.dependentProductComparisonIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingDependentProduct.StableFrobenius.dependentProductComparisonIso

/-- info: 'MinervaOrder.WorldReindexingDependentProduct.worldDependentProductComparisonMate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingDependentProduct.worldDependentProductComparisonMate

/-- info: 'MinervaOrder.WorldReindexingDependentProduct.worldDependentProductComparisonIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingDependentProduct.worldDependentProductComparisonIso

/-- info: 'MinervaOrder.WorldReindexingDependentProduct.StableFrobenius.dependentProductComparisonMate_isIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingDependentProduct.StableFrobenius.dependentProductComparisonMate_isIso

/-- info: 'MinervaOrder.WorldReindexingDependentProduct.worldDependentProductComparisonMate_isIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingDependentProduct.worldDependentProductComparisonMate_isIso

end WorldReindexingDependentProduct

end MinervaOrder
