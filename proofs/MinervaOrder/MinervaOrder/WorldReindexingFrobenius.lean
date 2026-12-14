/-
Stable Frobenius for categorical world reindexing.

The generic comparison is stated for an adjunction between categories
with pullbacks. A pullback-preserving left adjoint with invertible counit
is stably Frobenius. World reindexing satisfies those hypotheses under
essential surjectivity.
-/
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import MinervaOrder.WorldReindexingCategory

namespace MinervaOrder

namespace WorldReindexingFrobenius

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace StableFrobenius

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

private noncomputable def isoOfIsIsoProof {X Y : D} (f : X ⟶ Y)
    (h : IsIso f) : X ≅ Y := by
  letI := h
  exact asIso f

@[simp]
private theorem isoOfIsIsoProof_hom {X Y : D} (f : X ⟶ Y)
    (h : IsIso f) : (isoOfIsIsoProof f h).hom = f := rfl

variable [HasPullbacks C]
variable {L : Functor C D} {R : Functor D C}

/-- The Beck-Chevalley comparison for a pullback along an arbitrary map. -/
noncomputable def comparison [HasPullbacks D] (adj : L ⊣ R) (A : D)
    (B : Over (R.obj A)) (p : Over A) :
    L.obj (pullback B.hom (R.map p.hom)) ⟶
      pullback (L.map B.hom ≫ adj.counit.app A) p.hom :=
  pullback.lift
    (L.map (pullback.fst B.hom (R.map p.hom)))
    (L.map (pullback.snd B.hom (R.map p.hom)) ≫
      adj.counit.app p.left)
    (by
      have counit_naturality :
          L.map (R.map p.hom) ≫ adj.counit.app A =
            adj.counit.app p.left ≫ p.hom := by
        exact adj.counit_naturality p.hom
      calc
        L.map (pullback.fst B.hom (R.map p.hom)) ≫
              L.map B.hom ≫ adj.counit.app A =
            L.map (pullback.fst B.hom (R.map p.hom) ≫ B.hom) ≫
              adj.counit.app A := by
            simp only [L.map_comp, Category.assoc]
        _ = L.map (pullback.snd B.hom (R.map p.hom) ≫
              R.map p.hom) ≫ adj.counit.app A := by
            rw [pullback.condition]
        _ = L.map (pullback.snd B.hom (R.map p.hom)) ≫
              L.map (R.map p.hom) ≫ adj.counit.app A := by
            simp only [L.map_comp, Category.assoc]
        _ = L.map (pullback.snd B.hom (R.map p.hom)) ≫
              (adj.counit.app p.left ≫ p.hom) := by
            exact congrArg
              (fun q ↦ L.map (pullback.snd B.hom (R.map p.hom)) ≫ q)
              counit_naturality
        _ = (L.map (pullback.snd B.hom (R.map p.hom)) ≫
              adj.counit.app p.left) ≫ p.hom := by
            exact (Category.assoc _ _ _).symm)

/-- Stable Frobenius requires every pullback comparison to be invertible. -/
def IsStablyFrobenius [HasPullbacks D] (adj : L ⊣ R) : Prop :=
  ∀ (A : D) (B : Over (R.obj A)) (p : Over A),
    IsIso (comparison adj A B p)

/-- The comparison square is a pullback when the left adjoint preserves
pullbacks and the counit is pointwise invertible. -/
theorem comparisonSquare_isPullback (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L]
    (counitIsIso : ∀ X, IsIso (adj.counit.app X)) (A : D)
    (B : Over (R.obj A)) (p : Over A) :
    IsPullback
      (L.map (pullback.fst B.hom (R.map p.hom)))
      (L.map (pullback.snd B.hom (R.map p.hom)) ≫
        adj.counit.app p.left)
      (L.map B.hom ≫ adj.counit.app A)
      p.hom := by
  have h :=
    (IsPullback.of_hasPullback B.hom (R.map p.hom)).map L
  refine h.of_iso (Iso.refl _) (Iso.refl _)
    (isoOfIsIsoProof _ (counitIsIso p.left))
    (isoOfIsIsoProof _ (counitIsIso A)) ?_ ?_ ?_ ?_
  · simp
  · simp [isoOfIsIsoProof]
  · simp [isoOfIsIsoProof]
  · change L.map (R.map p.hom) ≫ adj.counit.app A =
      adj.counit.app p.left ≫ p.hom
    exact adj.counit_naturality p.hom

/-- A pullback-preserving left adjoint with invertible counit satisfies
stable Frobenius. -/
theorem comparison_isIso (adj : L ⊣ R)
    [HasPullbacks D]
    [PreservesLimitsOfShape WalkingCospan L]
    (counitIsIso : ∀ X, IsIso (adj.counit.app X)) (A : D)
    (B : Over (R.obj A)) (p : Over A) :
    IsIso (comparison adj A B p) := by
  have h := comparisonSquare_isPullback adj counitIsIso A B p
  have comparison_eq : comparison adj A B p = h.isoPullback.hom := by
    apply pullback.hom_ext
    · unfold comparison
      rw [pullback.lift_fst]
      exact h.isoPullback_hom_fst.symm
    · unfold comparison
      rw [pullback.lift_snd]
      exact h.isoPullback_hom_snd.symm
  rw [comparison_eq]
  infer_instance

/-- Pullback preservation and an invertible counit imply stable
Frobenius. -/
theorem isStablyFrobenius (adj : L ⊣ R)
    [HasPullbacks D]
    [PreservesLimitsOfShape WalkingCospan L]
    (counitIsIso : ∀ X, IsIso (adj.counit.app X)) :
    IsStablyFrobenius adj :=
  fun A B p ↦ comparison_isIso adj counitIsIso A B p

end StableFrobenius

open WorldReindexingCategory

variable {α β : Type*}

/-- Essential surjectivity makes categorical world reindexing stably
Frobenius. -/
theorem worldComparison_isIso [Preorder α] [Preorder β]
    [Finite α] [Finite β] (f : α →o β)
    (h : WorldReindexing.EssentiallySurjective f)
    (A : WorldDiagram.{u} β) (B : Over ((worldReindex.{u} f).obj A))
    (p : Over A) :
    IsIso (StableFrobenius.comparison
      (worldDiagramAdjunction.{u} f) A B p) := by
  let counitIsIso : ∀ X, IsIso ((worldDiagramAdjunction.{u} f).counit.app X) :=
    fun X ↦ worldDiagramCounit_isIso f h X
  letI : PreservesLimitsOfShape WalkingCospan (worldPush.{u} f) := by
    dsimp [worldPush]
    infer_instance
  exact StableFrobenius.comparison_isIso
    (worldDiagramAdjunction.{u} f) counitIsIso A B p

/-- Essential surjectivity is a sufficient, order-level witness for
stable Frobenius of the world-diagram adjunction. -/
theorem worldAdjunction_isStablyFrobenius [Preorder α] [Preorder β]
    [Finite α] [Finite β] (f : α →o β)
    (h : WorldReindexing.EssentiallySurjective f) :
    StableFrobenius.IsStablyFrobenius (worldDiagramAdjunction.{u} f) :=
  fun A B p ↦ worldComparison_isIso f h A B p

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.WorldReindexingFrobenius.worldAdjunction_isStablyFrobenius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingFrobenius.worldAdjunction_isStablyFrobenius

/-- info: 'MinervaOrder.WorldReindexingFrobenius.StableFrobenius.comparisonSquare_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingFrobenius.StableFrobenius.comparisonSquare_isPullback

/-- info: 'MinervaOrder.WorldReindexingFrobenius.StableFrobenius.comparison_isIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingFrobenius.StableFrobenius.comparison_isIso

/-- info: 'MinervaOrder.WorldReindexingFrobenius.StableFrobenius.isStablyFrobenius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingFrobenius.StableFrobenius.isStablyFrobenius

/-- info: 'MinervaOrder.WorldReindexingFrobenius.worldComparison_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.WorldReindexingFrobenius.worldComparison_isIso

end WorldReindexingFrobenius

end MinervaOrder
