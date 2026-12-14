import MinervaOrder.CoherentDependentProducts

/-!
# Extensional identity in coherent comprehension

Identity is a display factorization of the canonical diagonal, with invertible
reflexivity. Substitution of the repeated value context includes the square
comparison for weakening; it does not assume strict equality of reindexings.
-/

namespace MinervaOrder

open CategoryTheory

universe b v u w

variable {B : Type b} [Category.{v} B]

namespace CoherentComprehension

variable {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V)
  {Γ Δ : B} (A : V.Fiber Γ)

abbrev repeatedValue := (V.reindex (K.toCoherentComprehensionData.projection A)).obj A

def diagonal : K.toCoherentComprehensionData.extension A ⟶
    K.toCoherentComprehensionData.extension (K.repeatedValue A) :=
  (K.representation (𝟙 _) (K.repeatedValue A)
    (K.toCoherentComprehensionData.generic A ≫
      (V.identity (K.toCoherentComprehensionData.extension A)).inv.app (K.repeatedValue A))).val

theorem diagonal_projection :
    K.diagonal A ≫ K.toCoherentComprehensionData.projection (K.repeatedValue A) = 𝟙 _ :=
  (K.representation _ _ _).property

def repeatedComparison (σ : Δ ⟶ Γ) :
    K.repeatedValue ((V.reindex σ).obj A) ≅
      (V.reindex (K.toCoherentComprehensionData.extensionMap σ A)).obj (K.repeatedValue A) :=
  (V.squareIso _ _ σ _ (K.cartesian σ A).w).app A

def repeatedMap (σ : Δ ⟶ Γ) :
    K.toCoherentComprehensionData.extension (K.repeatedValue ((V.reindex σ).obj A)) ⟶
      K.toCoherentComprehensionData.extension (K.repeatedValue A) :=
  ((K.display _).map (K.repeatedComparison A σ).hom).left ≫
    K.toCoherentComprehensionData.extensionMap
      (K.toCoherentComprehensionData.extensionMap σ A) (K.repeatedValue A)

end CoherentComprehension

/-- Strong extensional identity, stable under the actual repeated-context map. -/
structure CoherentExtensionalIdentity
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V) where
  identity : ∀ {Γ : B} (A : V.Fiber Γ),
    V.Fiber (K.toCoherentComprehensionData.extension (K.repeatedValue A))
  reflexivity : ∀ {Γ : B} (A : V.Fiber Γ),
    K.toCoherentComprehensionData.extension A ≅ K.toCoherentComprehensionData.extension (identity A)
  reflexivity_projection : ∀ {Γ : B} (A : V.Fiber Γ),
    (reflexivity A).hom ≫ K.toCoherentComprehensionData.projection (identity A) = K.diagonal A
  comparison : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    (V.reindex (K.repeatedMap A σ)).obj (identity A) ≅ identity ((V.reindex σ).obj A)
  reflexivity_substitution : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    K.toCoherentComprehensionData.extensionMap σ A ≫ (reflexivity A).hom =
      (reflexivity ((V.reindex σ).obj A)).hom ≫
        ((K.display _).map (comparison σ A).inv).left ≫
        K.toCoherentComprehensionData.extensionMap (K.repeatedMap A σ) (identity A)

end MinervaOrder

/-- info: 'MinervaOrder.CoherentComprehension.repeatedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehension.repeatedValue

/-- info: 'MinervaOrder.CoherentComprehension.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehension.diagonal

/-- info: 'MinervaOrder.CoherentComprehension.diagonal_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehension.diagonal_projection

/-- info: 'MinervaOrder.CoherentComprehension.repeatedComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehension.repeatedComparison

/-- info: 'MinervaOrder.CoherentComprehension.repeatedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehension.repeatedMap

/-- info: 'MinervaOrder.CoherentExtensionalIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentExtensionalIdentity
