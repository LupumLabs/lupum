import MinervaOrder.CoherentDependentProducts

/-!
# Strong dependent value sums

The strength is the comprehension map induced by the sum adjunction's unit,
not an arbitrary isomorphism of total spaces. Substitution preserves both
adjoint transposition and this strength. Invertible strength then supports
elimination into value and computation families over the whole sum context.
-/

namespace MinervaOrder

open CategoryTheory

universe b v u w

variable {B : Type b} [Category.{v} B]

structure CoherentStrongSumData
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V) where
  sigma : ∀ {Γ : B} (A : V.Fiber Γ),
    V.Fiber (K.toCoherentComprehensionData.extension A) ⥤ V.Fiber Γ
  adjunction : ∀ {Γ : B} (A : V.Fiber Γ),
    sigma A ⊣ V.reindex (K.toCoherentComprehensionData.projection A)

namespace CoherentStrongSumData

variable {V : CoherentIndexedCategory.{b, v, u, w} B} {K : CoherentComprehension V}
  (S : CoherentStrongSumData K) {Γ : B} (A : V.Fiber Γ)
  (T : V.Fiber (K.toCoherentComprehensionData.extension A))

/-- The canonical map from a two-entry telescope into its dependent sum display. -/
def strength : K.toCoherentComprehensionData.extension T ⟶
    K.toCoherentComprehensionData.extension ((S.sigma A).obj T) :=
  (K.representation
    (K.toCoherentComprehensionData.projection T ≫ K.toCoherentComprehensionData.projection A)
    ((S.sigma A).obj T)
    (K.toCoherentComprehensionData.generic T ≫
      (V.reindex (K.toCoherentComprehensionData.projection T)).map ((S.adjunction A).unit.app T) ≫
      (V.composition (K.toCoherentComprehensionData.projection T)
        (K.toCoherentComprehensionData.projection A)).inv.app ((S.sigma A).obj T))).val

theorem strength_projection :
    S.strength A T ≫ K.toCoherentComprehensionData.projection ((S.sigma A).obj T) =
      K.toCoherentComprehensionData.projection T ≫ K.toCoherentComprehensionData.projection A :=
  (K.representation _ _ _).property

end CoherentStrongSumData

structure CoherentStrongSum
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V)
    extends CoherentStrongSumData K where
  strengthIso : ∀ {Γ : B} (A : V.Fiber Γ)
      (T : V.Fiber (K.toCoherentComprehensionData.extension A)),
    K.toCoherentComprehensionData.extension T ≅
      K.toCoherentComprehensionData.extension ((sigma A).obj T)
  strengthIso_hom : ∀ {Γ : B} (A : V.Fiber Γ)
      (T : V.Fiber (K.toCoherentComprehensionData.extension A)),
    (strengthIso A T).hom = toCoherentStrongSumData.strength A T
  comparison : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    sigma A ⋙ V.reindex σ ≅
      V.reindex (K.toCoherentComprehensionData.extensionMap σ A) ⋙ sigma ((V.reindex σ).obj A)
  transpose_reindex : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ)
      (T : V.Fiber (K.toCoherentComprehensionData.extension A)) (Z : V.Fiber Γ)
      (f : (sigma A).obj T ⟶ Z),
    (adjunction ((V.reindex σ).obj A)).homEquiv _ _
        ((comparison σ A).inv.app T ≫ (V.reindex σ).map f) =
      (V.reindex (K.toCoherentComprehensionData.extensionMap σ A)).map
          ((adjunction A).homEquiv _ _ f) ≫
        (V.squareIso _ _ σ _ (K.cartesian σ A).w).inv.app Z
  strength_natural : ∀ {Γ : B} (A : V.Fiber Γ)
      {T T' : V.Fiber (K.toCoherentComprehensionData.extension A)} (f : T ⟶ T'),
    ((K.display _).map f).left ≫ (strengthIso A T').hom =
      (strengthIso A T).hom ≫ ((K.display Γ).map ((sigma A).map f)).left
  strength_substitution : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ)
      (T : V.Fiber (K.toCoherentComprehensionData.extension A)),
    K.toCoherentComprehensionData.extensionMap
        (K.toCoherentComprehensionData.extensionMap σ A) T ≫ (strengthIso A T).hom =
      (strengthIso ((V.reindex σ).obj A)
        ((V.reindex (K.toCoherentComprehensionData.extensionMap σ A)).obj T)).hom ≫
        ((K.display Δ).map ((comparison σ A).inv.app T)).left ≫
        K.toCoherentComprehensionData.extensionMap σ ((sigma A).obj T)

end MinervaOrder

/-- info: 'MinervaOrder.CoherentStrongSumData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentStrongSumData

/-- info: 'MinervaOrder.CoherentStrongSumData.strength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentStrongSumData.strength

/-- info: 'MinervaOrder.CoherentStrongSumData.strength_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentStrongSumData.strength_projection

/-- info: 'MinervaOrder.CoherentStrongSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentStrongSum
