import MinervaOrder.CoherentComprehension
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Dependent computation products in coherent indexing

Beck–Chevalley is required for the canonical mate of the chosen comprehension
square. An arbitrary isomorphism between the two endpoint functors would not
satisfy this contract. Introduction, elimination, and their beta/eta laws are
the hom equivalence and triangles of the specified adjunction.
-/

namespace MinervaOrder

open CategoryTheory

universe b v u w u' w'

variable {B : Type b} [Category.{v} B]

namespace CoherentIndexedCategory

variable (D : CoherentIndexedCategory.{b, v, u, w} B)

/-- The square comparison is assembled from the indexed compositor. -/
def squareIso {P Q Γ Δ : B} (p : P ⟶ Γ) (q : Q ⟶ Δ)
    (σ : Δ ⟶ Γ) (τ : Q ⟶ P) (h : q ≫ σ = τ ≫ p) :
    D.reindex σ ⋙ D.reindex q ≅ D.reindex p ⋙ D.reindex τ :=
  (D.composition q σ).symm ≪≫ eqToIso (congrArg D.reindex h) ≪≫ D.composition τ p

end CoherentIndexedCategory

/-- Chosen right adjoints along the actual comprehension projections. -/
structure CoherentDependentProductData
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V)
    (D : CoherentIndexedCategory.{b, v, u', w'} B) where
  pi : ∀ {Γ : B} (A : V.Fiber Γ),
    D.Fiber (K.toCoherentComprehensionData.extension A) ⥤ D.Fiber Γ
  adjunction : ∀ {Γ : B} (A : V.Fiber Γ),
    D.reindex (K.toCoherentComprehensionData.projection A) ⊣ pi A

namespace CoherentDependentProductData

variable {V : CoherentIndexedCategory.{b, v, u, w} B} {K : CoherentComprehension V}
  {D : CoherentIndexedCategory.{b, v, u', w'} B}
  (P : CoherentDependentProductData K D) {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ)

def beckChevalley :
    P.pi A ⋙ D.reindex σ ⟶
      D.reindex (K.toCoherentComprehensionData.extensionMap σ A) ⋙
        P.pi ((V.reindex σ).obj A) :=
  (mateEquiv (P.adjunction A) (P.adjunction ((V.reindex σ).obj A))
    (TwoSquare.mk _ _ _ _ (D.squareIso
      (K.toCoherentComprehensionData.projection A)
      (K.toCoherentComprehensionData.projection ((V.reindex σ).obj A)) σ
      (K.toCoherentComprehensionData.extensionMap σ A) (K.cartesian σ A).w).hom)).natTrans

theorem beckChevalley_counit (X : D.Fiber (K.toCoherentComprehensionData.extension A)) :
    (D.reindex (K.toCoherentComprehensionData.projection ((V.reindex σ).obj A))).map
        ((P.beckChevalley σ A).app X) ≫
        (P.adjunction ((V.reindex σ).obj A)).counit.app
          ((D.reindex (K.toCoherentComprehensionData.extensionMap σ A)).obj X) =
      (D.squareIso _ _ σ _ (K.cartesian σ A).w).hom.app ((P.pi A).obj X) ≫
        (D.reindex (K.toCoherentComprehensionData.extensionMap σ A)).map
          ((P.adjunction A).counit.app X) :=
  mateEquiv_counit (P.adjunction A) (P.adjunction ((V.reindex σ).obj A)) _ X

theorem beckChevalley_unit (X : D.Fiber Γ) :
    (D.reindex σ).map ((P.adjunction A).unit.app X) ≫
        (P.beckChevalley σ A).app
          ((D.reindex (K.toCoherentComprehensionData.projection A)).obj X) =
      (P.adjunction ((V.reindex σ).obj A)).unit.app ((D.reindex σ).obj X) ≫
        (P.pi ((V.reindex σ).obj A)).map
          ((D.squareIso _ _ σ _ (K.cartesian σ A).w).hom.app X) :=
  unit_mateEquiv (P.adjunction A) (P.adjunction ((V.reindex σ).obj A)) _ X

end CoherentDependentProductData

/-- Right Beck–Chevalley means invertibility of the canonical mate. -/
structure CoherentDependentProducts
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V)
    (D : CoherentIndexedCategory.{b, v, u', w'} B)
    extends CoherentDependentProductData K D where
  beckChevalleyIso : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    pi A ⋙ D.reindex σ ≅
      D.reindex (K.toCoherentComprehensionData.extensionMap σ A) ⋙ pi ((V.reindex σ).obj A)
  beckChevalleyIso_hom : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    (beckChevalleyIso σ A).hom = toCoherentDependentProductData.beckChevalley σ A

end MinervaOrder

/-- info: 'MinervaOrder.CoherentIndexedCategory.squareIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.squareIso

/-- info: 'MinervaOrder.CoherentDependentProductData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentDependentProductData

/-- info: 'MinervaOrder.CoherentDependentProductData.beckChevalley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentDependentProductData.beckChevalley

/-- info: 'MinervaOrder.CoherentDependentProductData.beckChevalley_counit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentDependentProductData.beckChevalley_counit

/-- info: 'MinervaOrder.CoherentDependentProductData.beckChevalley_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentDependentProductData.beckChevalley_unit

/-- info: 'MinervaOrder.CoherentDependentProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentDependentProducts
