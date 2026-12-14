import MinervaOrder.CoherentIndexedCategory
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.Finite.Defs

/-!
# Stable finite computation products

Stability uses the canonical projection-preserving comparison. Consequently
substitution preserves the introduction rule as well as the projections.
The empty indexing type is included in the same universal property.
-/

namespace MinervaOrder

open CategoryTheory CategoryTheory.Limits

universe b v u w

variable {B : Type b} [Category.{v} B]

structure CoherentFiniteProducts (D : CoherentIndexedCategory.{b, v, u, w} B) where
  product : ∀ {Γ : B} (I : Type w) [Finite I], (I → D.Fiber Γ) → D.Fiber Γ
  projection : ∀ {Γ : B} {I : Type w} [Finite I] (X : I → D.Fiber Γ) (i : I),
    product I X ⟶ X i
  isLimit : ∀ {Γ : B} {I : Type w} [Finite I] (X : I → D.Fiber Γ),
    IsLimit (Fan.mk (product I X) (projection X))
  comparison : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) {I : Type w} [Finite I] (X : I → D.Fiber Γ),
    (D.reindex σ).obj (product I X) ≅ product I (fun i => (D.reindex σ).obj (X i))
  comparison_projection : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) {I : Type w} [Finite I]
      (X : I → D.Fiber Γ) (i : I),
    (comparison σ X).hom ≫ projection (fun j => (D.reindex σ).obj (X j)) i =
      (D.reindex σ).map (projection X i)

namespace CoherentFiniteProducts

variable {D : CoherentIndexedCategory.{b, v, u, w} B} (P : CoherentFiniteProducts D)
  {Γ Δ : B} {I : Type w} [Finite I] {X : I → D.Fiber Γ} {Y : D.Fiber Γ}

def lift (f : ∀ i, Y ⟶ X i) : Y ⟶ P.product I X :=
  (P.isLimit X).lift (Fan.mk Y f)

theorem lift_projection (f : ∀ i, Y ⟶ X i) (i : I) :
    P.lift f ≫ P.projection X i = f i :=
  (P.isLimit X).fac (Fan.mk Y f) ⟨i⟩

theorem hom_ext {f g : Y ⟶ P.product I X}
    (h : ∀ i, f ≫ P.projection X i = g ≫ P.projection X i) : f = g :=
  (P.isLimit X).hom_ext (fun i => h i.as)

theorem lift_eta (f : Y ⟶ P.product I X) :
    P.lift (fun i => f ≫ P.projection X i) = f :=
  P.hom_ext (fun i => P.lift_projection _ i)

def homEquiv : (Y ⟶ P.product I X) ≃ (∀ i, Y ⟶ X i) where
  toFun f i := f ≫ P.projection X i
  invFun := P.lift
  left_inv := P.lift_eta
  right_inv f := funext (P.lift_projection f)

theorem reindex_lift (σ : Δ ⟶ Γ) (f : ∀ i, Y ⟶ X i) :
    (D.reindex σ).map (P.lift f) ≫ (P.comparison σ X).hom =
      P.lift (fun i => (D.reindex σ).map (f i)) := by
  apply P.hom_ext
  intro i
  rw [Category.assoc, P.comparison_projection, ← Functor.map_comp,
    P.lift_projection, P.lift_projection]

def map {Z : I → D.Fiber Γ} (f : ∀ i, X i ⟶ Z i) :
    P.product I X ⟶ P.product I Z :=
  P.lift (fun i => P.projection X i ≫ f i)

theorem map_projection {Z : I → D.Fiber Γ} (f : ∀ i, X i ⟶ Z i) (i : I) :
    P.map f ≫ P.projection Z i = P.projection X i ≫ f i :=
  P.lift_projection _ i

theorem comparison_identity :
    (P.comparison (𝟙 Γ) X).hom ≫ P.map (fun i => (D.identity Γ).hom.app (X i)) =
      (D.identity Γ).hom.app (P.product I X) := by
  apply P.hom_ext
  intro i
  rw [Category.assoc, P.map_projection, ← Category.assoc, P.comparison_projection]
  exact (D.identity Γ).hom.naturality (P.projection X i)

theorem comparison_composition {Ξ : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ)
    (Z : I → D.Fiber Ξ) :
    (P.comparison (σ ≫ τ) Z).hom ≫
        P.map (fun i => (D.composition σ τ).hom.app (Z i)) =
      (D.composition σ τ).hom.app (P.product I Z) ≫
        (D.reindex σ).map ((P.comparison τ Z).hom) ≫
        (P.comparison σ (fun i => (D.reindex τ).obj (Z i))).hom := by
  apply P.hom_ext
  intro i
  rw [Category.assoc, P.map_projection, ← Category.assoc, P.comparison_projection]
  erw [Category.assoc, Category.assoc, P.comparison_projection,
    ← Functor.map_comp, P.comparison_projection]
  exact (D.composition σ τ).hom.naturality (P.projection Z i)

end CoherentFiniteProducts

end MinervaOrder

/-- info: 'MinervaOrder.CoherentFiniteProducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts

/-- info: 'MinervaOrder.CoherentFiniteProducts.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.lift

/-- info: 'MinervaOrder.CoherentFiniteProducts.lift_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.lift_projection

/-- info: 'MinervaOrder.CoherentFiniteProducts.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.hom_ext

/-- info: 'MinervaOrder.CoherentFiniteProducts.lift_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.lift_eta

/-- info: 'MinervaOrder.CoherentFiniteProducts.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.homEquiv

/-- info: 'MinervaOrder.CoherentFiniteProducts.reindex_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.reindex_lift

/-- info: 'MinervaOrder.CoherentFiniteProducts.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.map

/-- info: 'MinervaOrder.CoherentFiniteProducts.map_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.map_projection

/-- info: 'MinervaOrder.CoherentFiniteProducts.comparison_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.comparison_identity

/-- info: 'MinervaOrder.CoherentFiniteProducts.comparison_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentFiniteProducts.comparison_composition
