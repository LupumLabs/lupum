import MinervaOrder.CoherentDependentProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.Finite.Defs

/-!
# Stable finite value coproducts with value and computation branch elimination

The branch bijections are for arbitrary domains and codomains over the sum
context. Their forward maps must be restriction along the actual injections.
In particular the nullary case is required, rather than omitted as a special
case. Substitution squares use the chosen coproduct comparison.
-/

namespace MinervaOrder

open CategoryTheory CategoryTheory.Limits

universe b v u w u' w'

variable {B : Type b} [Category.{v} B]

structure CoherentCoproductData
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V) where
  coproduct : ∀ {Γ : B} (I : Type w) [Finite I], (I → V.Fiber Γ) → V.Fiber Γ
  inclusion : ∀ {Γ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ) (i : I),
    A i ⟶ coproduct I A
  isColimit : ∀ {Γ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ),
    IsColimit (Cofan.mk (coproduct I A) (inclusion A))
  comparison : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) {I : Type w} [Finite I] (A : I → V.Fiber Γ),
    (V.reindex σ).obj (coproduct I A) ≅ coproduct I (fun i => (V.reindex σ).obj (A i))
  comparison_inclusion : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) {I : Type w} [Finite I]
      (A : I → V.Fiber Γ) (i : I),
    (V.reindex σ).map (inclusion A i) ≫ (comparison σ A).hom =
      inclusion (fun j => (V.reindex σ).obj (A j)) i

namespace CoherentCoproductData

variable {V : CoherentIndexedCategory.{b, v, u, w} B} {K : CoherentComprehension V}
  (S : CoherentCoproductData K) {Γ Δ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ)

def desc {Z : V.Fiber Γ} (f : ∀ i, A i ⟶ Z) : S.coproduct I A ⟶ Z :=
  (S.isColimit A).desc (Cofan.mk Z f)

theorem inclusion_desc {Z : V.Fiber Γ} (f : ∀ i, A i ⟶ Z) (i : I) :
    S.inclusion A i ≫ S.desc A f = f i :=
  (S.isColimit A).fac (Cofan.mk Z f) ⟨i⟩

theorem hom_ext {Z : V.Fiber Γ} {f g : S.coproduct I A ⟶ Z}
    (h : ∀ i, S.inclusion A i ≫ f = S.inclusion A i ≫ g) : f = g :=
  (S.isColimit A).hom_ext (fun i => h i.as)

def map {A' : I → V.Fiber Γ} (f : ∀ i, A i ⟶ A' i) : S.coproduct I A ⟶ S.coproduct I A' :=
  S.desc A (fun i => f i ≫ S.inclusion A' i)

theorem inclusion_map {A' : I → V.Fiber Γ} (f : ∀ i, A i ⟶ A' i) (i : I) :
    S.inclusion A i ≫ S.map A f = f i ≫ S.inclusion A' i := S.inclusion_desc A _ i

theorem inclusion_comparison_inv (σ : Δ ⟶ Γ) (i : I) :
    S.inclusion (fun j => (V.reindex σ).obj (A j)) i ≫ (S.comparison σ A).inv =
      (V.reindex σ).map (S.inclusion A i) := by
  rw [← S.comparison_inclusion σ A i, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem reindex_hom_ext (σ : Δ ⟶ Γ) {Z : V.Fiber Δ}
    {f g : (V.reindex σ).obj (S.coproduct I A) ⟶ Z}
    (h : ∀ i, (V.reindex σ).map (S.inclusion A i) ≫ f =
      (V.reindex σ).map (S.inclusion A i) ≫ g) : f = g := by
  apply (cancel_epi (S.comparison σ A).inv).mp
  apply S.hom_ext
  intro i
  rw [← Category.assoc, S.inclusion_comparison_inv, ← Category.assoc, S.inclusion_comparison_inv]
  exact h i

theorem comparison_identity :
    (S.comparison (𝟙 Γ) A).hom ≫
        S.map (fun i => (V.reindex (𝟙 Γ)).obj (A i)) (fun i => (V.identity Γ).hom.app (A i)) =
      (V.identity Γ).hom.app (S.coproduct I A) := by
  apply S.reindex_hom_ext A (𝟙 Γ)
  intro i
  rw [← Category.assoc, S.comparison_inclusion, S.inclusion_map]
  exact ((V.identity Γ).hom.naturality (S.inclusion A i)).symm

theorem comparison_composition {Ξ : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ) (T : I → V.Fiber Ξ) :
    (S.comparison (σ ≫ τ) T).hom ≫
        S.map (fun i => (V.reindex (σ ≫ τ)).obj (T i))
          (fun i => (V.composition σ τ).hom.app (T i)) =
      (V.composition σ τ).hom.app (S.coproduct I T) ≫
        (V.reindex σ).map (S.comparison τ T).hom ≫
        (S.comparison σ (fun i => (V.reindex τ).obj (T i))).hom := by
  apply S.reindex_hom_ext T (σ ≫ τ)
  intro i
  rw [← Category.assoc, S.comparison_inclusion, S.inclusion_map]
  erw [← Category.assoc, ← Category.assoc,
    (V.composition σ τ).hom.naturality (S.inclusion T i)]
  simp only [Functor.comp_map, Category.assoc]
  apply congrArg (fun f => (V.composition σ τ).hom.app (T i) ≫ f)
  erw [← Category.assoc, ← Functor.map_comp, S.comparison_inclusion, S.comparison_inclusion]
  rfl

def branch (i : I) : K.toCoherentComprehensionData.extension (A i) ⟶
    K.toCoherentComprehensionData.extension (S.coproduct I A) :=
  ((K.display Γ).map (S.inclusion A i)).left

def contextMap (σ : Δ ⟶ Γ) :
    K.toCoherentComprehensionData.extension (S.coproduct I (fun i => (V.reindex σ).obj (A i))) ⟶
      K.toCoherentComprehensionData.extension (S.coproduct I A) :=
  ((K.display Δ).map (S.comparison σ A).inv).left ≫
    K.toCoherentComprehensionData.extensionMap σ (S.coproduct I A)

end CoherentCoproductData

structure CoherentCoproducts
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V)
    (D : CoherentIndexedCategory.{b, v, u', w'} B)
    extends CoherentCoproductData K where
  branch_substitution : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ) {I : Type w} [Finite I]
      (A : I → V.Fiber Γ) (i : I),
    toCoherentCoproductData.branch (fun j => (V.reindex σ).obj (A j)) i ≫
        toCoherentCoproductData.contextMap A σ =
      K.toCoherentComprehensionData.extensionMap σ (A i) ≫ toCoherentCoproductData.branch A i
  valueBranches : ∀ {Γ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ)
      (X Y : V.Fiber (K.toCoherentComprehensionData.extension (coproduct I A))),
    (X ⟶ Y) ≃ (∀ i, (V.reindex (toCoherentCoproductData.branch A i)).obj X ⟶
      (V.reindex (toCoherentCoproductData.branch A i)).obj Y)
  valueBranches_apply : ∀ {Γ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ)
      (X Y : V.Fiber (K.toCoherentComprehensionData.extension (coproduct I A))) (f : X ⟶ Y) (i : I),
    valueBranches A X Y f i = (V.reindex (toCoherentCoproductData.branch A i)).map f
  computationBranches : ∀ {Γ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ)
      (X Y : D.Fiber (K.toCoherentComprehensionData.extension (coproduct I A))),
    (X ⟶ Y) ≃ (∀ i, (D.reindex (toCoherentCoproductData.branch A i)).obj X ⟶
      (D.reindex (toCoherentCoproductData.branch A i)).obj Y)
  computationBranches_apply : ∀ {Γ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ)
      (X Y : D.Fiber (K.toCoherentComprehensionData.extension (coproduct I A))) (f : X ⟶ Y) (i : I),
    computationBranches A X Y f i = (D.reindex (toCoherentCoproductData.branch A i)).map f

namespace CoherentCoproducts

variable {V : CoherentIndexedCategory.{b, v, u, w} B} {K : CoherentComprehension V}
  {D : CoherentIndexedCategory.{b, v, u', w'} B} (S : CoherentCoproducts K D)
  {Γ Δ : B} {I : Type w} [Finite I] (A : I → V.Fiber Γ) (σ : Δ ⟶ Γ)

def branchComparison (i : I) :
    D.reindex (S.toCoherentCoproductData.contextMap A σ) ⋙
        D.reindex (S.toCoherentCoproductData.branch (fun j => (V.reindex σ).obj (A j)) i) ≅
      D.reindex (S.toCoherentCoproductData.branch A i) ⋙
        D.reindex (K.toCoherentComprehensionData.extensionMap σ (A i)) :=
  D.squareIso _ _ _ _ (S.branch_substitution σ A i)

theorem computationBranches_reindex
    {X Y : D.Fiber (K.toCoherentComprehensionData.extension (S.coproduct I A))} (f : X ⟶ Y)
    (i : I) :
    S.computationBranches (fun j => (V.reindex σ).obj (A j)) _ _
        ((D.reindex (S.toCoherentCoproductData.contextMap A σ)).map f) i ≫
        (S.branchComparison A σ i).hom.app Y =
      (S.branchComparison A σ i).hom.app X ≫
        (D.reindex (K.toCoherentComprehensionData.extensionMap σ (A i))).map
          (S.computationBranches A X Y f i) := by
  rw [S.computationBranches_apply, S.computationBranches_apply]
  exact (S.branchComparison A σ i).hom.naturality f

set_option backward.isDefEq.respectTransparency false in
theorem computationGlue_reindex
    {X Y : D.Fiber (K.toCoherentComprehensionData.extension (S.coproduct I A))}
    (f : ∀ i, (D.reindex (S.toCoherentCoproductData.branch A i)).obj X ⟶
      (D.reindex (S.toCoherentCoproductData.branch A i)).obj Y) :
    (D.reindex (S.toCoherentCoproductData.contextMap A σ)).map
        ((S.computationBranches A X Y).symm f) =
      (S.computationBranches (fun j => (V.reindex σ).obj (A j)) _ _).symm
        (fun i => (S.branchComparison A σ i).hom.app X ≫
          (D.reindex (K.toCoherentComprehensionData.extensionMap σ (A i))).map (f i) ≫
          (S.branchComparison A σ i).inv.app Y) := by
  apply (S.computationBranches (fun j => (V.reindex σ).obj (A j)) _ _).injective
  rw [Equiv.apply_symm_apply]
  funext i
  have h := S.computationBranches_reindex A σ ((S.computationBranches A X Y).symm f) i
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg (fun k => k ≫ (S.branchComparison A σ i).inv.app Y) h
  simp only [Category.assoc, Iso.hom_inv_id_app] at h'
  exact (Category.comp_id _).symm.trans h'

/-- The same branch contract applied to the value indexing. -/
def valueOnly : CoherentCoproducts K V where
  toCoherentCoproductData := S.toCoherentCoproductData
  branch_substitution := S.branch_substitution
  valueBranches := S.valueBranches
  valueBranches_apply := S.valueBranches_apply
  computationBranches := S.valueBranches
  computationBranches_apply := S.valueBranches_apply

end CoherentCoproducts

end MinervaOrder

/-- info: 'MinervaOrder.CoherentCoproductData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData

/-- info: 'MinervaOrder.CoherentCoproductData.desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.desc

/-- info: 'MinervaOrder.CoherentCoproductData.inclusion_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.inclusion_desc

/-- info: 'MinervaOrder.CoherentCoproductData.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.hom_ext

/-- info: 'MinervaOrder.CoherentCoproductData.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.map

/-- info: 'MinervaOrder.CoherentCoproductData.inclusion_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.inclusion_map

/-- info: 'MinervaOrder.CoherentCoproductData.inclusion_comparison_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.inclusion_comparison_inv

/-- info: 'MinervaOrder.CoherentCoproductData.reindex_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.reindex_hom_ext

/-- info: 'MinervaOrder.CoherentCoproductData.comparison_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.comparison_identity

/-- info: 'MinervaOrder.CoherentCoproductData.comparison_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.comparison_composition

/-- info: 'MinervaOrder.CoherentCoproductData.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.branch

/-- info: 'MinervaOrder.CoherentCoproductData.contextMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproductData.contextMap

/-- info: 'MinervaOrder.CoherentCoproducts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproducts

/-- info: 'MinervaOrder.CoherentCoproducts.branchComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproducts.branchComparison

/-- info: 'MinervaOrder.CoherentCoproducts.computationBranches_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproducts.computationBranches_reindex

/-- info: 'MinervaOrder.CoherentCoproducts.computationGlue_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproducts.computationGlue_reindex

/-- info: 'MinervaOrder.CoherentCoproducts.valueOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentCoproducts.valueOnly
