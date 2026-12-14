import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Coherent indexing over an ordinary category

The substitution functors have specified invertible identity and composition
comparisons. The unit and associativity equations include the transports of
base arrows: no definitional strictness of the base category is assumed.
This is the indexed-category part of the coherent dCBPV-minus contract, not
the complete model (which additionally needs comprehension and type formers).
-/

namespace MinervaOrder

open CategoryTheory

universe b v u w u' w'

/-- Contravariant indexing, with the component form of pseudofunctor coherence. -/
structure CoherentIndexedCategory (B : Type b) [Category.{v} B] where
  Fiber : B → Type u
  [category : ∀ Γ, Category.{w} (Fiber Γ)]
  reindex : {Δ Γ : B} → (Δ ⟶ Γ) → Fiber Γ ⥤ Fiber Δ
  identity : ∀ Γ, reindex (𝟙 Γ) ≅ 𝟭 (Fiber Γ)
  composition : ∀ {Δ Γ Ξ : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ),
    reindex (σ ≫ τ) ≅ reindex τ ⋙ reindex σ
  identity_left : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) (A : Fiber Γ),
    (composition (𝟙 Δ) σ).hom.app A ≫ (identity Δ).hom.app ((reindex σ).obj A) =
      eqToHom (congrArg (fun f => (reindex f).obj A) (Category.id_comp σ))
  identity_right : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) (A : Fiber Γ),
    (composition σ (𝟙 Γ)).hom.app A ≫ (reindex σ).map ((identity Γ).hom.app A) =
      eqToHom (congrArg (fun f => (reindex f).obj A) (Category.comp_id σ))
  associativity : ∀ {Δ Γ Ξ Ω : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ) (υ : Ξ ⟶ Ω)
      (A : Fiber Ω),
    (composition σ (τ ≫ υ)).hom.app A ≫ (reindex σ).map ((composition τ υ).hom.app A) =
      eqToHom (congrArg (fun f => (reindex f).obj A) (Category.assoc σ τ υ).symm) ≫
        (composition (σ ≫ τ) υ).hom.app A ≫
        (composition σ τ).hom.app ((reindex υ).obj A)

attribute [instance] CoherentIndexedCategory.category

variable {B : Type b} [Category.{v} B]

/-- An indexed functor preserves the chosen substitution comparisons coherently. -/
structure CoherentIndexedFunctor
    (V : CoherentIndexedCategory.{b, v, u, w} B)
    (D : CoherentIndexedCategory.{b, v, u', w'} B) where
  app : ∀ Γ, V.Fiber Γ ⥤ D.Fiber Γ
  comparison : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ),
    app Γ ⋙ D.reindex σ ≅ V.reindex σ ⋙ app Δ
  identity : ∀ (Γ : B) (A : V.Fiber Γ),
    (comparison (𝟙 Γ)).hom.app A ≫ (app Γ).map ((V.identity Γ).hom.app A) =
      (D.identity Γ).hom.app ((app Γ).obj A)
  composition : ∀ {Δ Γ Ξ : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ) (A : V.Fiber Ξ),
    (comparison (σ ≫ τ)).hom.app A ≫ (app Δ).map ((V.composition σ τ).hom.app A) =
      (D.composition σ τ).hom.app ((app Ξ).obj A) ≫
        (D.reindex σ).map ((comparison τ).hom.app A) ≫
        (comparison σ).hom.app ((V.reindex τ).obj A)

/-- Fibre adjunctions whose transposition commutes with the specified indexed
functor comparisons. This condition also forces indexed unit and counit laws. -/
structure CoherentIndexedAdjunction
    (V : CoherentIndexedCategory.{b, v, u, w} B)
    (D : CoherentIndexedCategory.{b, v, u', w'} B) where
  left : CoherentIndexedFunctor V D
  right : CoherentIndexedFunctor D V
  adjunction : ∀ Γ, left.app Γ ⊣ right.app Γ
  transpose_reindex : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ) (X : D.Fiber Γ)
      (f : (left.app Γ).obj A ⟶ X),
    (adjunction Δ).homEquiv _ _
        ((left.comparison σ).inv.app A ≫ (D.reindex σ).map f) =
      (V.reindex σ).map ((adjunction Γ).homEquiv _ _ f) ≫
        (right.comparison σ).hom.app X

namespace CoherentIndexedAdjunction

set_option backward.defeqAttrib.useBackward true

variable {V : CoherentIndexedCategory.{b, v, u, w} B}
  {D : CoherentIndexedCategory.{b, v, u', w'} B}
  (J : CoherentIndexedAdjunction V D) {Δ Γ : B} (σ : Δ ⟶ Γ)

set_option backward.isDefEq.respectTransparency false in
theorem untranspose_reindex (A : V.Fiber Γ) (X : D.Fiber Γ)
    (f : A ⟶ (J.right.app Γ).obj X) :
    ((J.adjunction Δ).homEquiv _ _).symm
        ((V.reindex σ).map f ≫ (J.right.comparison σ).hom.app X) =
      (J.left.comparison σ).inv.app A ≫
        (D.reindex σ).map (((J.adjunction Γ).homEquiv _ _).symm f) := by
  apply ((J.adjunction Δ).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, J.transpose_reindex, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The unit is indexed; it is not an additional unproved compatibility field. -/
theorem unit_reindex (A : V.Fiber Γ) :
    (V.reindex σ).map ((J.adjunction Γ).unit.app A) ≫
        (J.right.comparison σ).hom.app ((J.left.app Γ).obj A) ≫
        (J.right.app Δ).map ((J.left.comparison σ).hom.app A) =
      (J.adjunction Δ).unit.app ((V.reindex σ).obj A) := by
  have h := J.transpose_reindex σ A ((J.left.app Γ).obj A) (𝟙 _)
  simp only [Adjunction.homEquiv_id] at h
  rw [← Category.assoc, ← h]
  calc
    _ = (J.adjunction Δ).homEquiv _ _
        (((J.left.comparison σ).inv.app A ≫ (D.reindex σ).map (𝟙 _)) ≫
          (J.left.comparison σ).hom.app A) :=
      ((J.adjunction Δ).homEquiv_naturality_right _ _).symm
    _ = (J.adjunction Δ).homEquiv _ _ (𝟙 _) := by
      congr 1
      rw [Functor.map_id]
      exact (congrArg (fun f => f ≫ (J.left.comparison σ).hom.app A)
        (Category.comp_id _)).trans (Iso.inv_hom_id_app _ _)
    _ = _ := (J.adjunction Δ).homEquiv_id _

set_option backward.isDefEq.respectTransparency false in
/-- The counit uses the same left and right substitution comparisons. -/
theorem counit_reindex (X : D.Fiber Γ) :
    (J.left.comparison σ).inv.app ((J.right.app Γ).obj X) ≫
        (D.reindex σ).map ((J.adjunction Γ).counit.app X) =
      (J.left.app Δ).map ((J.right.comparison σ).hom.app X) ≫
        (J.adjunction Δ).counit.app ((D.reindex σ).obj X) := by
  have h := J.untranspose_reindex σ ((J.right.app Γ).obj X) X (𝟙 _)
  simpa only [Functor.map_id, Category.id_comp, Adjunction.homEquiv_symm_id,
    Adjunction.homEquiv_counit] using h.symm

end CoherentIndexedAdjunction

end MinervaOrder

/-- info: 'MinervaOrder.CoherentIndexedCategory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory

/-- info: 'MinervaOrder.CoherentIndexedFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedFunctor

/-- info: 'MinervaOrder.CoherentIndexedAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedAdjunction

/-- info: 'MinervaOrder.CoherentIndexedAdjunction.untranspose_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedAdjunction.untranspose_reindex

/-- info: 'MinervaOrder.CoherentIndexedAdjunction.unit_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedAdjunction.unit_reindex

/-- info: 'MinervaOrder.CoherentIndexedAdjunction.counit_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedAdjunction.counit_reindex
