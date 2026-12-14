import MinervaOrder.CoherentIndexedCategory
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Coherent full faithful democratic comprehension

The display functor and the representing equivalences are linked by naturality
in value maps. Display substitution is constructed from the representing
equivalence, rather than supplied as unrelated pullback data. Democracy uses
that same display functor over the chosen terminal context.
-/

namespace MinervaOrder

open CategoryTheory CategoryTheory.Limits

universe b v u w

variable {B : Type b} [Category.{v} B]

/-- Chosen terminal values, preserved by the indexed substitution functors. -/
structure CoherentValueTerminals (V : CoherentIndexedCategory.{b, v, u, w} B) where
  one : ∀ Γ, V.Fiber Γ
  oneIsTerminal : ∀ Γ, IsTerminal (one Γ)
  oneComparison : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ), (V.reindex σ).obj (one Γ) ≅ one Δ
  one_identity : ∀ Γ, (oneComparison (𝟙 Γ)).hom = (V.identity Γ).hom.app (one Γ)
  one_composition : ∀ {Δ Γ Ξ : B} (σ : Δ ⟶ Γ) (τ : Γ ⟶ Ξ),
    (V.composition σ τ).hom.app (one Ξ) ≫
        (V.reindex σ).map (oneComparison τ).hom ≫ (oneComparison σ).hom =
      (oneComparison (σ ≫ τ)).hom

/-- Representable terms, full faithful display, and democracy, with the
substitution and value-map naturality of the chosen representing equivalence. -/
structure CoherentComprehensionData (V : CoherentIndexedCategory.{b, v, u, w} B)
    extends CoherentValueTerminals V where
  empty : B
  emptyIsTerminal : IsTerminal empty
  display : ∀ Γ, V.Fiber Γ ⥤ Over Γ
  displayFullyFaithful : ∀ Γ, (display Γ).FullyFaithful
  representation : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    (one Δ ⟶ (V.reindex σ).obj A) ≃
      { h : Δ ⟶ ((display Γ).obj A).left // h ≫ ((display Γ).obj A).hom = σ }
  representation_substitution : ∀ {Ξ Δ Γ : B} (ρ : Ξ ⟶ Δ) (σ : Δ ⟶ Γ)
      (A : V.Fiber Γ) (t : one Δ ⟶ (V.reindex σ).obj A),
    (representation (ρ ≫ σ) A
        ((oneComparison ρ).inv ≫ (V.reindex ρ).map t ≫
          (V.composition ρ σ).inv.app A)).val =
      ρ ≫ (representation σ A t).val
  representation_natural : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) {A A' : V.Fiber Γ}
      (f : A ⟶ A') (t : one Δ ⟶ (V.reindex σ).obj A),
    (representation σ A' (t ≫ (V.reindex σ).map f)).val =
      (representation σ A t).val ≫ ((display Γ).map f).left
  democracy : V.Fiber empty ≌ B
  democracy_display : democracy.functor ≅ display empty ⋙ Over.forget empty

namespace CoherentComprehensionData

variable {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehensionData V)
  {Γ Δ : B}

abbrev extension (A : V.Fiber Γ) : B := ((K.display Γ).obj A).left

abbrev projection (A : V.Fiber Γ) : K.extension A ⟶ Γ := ((K.display Γ).obj A).hom

/-- The universal term is the inverse image of the identity display map. -/
def generic (A : V.Fiber Γ) :
    K.one (K.extension A) ⟶ (V.reindex (K.projection A)).obj A :=
  (K.representation (K.projection A) A).symm ⟨𝟙 _, Category.id_comp _⟩

theorem pair_generic (A : V.Fiber Γ) :
    (K.representation (K.projection A) A (K.generic A)).val = 𝟙 _ :=
  congrArg Subtype.val ((K.representation (K.projection A) A).apply_symm_apply _)

/-- The chosen lift is forced by comprehension's universal term. -/
def extensionMap (σ : Δ ⟶ Γ) (A : V.Fiber Γ) :
    K.extension ((V.reindex σ).obj A) ⟶ K.extension A :=
  (K.representation (K.projection ((V.reindex σ).obj A) ≫ σ) A
    (K.generic ((V.reindex σ).obj A) ≫
      (V.composition (K.projection ((V.reindex σ).obj A)) σ).inv.app A)).val

theorem extensionMap_projection (σ : Δ ⟶ Γ) (A : V.Fiber Γ) :
    K.extensionMap σ A ≫ K.projection A = K.projection ((V.reindex σ).obj A) ≫ σ :=
  (K.representation _ _ _).property

end CoherentComprehensionData

/-- The cartesian comprehension contract uses the lift already determined by
its representing equivalence. No independent display substitution is chosen. -/
structure CoherentComprehension (V : CoherentIndexedCategory.{b, v, u, w} B)
    extends CoherentComprehensionData V where
  cartesian : ∀ {Δ Γ : B} (σ : Δ ⟶ Γ) (A : V.Fiber Γ),
    IsPullback (toCoherentComprehensionData.projection ((V.reindex σ).obj A))
      (toCoherentComprehensionData.extensionMap σ A) σ
      (toCoherentComprehensionData.projection A)

end MinervaOrder

/-- info: 'MinervaOrder.CoherentValueTerminals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentValueTerminals

/-- info: 'MinervaOrder.CoherentComprehensionData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData

/-- info: 'MinervaOrder.CoherentComprehensionData.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData.extension

/-- info: 'MinervaOrder.CoherentComprehensionData.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData.projection

/-- info: 'MinervaOrder.CoherentComprehensionData.generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData.generic

/-- info: 'MinervaOrder.CoherentComprehensionData.pair_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData.pair_generic

/-- info: 'MinervaOrder.CoherentComprehensionData.extensionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData.extensionMap

/-- info: 'MinervaOrder.CoherentComprehensionData.extensionMap_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehensionData.extensionMap_projection

/-- info: 'MinervaOrder.CoherentComprehension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentComprehension
