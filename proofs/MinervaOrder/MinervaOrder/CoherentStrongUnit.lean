import MinervaOrder.CoherentComprehension

namespace MinervaOrder

open CategoryTheory

universe b v u w

variable {B : Type b} [Category.{v} B]

/-- The strong unit display represents the unique terminal value, coherently
with substitution. Its invertibility supplies dependent unit elimination. -/
structure CoherentStrongUnit
    {V : CoherentIndexedCategory.{b, v, u, w} B} (K : CoherentComprehension V) where
  displayIso : ∀ Γ, Γ ≅ K.toCoherentComprehensionData.extension (K.one Γ)
  displayIso_hom : ∀ Γ,
    (displayIso Γ).hom =
      (K.representation (𝟙 Γ) (K.one Γ) ((V.identity Γ).inv.app (K.one Γ))).val
  displayIso_substitution : ∀ {Γ Δ : B} (σ : Δ ⟶ Γ),
    σ ≫ (displayIso Γ).hom =
      (displayIso Δ).hom ≫ ((K.display Δ).map (K.oneComparison σ).inv).left ≫
        K.toCoherentComprehensionData.extensionMap σ (K.one Γ)

end MinervaOrder

/-- info: 'MinervaOrder.CoherentStrongUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentStrongUnit
