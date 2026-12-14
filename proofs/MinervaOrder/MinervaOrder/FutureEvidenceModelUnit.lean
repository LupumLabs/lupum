import MinervaOrder.CoherentStrongUnit
import MinervaOrder.FutureEvidenceComprehension

namespace MinervaOrder.FutureEvidence

universe u

variable (C : Type u) [CategoryTheory.Category.{u} C]

def modelUnit : CoherentStrongUnit (comprehension C) where
  displayIso Γ := FunctorToTypesUnit.displayIso Γ
  displayIso_hom _ := rfl
  displayIso_substitution _ := rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.modelUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.modelUnit
