import MinervaOrder.CoherentStrongSum
import MinervaOrder.FutureEvidenceComprehension
import MinervaOrder.FunctorToTypesSigma

/-!
# Strong dependent sums at the coherent model interface

The sum retains the actual first component and its dependent payload. The
existing reassociation is exactly the canonical strength of the selected sum
adjunction and comprehension, including its substitution square.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable (C : Type u) [Category.{u} C]

def modelStrongSum : CoherentStrongSum (comprehension C) where
  sigma A := FunctorToTypesSigma.sigmaFunctor A
  adjunction A := FunctorToTypesSigma.adjunction A
  strengthIso A T := FunctorToTypesSigma.displayIso A T
  strengthIso_hom _ _ := rfl
  comparison _ _ := Iso.refl _
  transpose_reindex _ _ _ _ _ := rfl
  strength_natural := by intros; rfl
  strength_substitution _ _ _ := rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.modelStrongSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.modelStrongSum
