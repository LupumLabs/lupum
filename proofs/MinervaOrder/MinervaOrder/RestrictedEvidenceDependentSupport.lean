import MinervaOrder.RestrictedEvidenceSupport
import MinervaOrder.FunctorToTypesTelescope

/-!
# Dependent values over observed support

The payload index is the actual selected witness, including its support proof.
-/

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C K : Type u} [Category.{u} C] [Category.{u} K]
  {B : K ⥤ Type u} (J : C ⥤ K) (M : Computation (J ⋙ B)) (Z : B.Elements ⥤ Type u)

def Computation.dependentSupport : C ⥤ Type u :=
  totalFunctor (elementsLift J M.supportInclusion ⋙ Z)

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.dependentSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.dependentSupport
