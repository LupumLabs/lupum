import MinervaOrder.CoherentExtensionalIdentity
import MinervaOrder.FutureEvidenceComprehension
import MinervaOrder.FunctorToTypesIdentity

/-!
# The ordinary equality family at the coherent model interface

The comparison uses forward equality transport, including noninjective world
maps. Reflexivity preserves the entire dependent context. No signed admission
or dependent sequencing principle is assumed.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable (C : Type u) [Category.{u} C]

def modelIdentity : CoherentExtensionalIdentity (comprehension C) where
  identity A := FunctorToTypesIdentity.identity A
  reflexivity A := FunctorToTypesIdentity.reflexivityIso A
  reflexivity_projection _ := rfl
  comparison _ _ := Iso.refl _
  reflexivity_substitution _ _ := rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.modelIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.modelIdentity
