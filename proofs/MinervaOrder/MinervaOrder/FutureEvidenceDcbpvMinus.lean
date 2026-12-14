import MinervaOrder.DcbpvMinus
import MinervaOrder.FutureEvidenceModelProducts
import MinervaOrder.FutureEvidenceModelUnit
import MinervaOrder.FutureEvidenceModelSum
import MinervaOrder.FutureEvidenceModelIdentity
import MinervaOrder.FutureEvidenceModelCoproducts

/-!
# The complete-profile dCBPV-minus instance

Contexts are diagrams on the world category, substitutions are all natural
transformations, and computations are full algebras. The same comprehension
and indexed adjunction are used by every field. No signed compatibility is
inferred for an ordinary full map. This instance has no dependency on the
admitted aggregate/history obligations or on Aeneas-generated implementation
types; those are separate interfaces for source and execution contacts.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

/-- Complete future profiles instantiate the ordinary dCBPV-minus
contract for every small world category, including the empty category. -/
noncomputable def dcbpvMinus (C : Type u) [Category.{u} C] :
    DcbpvMinus (C ⥤ Type u) where
  values := valueIndexing C
  computations := computationIndexing C
  comprehension := FutureEvidence.comprehension C
  adjunction := indexedAdjunction C
  dependentProducts := modelDependentProducts C
  finiteProducts := modelFiniteProducts C
  unit := modelUnit C
  sigma := modelStrongSum C
  identity := modelIdentity C
  coproducts := modelCoproducts C

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.dcbpvMinus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.dcbpvMinus
