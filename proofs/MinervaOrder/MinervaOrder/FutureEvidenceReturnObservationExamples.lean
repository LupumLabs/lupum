import MinervaOrder.FutureEvidenceReturnObservation
import MinervaOrder.FutureEvidenceReturnWitness

/-! Forgetting the annotation does not make the canonical witness-erasure map positive. -/

namespace MinervaOrder.FutureEvidence.ReturnObservation

open CategoryTheory Refinement ReturnWitness
open TransportChoice (World Values)

variable {B : World ⥤ Type} (observe : Values ⟶ B)

noncomputable def observedErasure := (forget observe).map ≫ erasureMap

theorem observedErasure_not_positiveMap :
    ¬ ∃ h : PositiveMap (positive observe)
      (PositiveFamily.constant unitTail (monad.free.obj Booleans)), h.map = observedErasure observe := by
  rintro ⟨h, erased⟩
  apply erasure_not_positiveMap
  refine ⟨(annotation observe).comp h, ?_⟩
  change (annotation observe).map ≫ h.map = erasureMap
  rw [erased]
  change (annotation observe).map ≫ ((forget observe).map ≫ erasureMap) = erasureMap
  have maps := congrArg (fun h => h.map) (annotation_forget observe)
  change (annotation observe).map ≫ (forget observe).map = 𝟙 _ at maps
  rw [← Category.assoc, maps, Category.id_comp]

end MinervaOrder.FutureEvidence.ReturnObservation

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.observedErasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.observedErasure

/-- info: 'MinervaOrder.FutureEvidence.ReturnObservation.observedErasure_not_positiveMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnObservation.observedErasure_not_positiveMap
