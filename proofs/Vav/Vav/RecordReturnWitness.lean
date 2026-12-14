import Vav.RecordAggregate
import MinervaOrder.FutureEvidenceReturnRule

/-!
# Exact return witnesses for record source

The admitted motive is the free algebra on equality to a singleton complete
record. The record code determines the generator lift; callers supply neither
a natural transformation nor a full branch certificate.
-/

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

universe u

namespace Vav.RecordSigma

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

noncomputable abbrev returnProjection :=
  ResolvedIndex.projection (aggregate A).algebra
    (ReturnAdmission.motive (totalFunctor (entries A)))

noncomputable def returnBranchLift : (aggregate A).BranchLift (returnProjection A) :=
  Aggregate.freeBranchLift (entries A) (ReturnAdmission.motive (totalFunctor (entries A)))
    (ReturnAdmission.generators _) (ReturnAdmission.generators_over _)

theorem returnBranchLift_section :
    (aggregate A).liftSection (returnBranchLift A) =
      ReturnAdmission.fullSection (totalFunctor (entries A)) :=
  Aggregate.lift_freeBranchLift (entries A) _ _ _

end Vav.RecordSigma

namespace Vav.Observation

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}

noncomputable def RecordCode.returnWitness (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :=
  code.lift (RecordSigma.returnBranchLift A) readout values label R witness

theorem RecordCode.returnWitness_value (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.returnWitness readout values label R witness).val =
      (⟨Behavior.pure (code.labeled readout values label R witness),
        Behavior.pure ⟨code.labeled readout values label R witness, rfl⟩⟩ :
        (totalFunctor (ReturnAdmission.motive (totalFunctor (RecordSigma.entries A))).A).obj c) :=
  code.lift_generated _ _ _ readout values label R witness

theorem RecordCode.returnWitness_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    ((code.reindex σ).returnWitness readout values label R witness).val =
      (code.returnWitness readout (σ.inputs values) label R witness).val :=
  code.lift_reindex σ (RecordSigma.returnBranchLift A) readout values label R witness

theorem RecordCode.returnWitness_label_ne (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.returnWitness readout values false R witness).val ≠
      (code.returnWitness readout values true R witness).val :=
  code.lift_label_ne (RecordSigma.returnBranchLift A) readout values R witness

noncomputable def RecordCode.signedReturn (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :=
  ReturnAdmission.value (totalFunctor (RecordSigma.entries A)) c
    (Behavior.pure (code.labeled readout values label R witness))

theorem RecordCode.returnWitness_signed (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.returnWitness readout values label R witness).val =
      (⟨Behavior.pure (code.labeled readout values label R witness),
        code.signedReturn readout values label R witness⟩ :
        (totalFunctor (ReturnAdmission.motive (totalFunctor (RecordSigma.entries A))).A).obj c) := by
  rw [RecordCode.signedReturn, ReturnAdmission.value_pure]
  exact code.returnWitness_value readout values label R witness


end Vav.Observation

/-- info: 'Vav.RecordSigma.returnProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.returnProjection

/-- info: 'Vav.RecordSigma.returnBranchLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.returnBranchLift

/-- info: 'Vav.RecordSigma.returnBranchLift_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.returnBranchLift_section

/-- info: 'Vav.Observation.RecordCode.returnWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.returnWitness

/-- info: 'Vav.Observation.RecordCode.returnWitness_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.returnWitness_value

/-- info: 'Vav.Observation.RecordCode.returnWitness_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.returnWitness_reindex

/-- info: 'Vav.Observation.RecordCode.returnWitness_label_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.returnWitness_label_ne

/-- info: 'Vav.Observation.RecordCode.signedReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.signedReturn

/-- info: 'Vav.Observation.RecordCode.returnWitness_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.returnWitness_signed
