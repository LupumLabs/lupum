import Desc.Vave.RecordAggregate
import Vav.RecordReturnWitness

/-!
# Checked retained records admit exact return witnesses

The motive and generator lift are fixed by the return-witness form. Source
checking and operational readiness remain premises; algebraic admission does
not require a caller-supplied branch lift. The witness describes the generated
record API, not a new allocation or a native adequacy theorem.
-/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice
open MinervaExtract.ResultModel

namespace Desc.Vave.Continuation

variable {C : Type} [Category.{0} C]

noncomputable def Checked.returnWitness {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :=
  ((Vav.RecordSigma.aggregate ((Functor.const C).obj vave.Endpoint)).liftSection
    (Vav.RecordSigma.returnBranchLift _)).val.f.app world
      (Behavior.pure (checked.recordValue world endpoint))

theorem Checked.returnWitness_value {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    checked.returnWitness world endpoint =
      (⟨Behavior.pure (checked.recordValue world endpoint),
        Behavior.pure ⟨checked.recordValue world endpoint, rfl⟩⟩ :
        (totalFunctor (ReturnAdmission.motive
          (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint)))).A).obj world) := by
  unfold Checked.returnWitness
  rw [Vav.RecordSigma.returnBranchLift_section]
  exact ReturnAdmission.section_pure _ _ _

/-- The returned dependent witness has the same public observation as the retained record. -/
def RetainedReturn {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    ∃ witness : (ReturnAdmission.family
        (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint)))).obj
        ⟨world, Behavior.pure (checked.recordValue world endpoint)⟩,
      checked.returnWitness world endpoint = ⟨Behavior.pure (checked.recordValue world endpoint),
        Behavior.pure witness⟩ ∧
      vave.continuation.Execution.retained ⟨source, state⟩ = ok (some ⟨source, endpoint⟩) ∧
      vave.continuation.Retained.record ⟨source, endpoint⟩ = ok (checked.binding endpoint).record ∧
      Vav.RecordSigma.observe (checked.binding endpoint).record =
        Vav.RecordSigma.observeValue witness.val
  | _ => vave.continuation.Execution.retained ⟨source, state⟩ = ok none

theorem retained_return {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : RetainedReturn checked world state := by
  cases state with
  | NotStarted | Refused | Faulted => rfl
  | Continued endpoint tail =>
    exact ⟨⟨checked.recordValue world endpoint, rfl⟩, checked.returnWitness_value world endpoint,
      (retained_interprets checked endpoint tail).1,
      (retained_interprets checked endpoint tail).2.1,
      checked.recordValue_observation world endpoint⟩

theorem RetainedReturn.motive {source : owned.continuation.Captured} {checked : Checked source}
    {world : C} {state : vave.continuation.State} (retained : RetainedReturn checked world state) :
    RetainedMotive checked (Vav.RecordSigma.returnProjection ((Functor.const C).obj vave.Endpoint))
      world state := by
  cases state with
  | NotStarted | Refused | Faulted => exact retained
  | Continued endpoint tail =>
    obtain ⟨witness, returns, api, record, _⟩ := retained
    refine ⟨checked.returnWitness world endpoint, ?_, api, record,
      checked.recordValue_observation world endpoint⟩
    rw [returns]
    rfl

theorem run_return_witness {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) (world : C) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedReturn checked world state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, _⟩ :=
    run_motive checked bit ready (Vav.RecordSigma.returnBranchLift _) world
  exact ⟨state, after, call, derivation, authority, trace, outcome,
    retained_return checked world state⟩

theorem Checked.returnWitness_signed {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    checked.returnWitness world endpoint =
      (⟨Behavior.pure (checked.recordValue world endpoint),
        ReturnAdmission.value
          (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint))) world
          (Behavior.pure (checked.recordValue world endpoint))⟩ :
        (totalFunctor (ReturnAdmission.motive
          (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint)))).A).obj world) := by
  rw [ReturnAdmission.value_pure]
  exact checked.returnWitness_value world endpoint

def SignedRetained {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    checked.returnWitness world endpoint =
      ⟨Behavior.pure (checked.recordValue world endpoint),
        ReturnAdmission.value
          (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint))) world
          (Behavior.pure (checked.recordValue world endpoint))⟩
  | _ => True

theorem run_signed_return {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) (world : C) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedReturn checked world state ∧ SignedRetained checked world state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, retained⟩ :=
    run_return_witness checked bit ready world
  refine ⟨state, after, call, derivation, authority, trace, outcome, retained, ?_⟩
  cases state with
  | NotStarted | Refused | Faulted => trivial
  | Continued endpoint tail => exact checked.returnWitness_signed world endpoint


end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.Checked.returnWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.returnWitness

/-- info: 'Desc.Vave.Continuation.Checked.returnWitness_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.returnWitness_value

/-- info: 'Desc.Vave.Continuation.RetainedReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.RetainedReturn

/-- info: 'Desc.Vave.Continuation.retained_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_return

/-- info: 'Desc.Vave.Continuation.RetainedReturn.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.RetainedReturn.motive

/-- info: 'Desc.Vave.Continuation.run_return_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_return_witness

/-- info: 'Desc.Vave.Continuation.Checked.returnWitness_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.returnWitness_signed

/-- info: 'Desc.Vave.Continuation.SignedRetained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.SignedRetained

/-- info: 'Desc.Vave.Continuation.run_signed_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_signed_return
