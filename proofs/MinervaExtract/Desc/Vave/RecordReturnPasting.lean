import Desc.Vave.RecordReturnWitness
import MinervaOrder.FutureEvidenceReturnPasting

/-!
Generated return evidence determines a concrete pasted seed. Structural
reassociation preserves its record observation and its admitted free embedding.
This is a correspondence for the existing generated API, not native adequacy.
-/

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice
open MinervaExtract.ResultModel

namespace Desc.Vave.Continuation

variable {C : Type} [Category.{0} C]

/-- Source checking determines the seed transported through the return pasting. -/
noncomputable def Checked.reassociatedSeed {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :=
  let records := totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint))
  (ReturnAdmission.Pasting.retained records).app world
    (((ReturnAdmission.Pasting.left records).reassociate (ReturnAdmission.Pasting.right records)).hom.map.app world
      (ReturnAdmission.Pasting.witness records (checked.recordValue world endpoint)))

theorem Checked.reassociatedSeed_value {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    checked.reassociatedSeed world endpoint =
      (ReturnAdmission.seeds _).app world (checked.recordValue world endpoint) := rfl

theorem Checked.reassociatedSeed_return {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    (totalNatTrans (unit (ReturnAdmission.family
      (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint)))))).app world
        (checked.reassociatedSeed world endpoint) = checked.returnWitness world endpoint := by
  rw [checked.returnWitness_value]
  rfl

/-- The generated record API observes the same actual record after rebracketing. -/
theorem Checked.reassociatedSeed_observation {source : owned.continuation.Captured}
    (checked : Checked source) (world : C) (endpoint : vave.Endpoint) :
    Vav.RecordSigma.observe (checked.binding endpoint).record =
      Vav.RecordSigma.observeValue (checked.reassociatedSeed world endpoint).2.val :=
  checked.recordValue_observation world endpoint

def ReassociatedReturn {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : Prop :=
  match state with
  | .Continued endpoint _ =>
    vave.continuation.Execution.retained ⟨source, state⟩ = ok (some ⟨source, endpoint⟩) ∧
    vave.continuation.Retained.record ⟨source, endpoint⟩ = ok (checked.binding endpoint).record ∧
    (totalNatTrans (unit (ReturnAdmission.family
      (totalFunctor (Vav.RecordSigma.entries ((Functor.const C).obj vave.Endpoint)))))).app world
        (checked.reassociatedSeed world endpoint) = checked.returnWitness world endpoint ∧
    Vav.RecordSigma.observe (checked.binding endpoint).record =
      Vav.RecordSigma.observeValue (checked.reassociatedSeed world endpoint).2.val
  | _ => vave.continuation.Execution.retained ⟨source, state⟩ = ok none

theorem retained_reassociated {source : owned.continuation.Captured} (checked : Checked source)
    (world : C) (state : vave.continuation.State) : ReassociatedReturn checked world state := by
  cases state with
  | NotStarted | Refused | Faulted => rfl
  | Continued endpoint tail =>
    exact ⟨(retained_interprets checked endpoint tail).1,
      (retained_interprets checked endpoint tail).2.1,
      checked.reassociatedSeed_return world endpoint,
      checked.reassociatedSeed_observation world endpoint⟩

theorem run_reassociated_return {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) (world : C) :
    ∃ state after,
      vave.continuation.Prepared.run (prepare source bit) before origin.handle =
        ok (⟨source, state⟩, after) ∧
      Derivation checked bit before origin frame ⟨source, state⟩ after ∧
      Authority before after origin frame ⟨source, state⟩ ∧
      after.trace.val = before.trace.val ++ events state ∧
      vave.continuation.Execution.outcome ⟨source, state⟩ = ok (outcome state) ∧
      RetainedReturn checked world state ∧ ReassociatedReturn checked world state := by
  obtain ⟨state, after, call, derivation, authority, trace, outcome, retained⟩ :=
    run_return_witness checked bit ready world
  exact ⟨state, after, call, derivation, authority, trace, outcome, retained,
    retained_reassociated checked world state⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.Checked.reassociatedSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.reassociatedSeed

/-- info: 'Desc.Vave.Continuation.Checked.reassociatedSeed_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.reassociatedSeed_value

/-- info: 'Desc.Vave.Continuation.Checked.reassociatedSeed_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.reassociatedSeed_return

/-- info: 'Desc.Vave.Continuation.Checked.reassociatedSeed_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.reassociatedSeed_observation

/-- info: 'Desc.Vave.Continuation.ReassociatedReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.ReassociatedReturn

/-- info: 'Desc.Vave.Continuation.retained_reassociated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_reassociated

/-- info: 'Desc.Vave.Continuation.run_reassociated_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_reassociated_return
