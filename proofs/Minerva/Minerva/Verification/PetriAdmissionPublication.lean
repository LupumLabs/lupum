import Minerva.Verification.PetriAdmission
import Minerva.Verification.PetriPublication

/-!
# Admission through preparation, application and owner restoration

The witnesses follow the actual generated return values. Complete row agreement
and the provider equation remain premises; no native capability is interpreted.
-/

namespace Minerva.Verification.PetriAdmissionPublication

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriAdmission
open PetriAdmission PetriPreparation PetriPublication

variable {R X E F : Type} [DecidableEq R]

variable (source : execution.PetriExecution X) (index : Std.Usize) (row : PetriTransition)
  (layout : Fin source.state.marking.val.length ≃ Place R) (action : Action R)
  (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
    (core.result.Result X E)) (update : F)
  (selected : PetriNet.transition source.net index = ok (.Ok row))
  (rows : RowsAgree (alloc.vec.Vec.deref source.state.marking) row.pre row.post
    (alloc.vec.Vec.deref source.state.candidate) layout action)
  (conserved : Conserved (read layout (alloc.vec.Vec.deref source.state.marking)))
  (enabled : Enabled net (read layout (alloc.vec.Vec.deref source.state.marking)) action)
  (budget : source.state.remaining ≠ 0#u64)

include selected rows conserved budget

theorem publish (next : X)
    (provided : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», index) = ok (.Ok next)) :
    ∃ ready back returned target,
      execution.PetriExecution.prepare source index = ok (.Ok ready, back) ∧
      execution.PetriFiring.apply provider ready update = ok (.Ok source.state.«local», returned) ∧
      back (.Ok returned) = target ∧
      target.net = source.net ∧
      target.state.candidate = source.state.marking ∧
      target.state.«local» = next ∧
      target.state.remaining.val + 1 = source.state.remaining.val ∧
      target.state.marking.val.length = source.state.marking.val.length ∧
      read layout (alloc.vec.Vec.deref target.state.marking) =
        fire net (read layout (alloc.vec.Vec.deref source.state.marking)) action enabled ∧
      Conserved (read layout (alloc.vec.Vec.deref target.state.marking)) := by
  obtain ⟨candidate, prepared, candidateConserved⟩ := prepare_exists rows conserved enabled budget
  obtain ⟨width, _, _, realized⟩ := prepare_realizes rows prepared
  obtain ⟨ready, back, returned, remaining, preparedOwner, applied, restored, amount⟩ :=
    prepare_apply_success provider update source index row candidate next selected prepared
      budget provided
  exact ⟨ready, back, returned, _, preparedOwner, applied, restored,
    rfl, rfl, rfl, amount, width, realized, candidateConserved⟩

/-- Refusal retains the candidate as scratch, not as the live marking. -/
theorem publish_refused (error : E)
    (provided : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», index) = ok (.Err error)) :
    ∃ ready back candidate,
      execution.PetriExecution.prepare source index = ok (.Ok ready, back) ∧
      execution.PetriFiring.apply provider ready update = ok (.Err error, ready) ∧
      back (.Ok ready) = withScratch source candidate ∧
      read layout candidate =
        fire net (read layout (alloc.vec.Vec.deref source.state.marking)) action enabled := by
  obtain ⟨candidate, prepared, _⟩ := prepare_exists rows conserved enabled budget
  obtain ⟨_, _, _, realized⟩ := prepare_realizes rows prepared
  obtain ⟨ready, back, preparedOwner, refused, restored⟩ :=
    prepare_apply_refused provider update source index row candidate error selected prepared provided
  exact ⟨ready, back, candidate, preparedOwner, refused, restored, realized⟩

end Minerva.Verification.PetriAdmissionPublication

/-- info: 'Minerva.Verification.PetriAdmissionPublication.publish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmissionPublication.publish

/-- info: 'Minerva.Verification.PetriAdmissionPublication.publish_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmissionPublication.publish_refused
