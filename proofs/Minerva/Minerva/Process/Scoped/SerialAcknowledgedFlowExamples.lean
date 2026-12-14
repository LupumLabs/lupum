import Minerva.Process.Scoped.SerialAcknowledgedFlow
import Minerva.Process.Scoped.CompletionFlowCommunication
import Minerva.Process.Scoped.SerialAcknowledgedHandoff

set_option autoImplicit false

/-! Sparse reordered serial names exercise the general checked-flow constructor.
These examples retain the logical source and its actual raw-path safety contract;
they make no claim about native custody or authority. -/

namespace Minerva.Process.Scoped.SerialAcknowledgedFlowExamples

open Minerva.Process.Scoped
open Minerva.Process.Scoped.Completion.Flow
open Minerva.Process.Scoped.Completion.Flow.Diagnostics
open Minerva.Process.Scoped.SerialAcknowledgedHandoff
open Minerva.Process.Scoped.SerialAcknowledgedFlow

private def sparseNames : Names where
  first := ⟨⟨71⟩, ⟨211⟩, by decide⟩
  second := ⟨⟨13⟩, ⟨97⟩, by decide⟩
  channel_channel := by decide
  channel_owner := by decide
  owner_channel := by decide
  owner_owner := by decide

theorem reordered_sparse_admission_preserves_supplied_envelope :
    validate (SerialAcknowledgedHandoff.completionPorts sparseNames)
        (SerialAcknowledgedHandoff.source sparseNames) (envelope sparseNames) = .ok () ∧
      admit (SerialAcknowledgedHandoff.completionPorts sparseNames)
        (SerialAcknowledgedHandoff.source sparseNames) (envelope sparseNames) =
          .ok ⟨verified sparseNames, verified_envelope sparseNames⟩ ∧
      (verified sparseNames).envelope = envelope sparseNames := by
  exact ⟨validated sparseNames, admitted sparseNames, verified_envelope sparseNames⟩

theorem reordered_sparse_public_lookup_bounds :
    ∀ contact : Fin 2,
      (envelope sparseNames).messageBound
          (SerialAcknowledgedHandoff.completionPorts sparseNames contact).origin =
        {(SerialAcknowledgedHandoff.contactNames sparseNames contact).owner} ∧
      (envelope sparseNames).messageBound
          (SerialAcknowledgedHandoff.contactNames sparseNames contact).owner =
        {(SerialAcknowledgedHandoff.contactNames sparseNames contact).owner} ∧
      (envelope sparseNames).inputBound
          (SerialAcknowledgedHandoff.completionPorts sparseNames contact).consumer =
        {(SerialAcknowledgedHandoff.contactNames sparseNames contact).owner} := by
  intro contact
  exact ⟨message_channel sparseNames contact, message_owner sparseNames contact,
    input_consumer sparseNames contact⟩

theorem reordered_sparse_verified_flow_bounds_every_raw_path
    {actions : List Action} {next : State}
    (path : Scoped.system.Path actions
      (SerialAcknowledgedHandoff.source sparseNames).initial next) :
      StateSafe (SerialAcknowledgedHandoff.completionPorts sparseNames)
        (envelope sparseNames) next ∧
      Completion.State.SubjectSafe (SerialAcknowledgedHandoff.completionPorts sparseNames) next := by
  let safe := path_safe path (verified sparseNames).valid.initial_safe
  exact ⟨safe, safe.subject_safe⟩

private theorem worked0RawPath :
    Scoped.system.Path
      ([SerialAcknowledgedHandoff.sendEvent sparseNames 0,
        SerialAcknowledgedHandoff.workEvent 0].map Zipper.Event.action)
      (SerialAcknowledgedHandoff.source sparseNames).initial
      (SerialAcknowledgedHandoff.cut sparseNames .worked0).erase := by
  have phases : (SerialAcknowledgedHandoff.system sparseNames).Path
      [SerialAcknowledgedHandoff.sendEvent sparseNames 0,
        SerialAcknowledgedHandoff.workEvent 0] .offered0 .worked0 :=
    .cons .send0 (.cons .work0 (.nil _))
  have raw := Zipper.erase_path (SerialAcknowledgedHandoff.path_realize sparseNames phases)
  rw [SerialAcknowledgedHandoff.initial_erase sparseNames] at raw
  exact raw

/-- The actual acknowledgement receive uses the owner bound at both ends of its raw edge. -/
theorem received_ack_flow_bounds_actual_metadata :
    Completion.AllowedSubject (SerialAcknowledgedHandoff.completionPorts sparseNames)
        (.output ⟨1⟩) (some sparseNames.first.owner) ∧
      Completion.AllowedSubject (SerialAcknowledgedHandoff.completionPorts sparseNames)
        (.input ⟨1⟩) (some sparseNames.first.owner) ∧
      sparseNames.first.owner ∈
        (envelope sparseNames).messageBound sparseNames.first.owner ∧
      sparseNames.first.owner ∈ (envelope sparseNames).inputBound ⟨1⟩ :=
  (verified sparseNames).receive_bounds worked0RawPath
    (SerialAcknowledgedHandoff.advance_realize sparseNames .ack0)

theorem reordered_sparse_final_outputs_remain_blocked :
    Offer.output ⟨2⟩ ⟨211⟩ ⟨211⟩ ∈
        (SerialAcknowledgedHandoff.cut sparseNames .acknowledged).erase.offers ∧
      Offer.output ⟨5⟩ ⟨97⟩ ⟨97⟩ ∈
        (SerialAcknowledgedHandoff.cut sparseNames .acknowledged).erase.offers ∧
      (SerialAcknowledgedHandoff.cut sparseNames .acknowledged).erase.readiness = .blocked ∧
      (SerialAcknowledgedHandoff.cut sparseNames .acknowledged).erase.readiness ≠ .finished := by
  exact ⟨by decide, by decide, SerialAcknowledgedHandoff.final_blocked sparseNames,
    SerialAcknowledgedHandoff.final_not_finished sparseNames⟩

end Minerva.Process.Scoped.SerialAcknowledgedFlowExamples

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_admission_preserves_supplied_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_admission_preserves_supplied_envelope

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_public_lookup_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_public_lookup_bounds

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_verified_flow_bounds_every_raw_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_verified_flow_bounds_every_raw_path

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.received_ack_flow_bounds_actual_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.received_ack_flow_bounds_actual_metadata

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_final_outputs_remain_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlowExamples.reordered_sparse_final_outputs_remain_blocked
