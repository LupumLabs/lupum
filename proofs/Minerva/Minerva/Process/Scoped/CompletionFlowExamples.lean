import Minerva.Process.Scoped.CompletionFlowSafety
import Minerva.Process.Scoped.SerialAcknowledgedHandoff

set_option autoImplicit false

/-! Finite controls for checked origin-flow admission. -/

namespace Minerva.Process.Scoped.CompletionFlowExamples

open Minerva.Process.Scoped.Completion.Flow
open Minerva.Process.Scoped.SerialAcknowledgedHandoff

private def names : Names where
  first := ⟨⟨7⟩, ⟨11⟩, by decide⟩
  second := ⟨⟨13⟩, ⟨17⟩, by decide⟩
  channel_channel := by decide
  channel_owner := by decide
  owner_channel := by decide
  owner_owner := by decide

private def serialEnvelope : Envelope where
  incoming := [
    (⟨0⟩, {⟨11⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]
  messages := [
    (⟨7⟩, {⟨11⟩}), (⟨11⟩, {⟨11⟩}),
    (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]

theorem serial_flow_admitted :
    check (completionPorts names) (source names) serialEnvelope = true := by
  decide

theorem serial_legacy_checker_rejects_flow_source :
    Completion.check (completionPorts names) (source names) = false := by
  decide

theorem serial_flow_derives_subject_safety :
    Minerva.Process.Scoped.Completion.Source.SubjectSafe
      (completionPorts names) (source names) := by
  let verified : VerifiedEnvelope (source names) (completionPorts names) :=
    ⟨serialEnvelope, serial_flow_admitted⟩
  intro word after path
  exact verified.subject_safe path

theorem serial_flow_keeps_two_retained_outputs_blocked :
    Offer.output ⟨2⟩ ⟨11⟩ ⟨11⟩ ∈ (cut names .acknowledged).erase.offers ∧
    Offer.output ⟨5⟩ ⟨17⟩ ⟨17⟩ ∈ (cut names .acknowledged).erase.offers ∧
    (cut names .acknowledged).erase.readiness = .blocked ∧
    (cut names .acknowledged).erase.readiness ≠ .finished := by
  exact ⟨by decide, by decide, final_blocked names, final_not_finished names⟩

private def missingIncoming : Envelope :=
  {serialEnvelope with incoming := [
    (⟨1⟩, {⟨11⟩}), (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def duplicateIncoming : Envelope :=
  {serialEnvelope with incoming := [
    (⟨0⟩, {⟨11⟩}), (⟨0⟩, {⟨11⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def extraIncoming : Envelope :=
  {serialEnvelope with incoming := serialEnvelope.incoming ++ [(⟨4⟩, {⟨11⟩})]}

private def missingMessage : Envelope :=
  {serialEnvelope with messages := [
    (⟨11⟩, {⟨11⟩}), (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]}

private def duplicateMessage : Envelope :=
  {serialEnvelope with messages := [
    (⟨7⟩, {⟨11⟩}), (⟨7⟩, {⟨11⟩}), (⟨11⟩, {⟨11⟩}),
    (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]}

private def extraMessage : Envelope :=
  {serialEnvelope with messages := serialEnvelope.messages ++ [(⟨19⟩, {⟨11⟩})]}

private def foreignIncomingValue : Envelope :=
  {serialEnvelope with incoming := [
    (⟨0⟩, {⟨19⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def foreignMessageValue : Envelope :=
  {serialEnvelope with messages := [
    (⟨7⟩, {⟨19⟩}), (⟨11⟩, {⟨11⟩}),
    (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]}

private def wrongOriginPorts : Completion.Ports 2 := fun i =>
  if i.val = 0 then ⟨⟨11⟩, ⟨0⟩, ⟨0⟩⟩ else completionPorts names 1

private def swappedRolePorts : Completion.Ports 2 := fun i =>
  if i.val = 0 then ⟨⟨7⟩, ⟨3⟩, ⟨2⟩⟩ else ⟨⟨13⟩, ⟨0⟩, ⟨0⟩⟩

theorem malformed_flow_tables_and_profiles_rejected :
    check (completionPorts names) (source names) missingIncoming = false ∧
    check (completionPorts names) (source names) duplicateIncoming = false ∧
    check (completionPorts names) (source names) extraIncoming = false ∧
    check (completionPorts names) (source names) missingMessage = false ∧
    check (completionPorts names) (source names) duplicateMessage = false ∧
    check (completionPorts names) (source names) extraMessage = false ∧
    check (completionPorts names) (source names) foreignIncomingValue = false ∧
    check (completionPorts names) (source names) foreignMessageValue = false ∧
    check wrongOriginPorts (source names) serialEnvelope = false ∧
    check swappedRolePorts (source names) serialEnvelope = false := by
  decide

theorem malformed_serial_shape_rows_rejected :
    ¬ Shape (source names) missingIncoming ∧
    ¬ Shape (source names) missingMessage ∧
    ¬ Shape (source names) foreignIncomingValue ∧
    ¬ Shape (source names) foreignMessageValue := by
  decide

private def extrusionA : Origin := ⟨0⟩
private def extrusionC : Origin := ⟨1⟩

private def extrusionSource : Source where
  process := .restrict extrusionA (
    .restrict extrusionC (
      .parallel
        (.output ⟨1⟩ 0 1 (.output ⟨0⟩ 1 1 .zero))
        (.input ⟨1⟩ 0 (.input ⟨0⟩ 0 .zero))))
  prefixes_unique := by decide
  origins_unique := by decide

private def extrusionPorts : Completion.Ports 1 := fun _ =>
  ⟨extrusionA, ⟨0⟩, ⟨0⟩⟩

private def extrusionEnvelope : Envelope where
  incoming := [(⟨1⟩, {extrusionA}), (⟨0⟩, {extrusionA})]
  messages := [(extrusionC, {extrusionA}), (extrusionA, {extrusionA})]

theorem protected_identity_extrusion_admitted :
    check extrusionPorts extrusionSource extrusionEnvelope = true := by
  decide

private def emptyIncomingA : Origin := ⟨2⟩
private def emptyIncomingC : Origin := ⟨3⟩
private def emptyIncomingD : Origin := ⟨4⟩

private def emptyIncomingSource : Source where
  process := .restrict emptyIncomingA (
    .restrict emptyIncomingC (
      .restrict emptyIncomingD (
        .parallel
          (.parallel
            (.output ⟨0⟩ 2 2 .zero)
            (.input ⟨0⟩ 2 .zero))
          (.input ⟨1⟩ 1 (.output ⟨2⟩ 0 0 .zero)))))
  prefixes_unique := by decide
  origins_unique := by decide

private def emptyIncomingPorts : Completion.Ports 1 := fun _ =>
  ⟨emptyIncomingA, ⟨0⟩, ⟨0⟩⟩

private def emptyIncomingEnvelope : Envelope where
  incoming := [(⟨0⟩, {emptyIncomingA}), (⟨1⟩, ∅)]
  messages := [
    (emptyIncomingA, {emptyIncomingA}), (emptyIncomingC, ∅), (emptyIncomingD, ∅)]

private def foreignUnusedMessageEnvelope : Envelope :=
  {emptyIncomingEnvelope with messages := [
    (emptyIncomingA, {emptyIncomingA}), (emptyIncomingC, ∅), (emptyIncomingD, {⟨19⟩})]}

private def missingUnusedMessageEnvelope : Envelope :=
  {emptyIncomingEnvelope with messages := [
    (emptyIncomingA, {emptyIncomingA}), (emptyIncomingC, ∅)]}

theorem unsupported_empty_input_bound_is_admitted :
    emptyIncomingEnvelope.inputBound ⟨1⟩ = ∅ ∧
    emptyIncomingEnvelope.messageBound emptyIncomingC = ∅ ∧
    check emptyIncomingPorts emptyIncomingSource emptyIncomingEnvelope = true := by
  decide

theorem unused_message_row_rejections_are_shape_only :
    ProcessSafe emptyIncomingPorts emptyIncomingEnvelope emptyIncomingSource.process Fin.elim0 ∧
    ProcessSafe emptyIncomingPorts foreignUnusedMessageEnvelope
      emptyIncomingSource.process Fin.elim0 ∧
    ProcessSafe emptyIncomingPorts missingUnusedMessageEnvelope
      emptyIncomingSource.process Fin.elim0 ∧
    ¬ Shape emptyIncomingSource foreignUnusedMessageEnvelope ∧
    ¬ Shape emptyIncomingSource missingUnusedMessageEnvelope ∧
    check emptyIncomingPorts emptyIncomingSource foreignUnusedMessageEnvelope = false ∧
    check emptyIncomingPorts emptyIncomingSource missingUnusedMessageEnvelope = false := by
  decide

private def competingA : Origin := ⟨0⟩
private def competingC : Origin := ⟨1⟩
private def competingU : Origin := ⟨2⟩

private def competingSenderSource : Source where
  process := .restrict competingA (
    .restrict competingC (
      .restrict competingU (
        .parallel
          (.parallel
            (.output ⟨0⟩ 2 0 .zero)
            (.input ⟨0⟩ 2 .zero))
          (.parallel
            (.output ⟨1⟩ 1 0 .zero)
            (.parallel
              (.output ⟨2⟩ 1 2 .zero)
              (.input ⟨1⟩ 1 (.output ⟨3⟩ 0 0 .zero)))))))
  prefixes_unique := by decide
  origins_unique := by decide

private def competingPorts : Completion.Ports 1 := fun _ =>
  ⟨competingA, ⟨0⟩, ⟨0⟩⟩

private def narrowCompetingEnvelope : Envelope where
  incoming := [(⟨0⟩, {competingU}), (⟨1⟩, {competingU})]
  messages := [
    (competingA, {competingU}), (competingC, {competingU}),
    (competingU, {competingU})]

private def expandedCompetingEnvelope : Envelope where
  incoming := [
    (⟨0⟩, {competingU, competingA}), (⟨1⟩, {competingU, competingA})]
  messages := [
    (competingA, {competingU, competingA}),
    (competingC, {competingU, competingA}),
    (competingU, {competingU, competingA})]

theorem competing_sender_requires_flow_inclusion_and_subject_authority :
    check competingPorts competingSenderSource narrowCompetingEnvelope = false ∧
    narrowCompetingEnvelope.messageBound competingC = {competingU} ∧
    check competingPorts competingSenderSource expandedCompetingEnvelope = false ∧
    expandedCompetingEnvelope.messageBound competingC = {competingU, competingA} ∧
    competingA ∈ expandedCompetingEnvelope.inputBound ⟨1⟩ ∧
    ¬ Completion.AllowedSubject competingPorts (.output ⟨3⟩) (some competingA) := by
  decide

end Minerva.Process.Scoped.CompletionFlowExamples

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.serial_flow_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.serial_flow_admitted

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.serial_legacy_checker_rejects_flow_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.serial_legacy_checker_rejects_flow_source

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.serial_flow_derives_subject_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.serial_flow_derives_subject_safety

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.serial_flow_keeps_two_retained_outputs_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.serial_flow_keeps_two_retained_outputs_blocked

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.malformed_flow_tables_and_profiles_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.malformed_flow_tables_and_profiles_rejected

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.protected_identity_extrusion_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.protected_identity_extrusion_admitted

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.unsupported_empty_input_bound_is_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.unsupported_empty_input_bound_is_admitted

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.competing_sender_requires_flow_inclusion_and_subject_authority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.competing_sender_requires_flow_inclusion_and_subject_authority

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.malformed_serial_shape_rows_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.malformed_serial_shape_rows_rejected

/-- info: 'Minerva.Process.Scoped.CompletionFlowExamples.unused_message_row_rejections_are_shape_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowExamples.unused_message_row_rejections_are_shape_only
