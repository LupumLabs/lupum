import Minerva.Process.Scoped.CompletionFlowValidation
import Minerva.Process.Scoped.CompletionFlowSafety
import Minerva.Process.Scoped.SerialAcknowledgedHandoff

set_option autoImplicit false

/-! Exact-result controls for finite origin-flow validation. -/

namespace Minerva.Process.Scoped.CompletionFlowValidationExamples

open Minerva.Process.Scoped
open Minerva.Process.Scoped.Completion.Flow
open Minerva.Process.Scoped.Completion.Flow.Diagnostics
open Minerva.Process.Scoped.SerialAcknowledgedHandoff
open MinervaOrder.Spine

private def names : Names where
  first := ⟨⟨7⟩, ⟨11⟩, by decide⟩
  second := ⟨⟨13⟩, ⟨17⟩, by decide⟩
  channel_channel := by decide
  channel_owner := by decide
  owner_channel := by decide
  owner_owner := by decide

private def serialPorts : Completion.Ports 2 := completionPorts names
private def serialSource : Source := SerialAcknowledgedHandoff.source names

private def serialEnvelope : Envelope where
  incoming := [
    (⟨0⟩, {⟨11⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]
  messages := [
    (⟨7⟩, {⟨11⟩}), (⟨11⟩, {⟨11⟩}),
    (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]

private def duplicateIncoming : Envelope :=
  {serialEnvelope with incoming := [
    (⟨0⟩, {⟨11⟩}), (⟨0⟩, {⟨11⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def missingIncoming : Envelope :=
  {serialEnvelope with incoming := [
    (⟨1⟩, {⟨11⟩}), (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def extraIncoming : Envelope :=
  {serialEnvelope with incoming := serialEnvelope.incoming ++ [(⟨4⟩, {⟨11⟩})]}

private def foreignIncoming : Envelope :=
  {serialEnvelope with incoming := [
    (⟨0⟩, {⟨19⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def duplicateMessages : Envelope :=
  {serialEnvelope with messages := [
    (⟨7⟩, {⟨11⟩}), (⟨7⟩, {⟨11⟩}), (⟨11⟩, {⟨11⟩}),
    (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]}

private def missingMessages : Envelope :=
  {serialEnvelope with messages := [
    (⟨11⟩, {⟨11⟩}), (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]}

private def extraMessages : Envelope :=
  {serialEnvelope with messages := serialEnvelope.messages ++ [(⟨19⟩, {⟨7⟩})]}

private def foreignMessages : Envelope :=
  {serialEnvelope with messages := [
    (⟨7⟩, {⟨19⟩}), (⟨11⟩, {⟨11⟩}),
    (⟨13⟩, {⟨17⟩}), (⟨17⟩, {⟨17⟩})]}

private def originCollisionPorts : Completion.Ports 2 := fun slot =>
  if slot.val = 0 then ⟨⟨7⟩, ⟨0⟩, ⟨0⟩⟩ else ⟨⟨7⟩, ⟨3⟩, ⟨2⟩⟩

private def producerCollisionPorts : Completion.Ports 2 := fun slot =>
  if slot.val = 0 then ⟨⟨7⟩, ⟨0⟩, ⟨0⟩⟩ else ⟨⟨13⟩, ⟨0⟩, ⟨2⟩⟩

private def consumerCollisionPorts : Completion.Ports 2 := fun slot =>
  if slot.val = 0 then ⟨⟨7⟩, ⟨0⟩, ⟨0⟩⟩ else ⟨⟨13⟩, ⟨3⟩, ⟨0⟩⟩

private def missingOriginPorts : Completion.Ports 2 := fun slot =>
  if slot.val = 0 then ⟨⟨19⟩, ⟨0⟩, ⟨0⟩⟩ else ⟨⟨13⟩, ⟨3⟩, ⟨2⟩⟩

private def missingProducerPorts : Completion.Ports 2 := fun slot =>
  if slot.val = 0 then ⟨⟨7⟩, ⟨99⟩, ⟨0⟩⟩ else ⟨⟨13⟩, ⟨3⟩, ⟨2⟩⟩

private def missingConsumerPorts : Completion.Ports 2 := fun slot =>
  if slot.val = 0 then ⟨⟨7⟩, ⟨0⟩, ⟨99⟩⟩ else ⟨⟨13⟩, ⟨3⟩, ⟨2⟩⟩

private def localA : Origin := ⟨31⟩
private def localB : Origin := ⟨37⟩
private def localPorts : Completion.Ports 1 := fun _ => ⟨localA, ⟨0⟩, ⟨0⟩⟩

private def outputPayloadSource : Source where
  process := .restrict localA (.restrict localB (.parallel
    (.parallel (.output ⟨0⟩ 1 1 .zero) (.input ⟨0⟩ 1 .zero))
    (.output ⟨1⟩ 0 1 .zero)))
  prefixes_unique := by decide
  origins_unique := by decide

private def outputPayloadEnvelope : Envelope where
  incoming := [(⟨0⟩, {localA})]
  messages := [(localA, {localA}), (localB, ∅)]

private def inputPayloadSource : Source where
  process := .restrict localA (.restrict localB (.parallel
    (.output ⟨0⟩ 1 0 .zero) (.input ⟨0⟩ 1 .zero)))
  prefixes_unique := by decide
  origins_unique := by decide

private def inputPayloadEnvelope : Envelope where
  incoming := [(⟨0⟩, ∅)]
  messages := [(localA, {localB}), (localB, ∅)]

private def receivedRoleSource : Source where
  process := .restrict localA (.parallel
    (.output ⟨0⟩ 0 0 .zero)
    (.input ⟨0⟩ 0 (.output ⟨1⟩ 0 0 .zero)))
  prefixes_unique := by decide
  origins_unique := by decide

private def receivedRoleEnvelope : Envelope where
  incoming := [(⟨0⟩, {localA})]
  messages := [(localA, {localA})]

private def designatedMismatchSource : Source where
  process := .restrict localA (.restrict localB (.parallel
    (.output ⟨0⟩ 0 0 .zero) (.input ⟨0⟩ 1 .zero)))
  prefixes_unique := by decide
  origins_unique := by decide

private def designatedMismatchEnvelope : Envelope where
  incoming := [(⟨0⟩, ∅)]
  messages := [(localA, ∅), (localB, {localB})]

private def emptyBoundSource : Source where
  process := .restrict localA (.restrict localB (.parallel
    (.parallel (.output ⟨0⟩ 1 1 .zero) (.input ⟨0⟩ 1 .zero))
    (.input ⟨1⟩ 0 .zero)))
  prefixes_unique := by decide
  origins_unique := by decide

private def emptyBoundEnvelope : Envelope where
  incoming := [(⟨0⟩, {localA}), (⟨1⟩, ∅)]
  messages := [(localA, {localA}), (localB, ∅)]

private def emptyBoundPorts : Completion.Ports 1 := localPorts

private def unusedExtraMessageEnvelope : Envelope :=
  {serialEnvelope with messages := serialEnvelope.messages ++ [(⟨19⟩, {⟨7⟩})]}

private def duplicateAndForeignIncoming : Envelope :=
  {duplicateMessages with incoming := [
    (⟨0⟩, {⟨19⟩}), (⟨0⟩, {⟨11⟩}), (⟨1⟩, {⟨11⟩}),
    (⟨2⟩, {⟨17⟩}), (⟨3⟩, {⟨17⟩})]}

private def emptyZeroPorts : Completion.Ports 0 := Fin.elim0

private def emptyZeroSource : Source where
  process := .zero
  prefixes_unique := by decide
  origins_unique := by decide

private def emptyZeroEnvelope : Envelope where
  incoming := []
  messages := []

private theorem serial_incoming_ok :
    validateTable (inputIds serialSource.process) serialSource.process.origins.toFinset
      serialEnvelope.incoming = .ok () := by
  apply (validateTable_ok_iff _ _ _).mpr
  unfold TableValid
  decide

private theorem serial_messages_ok :
    validateTable (orderedOrigins serialSource.process.origins.toFinset)
      serialSource.process.origins.toFinset serialEnvelope.messages = .ok () := by
  apply (validateTable_ok_iff _ _ _).mpr
  unfold TableValid
  rw [orderedOrigins_toFinset]
  decide

private theorem serial_origin_order :
    orderedOrigins serialSource.process.origins.toFinset = [⟨7⟩, ⟨11⟩, ⟨13⟩, ⟨17⟩] := by
  cbv

theorem canonical_admit_returns_the_supplied_envelope :
    validate serialPorts serialSource serialEnvelope = .ok () ∧
    ∃ verified, admit serialPorts serialSource serialEnvelope = .ok verified ∧
      verified.1.envelope = serialEnvelope := by
  have valid : Valid serialPorts serialSource serialEnvelope := by decide
  refine ⟨(validate_ok_iff serialPorts serialSource serialEnvelope).2 valid, ?_⟩
  obtain ⟨verified, accepted⟩ :=
    (admit_ok_iff serialPorts serialSource serialEnvelope).2 valid
  exact ⟨verified, accepted, verified.2⟩

theorem canonical_admit_derives_path_subject_safety :
    Completion.Source.SubjectSafe serialPorts serialSource := by
  obtain ⟨_, verified, _, _⟩ := canonical_admit_returns_the_supplied_envelope
  exact verified.1.subject_safe

theorem empty_bound_without_a_sender_is_admitted :
    emptyBoundEnvelope.inputBound ⟨1⟩ = ∅ ∧
    Offer.output ⟨0⟩ localB localB ∉ emptyBoundSource.initial.offers ∧
    ProcessSafe emptyBoundPorts emptyBoundEnvelope emptyBoundSource.process Fin.elim0 ∧
    (∃ verified, admit emptyBoundPorts emptyBoundSource emptyBoundEnvelope = .ok verified ∧
      verified.1.envelope = emptyBoundEnvelope) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · have valid : Valid emptyBoundPorts emptyBoundSource emptyBoundEnvelope := by decide
    obtain ⟨verified, accepted⟩ :=
      (admit_ok_iff emptyBoundPorts emptyBoundSource emptyBoundEnvelope).2 valid
    exact ⟨verified, accepted, verified.2⟩

theorem unused_extra_message_row_fails_while_process_is_safe :
    ProcessSafe serialPorts unusedExtraMessageEnvelope serialSource.process Fin.elim0 ∧
    validate serialPorts serialSource unusedExtraMessageEnvelope =
      .error (.messages (.extra ⟨19⟩)) := by
  refine ⟨by decide, ?_⟩
  rw [validate_eq]
  simp only [unusedExtraMessageEnvelope]
  rw [serial_incoming_ok, serial_origin_order]
  decide +kernel

theorem incoming_wrapper_errors_are_exact :
    validate serialPorts serialSource duplicateIncoming =
      .error (.incoming (.duplicate ⟨0⟩)) ∧
    validate serialPorts serialSource missingIncoming =
      .error (.incoming (.missing ⟨0⟩)) ∧
    validate serialPorts serialSource extraIncoming =
      .error (.incoming (.extra ⟨4⟩)) ∧
    validate serialPorts serialSource foreignIncoming =
      .error (.incoming (.foreignValue ⟨0⟩ ⟨19⟩)) := by
  decide +kernel

theorem incoming_duplicate_precedes_foreign_and_later_failures :
    validate originCollisionPorts serialSource duplicateAndForeignIncoming =
      .error (.incoming (.duplicate ⟨0⟩)) := by
  decide +kernel

theorem empty_zero_source_is_admitted :
    validate emptyZeroPorts emptyZeroSource emptyZeroEnvelope = .ok () ∧
    (∃ verified,
      admit emptyZeroPorts emptyZeroSource emptyZeroEnvelope = .ok verified ∧
      verified.1.envelope = emptyZeroEnvelope) := by
  have valid : Valid emptyZeroPorts emptyZeroSource emptyZeroEnvelope := by decide
  refine ⟨(validate_ok_iff emptyZeroPorts emptyZeroSource emptyZeroEnvelope).2 valid, ?_⟩
  obtain ⟨verified, accepted⟩ :=
    (admit_ok_iff emptyZeroPorts emptyZeroSource emptyZeroEnvelope).2 valid
  exact ⟨verified, accepted, verified.2⟩

theorem origin_candidates_are_ascending :
    orderedOrigins ({⟨7⟩, ⟨11⟩, ⟨13⟩, ⟨17⟩} : Finset Origin) =
      [⟨7⟩, ⟨11⟩, ⟨13⟩, ⟨17⟩] := by
  cbv

theorem message_wrapper_errors_are_exact :
    validate serialPorts serialSource duplicateMessages =
      .error (.messages (.duplicate ⟨7⟩)) ∧
    validate serialPorts serialSource missingMessages =
      .error (.messages (.missing ⟨7⟩)) ∧
    validate serialPorts serialSource extraMessages =
      .error (.messages (.extra ⟨19⟩)) ∧
    validate serialPorts serialSource foreignMessages =
      .error (.messages (.foreignValue ⟨7⟩ ⟨19⟩)) := by
  constructor
  · rw [validate_eq]; simp only [duplicateMessages]; rw [serial_incoming_ok, serial_origin_order]; decide +kernel
  constructor
  · rw [validate_eq]; simp only [missingMessages]; rw [serial_incoming_ok, serial_origin_order]; decide +kernel
  constructor
  · rw [validate_eq]; simp only [extraMessages]; rw [serial_incoming_ok, serial_origin_order]; decide +kernel
  · rw [validate_eq]; simp only [foreignMessages]; rw [serial_incoming_ok, serial_origin_order]; decide +kernel

theorem profile_collision_wrapper_errors_are_exact :
    validate originCollisionPorts serialSource serialEnvelope =
      .error (.profile (.originCollision 0 1 ⟨7⟩)) ∧
    validate producerCollisionPorts serialSource serialEnvelope =
      .error (.profile (.producerCollision 0 1 ⟨0⟩)) ∧
    validate consumerCollisionPorts serialSource serialEnvelope =
      .error (.profile (.consumerCollision 0 1 ⟨0⟩)) := by
  constructor
  · rw [validate_eq, serial_incoming_ok, serial_messages_ok]; decide +kernel
  constructor
  · rw [validate_eq, serial_incoming_ok, serial_messages_ok]; decide +kernel
  · rw [validate_eq, serial_incoming_ok, serial_messages_ok]; decide +kernel

theorem profile_missing_wrapper_errors_are_exact :
    validate missingOriginPorts serialSource serialEnvelope =
      .error (.profile (.missingOrigin 0 ⟨19⟩)) ∧
    validate missingProducerPorts serialSource serialEnvelope =
      .error (.profile (.missingProducer 0 ⟨99⟩)) ∧
    validate missingConsumerPorts serialSource serialEnvelope =
      .error (.profile (.missingConsumer 0 ⟨99⟩)) := by
  constructor
  · rw [validate_eq, serial_incoming_ok, serial_messages_ok]; decide +kernel
  constructor
  · rw [validate_eq, serial_incoming_ok, serial_messages_ok]; decide +kernel
  · rw [validate_eq, serial_incoming_ok, serial_messages_ok]; decide +kernel

theorem output_payload_failure_is_source_bound :
    validate localPorts outputPayloadSource outputPayloadEnvelope =
      .error (.process (.outputPayload ⟨1⟩ localB localA)) := by
  rw [validate_eq]
  have incoming : validateTable (inputIds outputPayloadSource.process)
      outputPayloadSource.process.origins.toFinset outputPayloadEnvelope.incoming = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    decide
  have messages : validateTable (orderedOrigins outputPayloadSource.process.origins.toFinset)
      outputPayloadSource.process.origins.toFinset outputPayloadEnvelope.messages = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    rw [orderedOrigins_toFinset]
    decide
  have profile : validateProfile localPorts outputPayloadSource = .ok () := by
    apply (validateProfile_ok_iff _ _).mpr
    unfold ProfileValid Function.Injective
    decide
  rw [incoming, messages, profile]
  decide +kernel

theorem input_payload_failure_is_source_bound :
    validate localPorts inputPayloadSource inputPayloadEnvelope =
      .error (.process (.inputPayload ⟨0⟩ localA localB)) := by
  rw [validate_eq]
  have incoming : validateTable (inputIds inputPayloadSource.process)
      inputPayloadSource.process.origins.toFinset inputPayloadEnvelope.incoming = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    decide
  have messages : validateTable (orderedOrigins inputPayloadSource.process.origins.toFinset)
      inputPayloadSource.process.origins.toFinset inputPayloadEnvelope.messages = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    rw [orderedOrigins_toFinset]
    decide
  have profile : validateProfile localPorts inputPayloadSource = .ok () := by
    apply (validateProfile_ok_iff _ _).mpr
    unfold ProfileValid Function.Injective
    decide
  rw [incoming, messages, profile]
  decide +kernel

theorem received_payload_cannot_be_reused_in_an_unauthorized_role :
    validate localPorts receivedRoleSource receivedRoleEnvelope =
      .error (.process (.subject (.output ⟨1⟩) localA 0
        .unauthorizedProtectedUse)) := by
  rw [validate_eq]
  have incoming : validateTable (inputIds receivedRoleSource.process)
      receivedRoleSource.process.origins.toFinset receivedRoleEnvelope.incoming = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    decide
  have messages : validateTable (orderedOrigins receivedRoleSource.process.origins.toFinset)
      receivedRoleSource.process.origins.toFinset receivedRoleEnvelope.messages = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    rw [orderedOrigins_toFinset]
    decide
  have profile : validateProfile localPorts receivedRoleSource = .ok () := by
    apply (validateProfile_ok_iff _ _).mpr
    unfold ProfileValid Function.Injective
    decide
  rw [incoming, messages, profile]
  decide +kernel

theorem designated_occurrence_reports_its_exact_origin_mismatch :
    validate localPorts designatedMismatchSource designatedMismatchEnvelope =
      .error (.process (.subject (.output ⟨0⟩) localB 0
        .designatedOriginMismatch)) := by
  rw [validate_eq]
  have incoming : validateTable (inputIds designatedMismatchSource.process)
      designatedMismatchSource.process.origins.toFinset designatedMismatchEnvelope.incoming = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    decide
  have messages : validateTable (orderedOrigins designatedMismatchSource.process.origins.toFinset)
      designatedMismatchSource.process.origins.toFinset designatedMismatchEnvelope.messages = .ok () := by
    apply (validateTable_ok_iff _ _ _).mpr
    unfold TableValid
    rw [orderedOrigins_toFinset]
    decide
  have profile : validateProfile localPorts designatedMismatchSource = .ok () := by
    apply (validateProfile_ok_iff _ _).mpr
    unfold ProfileValid Function.Injective
    decide
  rw [incoming, messages, profile]
  decide +kernel

end Minerva.Process.Scoped.CompletionFlowValidationExamples

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.canonical_admit_returns_the_supplied_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.canonical_admit_returns_the_supplied_envelope

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.canonical_admit_derives_path_subject_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.canonical_admit_derives_path_subject_safety

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.empty_bound_without_a_sender_is_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.empty_bound_without_a_sender_is_admitted

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.unused_extra_message_row_fails_while_process_is_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.unused_extra_message_row_fails_while_process_is_safe

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.incoming_wrapper_errors_are_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.incoming_wrapper_errors_are_exact

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.incoming_duplicate_precedes_foreign_and_later_failures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.incoming_duplicate_precedes_foreign_and_later_failures

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.empty_zero_source_is_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.empty_zero_source_is_admitted

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.origin_candidates_are_ascending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.origin_candidates_are_ascending

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.message_wrapper_errors_are_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.message_wrapper_errors_are_exact

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.profile_collision_wrapper_errors_are_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.profile_collision_wrapper_errors_are_exact

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.profile_missing_wrapper_errors_are_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.profile_missing_wrapper_errors_are_exact

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.output_payload_failure_is_source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.output_payload_failure_is_source_bound

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.input_payload_failure_is_source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.input_payload_failure_is_source_bound

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.received_payload_cannot_be_reused_in_an_unauthorized_role' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.received_payload_cannot_be_reused_in_an_unauthorized_role

/-- info: 'Minerva.Process.Scoped.CompletionFlowValidationExamples.designated_occurrence_reports_its_exact_origin_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CompletionFlowValidationExamples.designated_occurrence_reports_its_exact_origin_mismatch
