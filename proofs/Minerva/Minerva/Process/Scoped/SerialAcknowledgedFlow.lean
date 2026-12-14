import Minerva.Process.Scoped.CompletionFlowValidation
import Minerva.Process.Scoped.SerialAcknowledgedHandoff

set_option autoImplicit false

/-! Checked finite flow for the canonical two-contact serial source.
The source and completion ports remain those of `SerialAcknowledgedHandoff`.
Each incoming and message bound contains its contact's owner origin. -/

namespace Minerva.Process.Scoped.SerialAcknowledgedFlow

open SerialAcknowledgedHandoff
open Completion.Flow

def envelope (names : Names) : Envelope where
  incoming := [
    (⟨0⟩, {names.first.owner}), (⟨1⟩, {names.first.owner}),
    (⟨2⟩, {names.second.owner}), (⟨3⟩, {names.second.owner})]
  messages := [
    (names.first.channel, {names.first.owner}), (names.first.owner, {names.first.owner}),
    (names.second.channel, {names.second.owner}), (names.second.owner, {names.second.owner})]

private theorem source_inputIds (names : Names) :
    inputIds (source names).process = [⟨1⟩, ⟨3⟩, ⟨0⟩, ⟨2⟩] := by
  cbv

private theorem source_origins (names : Names) :
    (source names).process.origins.toFinset =
      {names.first.channel, names.first.owner, names.second.channel, names.second.owner} := by
  change (Assembly.closePublic (interface names) (.parallel component peer)).origins.toFinset = _
  rw [Assembly.closePublic_origins]
  have noPrivate : (Process.parallel component peer).origins = 0 := by cbv
  rw [noPrivate, add_zero]
  ext origin
  simp [Assembly.publicOrigins, interface]

private theorem inputBound_zero (names : Names) :
    (envelope names).inputBound ⟨0⟩ = {names.first.owner} := rfl

private theorem inputBound_two (names : Names) :
    (envelope names).inputBound ⟨2⟩ = {names.second.owner} := rfl

private theorem messageBound_first_channel (names : Names) :
    (envelope names).messageBound names.first.channel = {names.first.owner} := by
  simp [Envelope.messageBound, Envelope.messageBound.lookup, envelope]

private theorem messageBound_first_owner (names : Names) :
    (envelope names).messageBound names.first.owner = {names.first.owner} := by
  simp [Envelope.messageBound, Envelope.messageBound.lookup, envelope, names.first.separate]

private theorem messageBound_second_channel (names : Names) :
    (envelope names).messageBound names.second.channel = {names.second.owner} := by
  simp [Envelope.messageBound, Envelope.messageBound.lookup, envelope,
    names.channel_channel, names.owner_channel]

private theorem messageBound_second_owner (names : Names) :
    (envelope names).messageBound names.second.owner = {names.second.owner} := by
  simp [Envelope.messageBound, Envelope.messageBound.lookup, envelope,
    names.channel_owner, names.owner_owner, names.second.separate]

private theorem shape (names : Names) : Shape (source names) (envelope names) := by
  unfold Shape
  rw [source_inputIds, source_origins]
  simp [envelope, names.first.separate, names.second.separate,
    names.channel_channel, names.channel_owner, names.owner_channel, names.owner_owner]
  decide

private theorem process_safe (names : Names) :
    ProcessSafe (completionPorts names) (envelope names) (source names).process Fin.elim0 := by
  cbv
  simp [BoundEnvironment.extend, Fin.cases, Fin.induction, Fin.induction.go,
    Envelope.inputBound, Envelope.inputBound.lookup,
    Envelope.messageBound, Envelope.messageBound.lookup, Completion.AllowedSubject,
    Completion.MayEqual, completionPorts, Fin.forall_fin_succ,
    names.first.separate, names.second.separate, names.channel_channel,
    names.channel_owner, names.owner_channel, names.owner_owner, Ne.symm names.first.separate,
    Ne.symm names.second.separate, Ne.symm names.channel_owner, Ne.symm names.channel_channel]

/-- Each protected channel has its contact's singleton message bound. -/
theorem message_channel (names : Names) (contact : Fin 2) :
    (envelope names).messageBound (completionPorts names contact).origin =
      {(contactNames names contact).owner} := by
  fin_cases contact
  · simpa [completionPorts, contactNames] using messageBound_first_channel names
  · simpa [completionPorts, contactNames] using messageBound_second_channel names

/-- Each owner subject has its contact's singleton message bound. -/
theorem message_owner (names : Names) (contact : Fin 2) :
    (envelope names).messageBound (contactNames names contact).owner =
      {(contactNames names contact).owner} := by
  fin_cases contact
  · simpa [contactNames] using messageBound_first_owner names
  · simpa [contactNames] using messageBound_second_owner names

/-- The designated channel input has its contact's singleton receive bound. -/
theorem input_consumer (names : Names) (contact : Fin 2) :
    (envelope names).inputBound (completionPorts names contact).consumer =
      {(contactNames names contact).owner} := by
  fin_cases contact
  · simpa [completionPorts, contactNames] using inputBound_zero names
  · simpa [completionPorts, contactNames] using inputBound_two names

theorem valid (names : Names) :
    Valid (completionPorts names) (source names) (envelope names) := by
  refine ⟨shape names, ?_, ?_, ?_, completion_occurrences_present names, ?_, process_safe names⟩
  · intro i j equality
    fin_cases i <;> fin_cases j
    · rfl
    · simp [completionPorts, names.channel_channel] at equality
    · simp [completionPorts, Ne.symm names.channel_channel] at equality
    · rfl
  · intro i j equality
    fin_cases i <;> fin_cases j
    · rfl
    · simp [completionPorts] at equality
    · simp [completionPorts] at equality
    · rfl
  · intro i j equality
    fin_cases i <;> fin_cases j
    · rfl
    · simp [completionPorts] at equality
    · simp [completionPorts] at equality
    · rfl
  · intro i
    rw [source_origins]
    fin_cases i <;> simp [completionPorts]

theorem checked (names : Names) :
    check (completionPorts names) (source names) (envelope names) = true :=
  (check_iff _ _ _).mpr (valid names)

def verified (names : Names) : VerifiedEnvelope (source names) (completionPorts names) :=
  ⟨envelope names, checked names⟩

theorem verified_envelope (names : Names) :
    (verified names).envelope = envelope names := rfl

theorem validated (names : Names) :
    Diagnostics.validate (completionPorts names) (source names) (envelope names) = .ok () :=
  (Diagnostics.validate_ok_iff _ _ _).mpr (valid names)

theorem admitted (names : Names) :
    Diagnostics.admit (completionPorts names) (source names) (envelope names) =
      .ok ⟨verified names, verified_envelope names⟩ := by
  unfold Diagnostics.admit
  split
  · rename_i error result
    rw [validated] at result
    cases result
  · rfl

end Minerva.Process.Scoped.SerialAcknowledgedFlow

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.message_channel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.message_channel

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.message_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.message_owner

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.input_consumer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.input_consumer

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.valid

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.checked

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.verified_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.verified_envelope

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.validated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.validated

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedFlow.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedFlow.admitted
