import Minerva.Verification.DependentPayload.WriterCorrespondence
import Minerva.Process.Scoped.AcknowledgedHandoff

/-! Actual generated returns bind complete packets to a closed name-sensitive protocol.
The handoff is logical administration; native communication and authority remain separate. -/

namespace Minerva.Verification.DependentPayload.WriterHandoff

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written)
open dependent_payload.collection (Input)
open Minerva.Process
open Minerva.Process.Scoped
open MinervaOrder.Spine

/-- A singleton name association retains the canonical generated packet. -/
structure Binding where
  names : Handoff.Names
  packet : Packet

def Binding.packetAt (binding : Binding) (origin : Origin) : Option Packet :=
  if origin = binding.names.owner then some binding.packet else none

theorem Binding.packetAt_bound (binding : Binding) :
    binding.packetAt binding.names.owner = some binding.packet := by
  simp [Binding.packetAt]

theorem Binding.packetAt_unbound (binding : Binding) (origin : Origin)
    (different : origin ≠ binding.names.owner) : binding.packetAt origin = none := by
  simp [Binding.packetAt, different]

/-- Successful generated production, including its actual restoration function. -/
structure Receipt (input : Input) (capacity index remaining : Usize) (before : U32) where
  owner : Produced
  back : core.result.Result Produced dependent_payload.continuation.Error → U32
  after : Usize
  returned : dependent_writer.produce input capacity index remaining before =
    ok (.Ok owner, back, after)

def Receipt.bind {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : Receipt input capacity index remaining before) (names : Handoff.Names) : Binding :=
  ⟨names, receipt.owner.packet⟩

/-- Admission follows the return equation, not the generated record's shape. -/
theorem Receipt.laws {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : Receipt input capacity index remaining before) :
    WriterCorrespondence.ProducedValid receipt.owner ∧ receipt.owner.writer.resource = before ∧
      WriterModel.Checked input receipt.owner.packet ∧ receipt.owner.packet.index = index ∧
      receipt.back = WriterCorrespondence.productionBack before := by
  obtain ⟨completion, _, represented, restored, valid, checked⟩ :=
    WriterCorrespondence.produce_actual receipt.returned
  refine ⟨valid, ?_, checked, ?_, restored⟩
  · rw [represented]
    rfl
  · rw [represented]
    rfl

inductive Event where
  | handoff (packet : Packet)
  | write (packet : Packet)
  | release (packet : Packet)

def Event.packet : Event → Packet
  | .handoff packet | .write packet | .release packet => packet

/-- Only receipt of the name is administrative in the writer phase projection. -/
def Event.model : Event → Option WriterModel.Event
  | .handoff _ => none
  | .write packet => some (.write packet)
  | .release packet => some (.release packet)

/-- Metadata decoding needs represented-state evidence to justify a work occurrence. -/
def Binding.decode (binding : Binding) (event : Zipper.Event) : Option Event :=
  if event = AcknowledgedHandoff.sendEvent binding.names then some (.handoff binding.packet)
  else if event = AcknowledgedHandoff.workEvent then some (.write binding.packet)
  else if event = AcknowledgedHandoff.ackEvent binding.names then some (.release binding.packet)
  else none

theorem Binding.decode_handoff (binding : Binding) :
    binding.decode (AcknowledgedHandoff.sendEvent binding.names) = some (.handoff binding.packet) := by
  simp [Binding.decode]

theorem Binding.decode_write (binding : Binding) :
    binding.decode AcknowledgedHandoff.workEvent = some (.write binding.packet) := by
  simp [Binding.decode, AcknowledgedHandoff.sendEvent, AcknowledgedHandoff.workEvent]

theorem Binding.decode_release (binding : Binding) :
    binding.decode (AcknowledgedHandoff.ackEvent binding.names) = some (.release binding.packet) := by
  simp [Binding.decode, AcknowledgedHandoff.sendEvent, AcknowledgedHandoff.workEvent,
    AcknowledgedHandoff.ackEvent]

theorem Binding.decode_packet {binding : Binding} {event : Zipper.Event} {decoded : Event}
    (returned : binding.decode event = some decoded) : decoded.packet = binding.packet := by
  unfold Binding.decode at returned
  split_ifs at returned <;> cases returned <;> rfl

theorem Binding.decode_foreign_send (binding : Binding) (payload : Origin)
    (different : payload ≠ binding.names.owner) :
    binding.decode (.send ⟨0⟩ ⟨0⟩ binding.names.channel payload) = none := by
  simp [Binding.decode, AcknowledgedHandoff.sendEvent, AcknowledgedHandoff.workEvent,
    AcknowledgedHandoff.ackEvent, different]

theorem Binding.decode_foreign_ack (binding : Binding) (payload : Origin)
    (different : payload ≠ binding.names.owner) :
    binding.decode (.receive ⟨1⟩ ⟨1⟩ payload payload) = none := by
  simp [Binding.decode, AcknowledgedHandoff.sendEvent, AcknowledgedHandoff.workEvent,
    AcknowledgedHandoff.ackEvent, different]

def Binding.decodeWord (binding : Binding) : List Zipper.Event → Option (List Event)
  | [] => some []
  | event :: events => do
      let decoded ← binding.decode event
      let rest ← binding.decodeWord events
      pure (decoded :: rest)

def observed (word : List Event) : List WriterModel.Event := word.filterMap Event.model

def Binding.state (binding : Binding) (before : U32) : AcknowledgedHandoff.Stage → WriterModel.State
  | .offered | .received => .pending binding.packet before
  | .worked => .written binding.packet
  | .acknowledged => .released binding.packet

theorem Binding.state_packet (binding : Binding) (before : U32)
    (stage : AcknowledgedHandoff.Stage) : (binding.state before stage).packet = binding.packet := by
  cases stage <;> rfl

theorem Binding.decodeWord_packets {binding : Binding} {events : List Zipper.Event}
    {word : List Event} (returned : binding.decodeWord events = some word) :
    ∀ event ∈ word, event.packet = binding.packet := by
  induction events generalizing word with
  | nil =>
      cases returned
      simp
  | cons event events ih =>
      cases decoded : binding.decode event with
      | none => simp [Binding.decodeWord, decoded] at returned
      | some first =>
          cases rest : binding.decodeWord events with
          | none => simp [Binding.decodeWord, decoded, rest] at returned
          | some tail =>
              have same : first :: tail = word := by
                simpa [Binding.decodeWord, decoded, rest] using returned
              subst word
              intro value member
              rcases List.mem_cons.mp member with head | later
              · subst value
                exact Binding.decode_packet decoded
              · exact ih rest value later

/-- Each protocol step records the handoff or advances the represented writer phase. -/
theorem advance_projection (binding : Binding) (before : U32)
    {first last : AcknowledgedHandoff.Stage} {event : Zipper.Event}
    (step : AcknowledgedHandoff.Advance binding.names first event last) :
    ∃ decoded, binding.decode event = some decoded ∧
      match decoded.model with
      | none => binding.state before last = binding.state before first
      | some modeled => WriterModel.Step (binding.state before first) modeled (binding.state before last) := by
  cases step with
  | send => exact ⟨.handoff binding.packet, binding.decode_handoff, rfl⟩
  | work => exact ⟨.write binding.packet, binding.decode_write, .write binding.packet before⟩
  | ack => exact ⟨.release binding.packet, binding.decode_release, .release binding.packet⟩

/-- Every prefix retains complete packets; no failed metadata decode is erased. -/
theorem path_projection (binding : Binding) (before : U32)
    {first last : AcknowledgedHandoff.Stage} {events : List Zipper.Event}
    (path : (AcknowledgedHandoff.system binding.names).Path events first last) :
    ∃ word, binding.decodeWord events = some word ∧
      WriterModel.Run (binding.state before first) (observed word) (binding.state before last) ∧
      ∀ event ∈ word, event.packet = binding.packet := by
  induction path with
  | nil => exact ⟨[], rfl, .nil _, by simp⟩
  | @cons event first middle last events step _ ih =>
      obtain ⟨word, decodedRest, run, _⟩ := ih
      obtain ⟨decoded, decodedFirst, projected⟩ := advance_projection binding before step
      have decodedWord : binding.decodeWord (event :: events) = some (decoded :: word) := by
        simp [Binding.decodeWord, decodedFirst, decodedRest]
      refine ⟨decoded :: word, decodedWord, ?_, Binding.decodeWord_packets decodedWord⟩
      cases modeled : decoded.model with
      | none =>
          simp only [modeled] at projected
          simpa [observed, modeled, projected] using run
      | some event =>
          simp only [modeled] at projected
          simpa [observed, modeled] using WriterModel.Run.cons projected run

def protocolWord (names : Handoff.Names) : List Zipper.Event :=
  [AcknowledgedHandoff.sendEvent names, AcknowledgedHandoff.workEvent,
    AcknowledgedHandoff.ackEvent names]

def completedWord (binding : Binding) : List Event :=
  [.handoff binding.packet, .write binding.packet, .release binding.packet]

theorem Binding.decode_protocol (binding : Binding) :
    binding.decodeWord (protocolWord binding.names) = some (completedWord binding) := by
  simp [protocolWord, completedWord, Binding.decodeWord, Binding.decode_handoff,
    Binding.decode_write, Binding.decode_release]

theorem observed_completion (binding : Binding) :
    observed (completedWord binding) = [.write binding.packet, .release binding.packet] := rfl

/-- A pending write needs at most the one handoff step before its work occurrence. -/
theorem model_step_realization (binding : Binding) (before : U32)
    (first : AcknowledgedHandoff.Stage) {event : WriterModel.Event} {next : WriterModel.State}
    (step : WriterModel.Step (binding.state before first) event next) :
    ∃ last events word, (AcknowledgedHandoff.system binding.names).Path events first last ∧
      Zipper.system.Path events (AcknowledgedHandoff.cut binding.names first)
        (AcknowledgedHandoff.cut binding.names last) ∧
      binding.decodeWord events = some word ∧ observed word = [event] ∧
      binding.state before last = next ∧ events.length ≤ 2 := by
  cases first with
  | offered =>
      cases step
      have path : (AcknowledgedHandoff.system binding.names).Path
          [AcknowledgedHandoff.sendEvent binding.names, AcknowledgedHandoff.workEvent] .offered .worked :=
        .cons .send (.cons .work (.nil _))
      refine ⟨.worked, [AcknowledgedHandoff.sendEvent binding.names, AcknowledgedHandoff.workEvent],
        [.handoff binding.packet, .write binding.packet], path,
        (AcknowledgedHandoff.path_iff _ _ _ _).mpr ⟨.worked, path, rfl⟩, ?_, rfl, rfl, by simp⟩
      simp [Binding.decodeWord, Binding.decode_handoff, Binding.decode_write]
  | received =>
      cases step
      have path : (AcknowledgedHandoff.system binding.names).Path
          [AcknowledgedHandoff.workEvent] .received .worked := .cons .work (.nil _)
      refine ⟨.worked, [AcknowledgedHandoff.workEvent], [.write binding.packet],
        path, (AcknowledgedHandoff.path_iff _ _ _ _).mpr ⟨.worked, path, rfl⟩,
        ?_, rfl, rfl, by simp⟩
      simp [Binding.decodeWord, Binding.decode_write]
  | worked =>
      cases step
      have path : (AcknowledgedHandoff.system binding.names).Path
          [AcknowledgedHandoff.ackEvent binding.names] .worked .acknowledged := .cons .ack (.nil _)
      refine ⟨.acknowledged, [AcknowledgedHandoff.ackEvent binding.names], [.release binding.packet],
        path, (AcknowledgedHandoff.path_iff _ _ _ _).mpr ⟨.acknowledged, path, rfl⟩,
        ?_, rfl, rfl, by simp⟩
      simp [Binding.decodeWord, Binding.decode_release]
  | acknowledged => cases step

theorem Binding.state_final_iff (binding : Binding) (before : U32)
    (stage : AcknowledgedHandoff.Stage) :
    WriterModel.Final (binding.state before stage) ↔ stage = .acknowledged := by
  cases stage <;> simp [Binding.state, WriterModel.Final]

/-- Terminal reflection includes the receiver and its captured-name acknowledgement. -/
theorem terminal_correspondence (binding : Binding) (before : U32)
    (stage : AcknowledgedHandoff.Stage) :
    Zipper.system.Terminal (AcknowledgedHandoff.cut binding.names stage) ↔
      WriterModel.Terminal (binding.state before stage) := by
  rw [AcknowledgedHandoff.terminal_iff, WriterModel.terminal_iff_final, Binding.state_final_iff]

theorem enabled_correspondence (binding : Binding) (before : U32)
    (stage : AcknowledgedHandoff.Stage) :
    (AcknowledgedHandoff.cut binding.names stage).erase.enabled = true ↔
      WriterModel.Enabled (binding.state before stage) := by
  rw [AcknowledgedHandoff.enabled_iff, WriterModel.enabled_iff]
  cases stage <;> simp [Binding.state, WriterModel.State.obligation]

/-- The exact packet remains associated with the owner name across every physical prefix. -/
theorem raw_path_projection (binding : Binding) (before : U32)
    {actions : List Scoped.Action} {next : Scoped.State}
    (path : Scoped.system.Path actions (AcknowledgedHandoff.source binding.names).initial next) :
    ∃ stage events word, events.map Zipper.Event.action = actions ∧
      (AcknowledgedHandoff.system binding.names).Path events .offered stage ∧
      next = (AcknowledgedHandoff.cut binding.names stage).erase ∧
      binding.decodeWord events = some word ∧
      WriterModel.Run (.pending binding.packet before) (observed word) (binding.state before stage) ∧
      (binding.state before stage).packet = binding.packet ∧
      binding.packetAt binding.names.owner = some binding.packet ∧
      ∀ event ∈ word, event.packet = binding.packet := by
  rw [← AcknowledgedHandoff.initial_erase] at path
  obtain ⟨events, stage, erased, phases, represented⟩ :=
    (AcknowledgedHandoff.raw_path_iff binding.names .offered actions next).mp path
  obtain ⟨word, decoded, run, packets⟩ := path_projection binding before phases
  exact ⟨stage, events, word, erased, phases, represented, decoded, run,
    binding.state_packet before stage, binding.packetAt_bound, packets⟩

/-- Actual calls and callback composition accompany the name-sensitive closed realization. -/
theorem complete_from_receipt {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : Receipt input capacity index remaining before) (names : Handoff.Names) :
    ∃ next writeBack releaseBack,
      dependent_writer.Produced.write receipt.owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released receipt.owner.packet, releaseBack) ∧
      receipt.back (.Ok (writeBack (.Written (releaseBack (.Released receipt.owner.packet))))) =
        WriterModel.numeral receipt.owner.packet.completion ∧
      WriterModel.Checked input receipt.owner.packet ∧ next.packet = receipt.owner.packet ∧
      receipt.owner.packet.index = index ∧
      Zipper.system.Path (protocolWord names) (AcknowledgedHandoff.cut names .offered)
        (AcknowledgedHandoff.cut names .acknowledged) ∧
      (receipt.bind names).decodeWord (protocolWord names) = some (completedWord (receipt.bind names)) ∧
      observed (completedWord (receipt.bind names)) =
        [.write receipt.owner.packet, .release receipt.owner.packet] ∧
      Zipper.system.Terminal (AcknowledgedHandoff.cut names .acknowledged) ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.readiness = .blocked ∧
      (receipt.bind names).packetAt names.owner = some receipt.owner.packet := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, _, checked, _, packet, slot⟩ :=
    WriterCorrespondence.complete_from_return receipt.returned
  have phasePath : (AcknowledgedHandoff.system names).Path (protocolWord names) .offered .acknowledged :=
    .cons .send (.cons .work (.cons .ack (.nil _)))
  have physical := (AcknowledgedHandoff.path_iff names .offered (protocolWord names)
    (AcknowledgedHandoff.cut names .acknowledged)).mpr ⟨.acknowledged, phasePath, rfl⟩
  exact ⟨next, writeBack, releaseBack, write, release, restore, checked, packet, slot,
    physical, (receipt.bind names).decode_protocol, observed_completion _,
    (AcknowledgedHandoff.terminal_iff names .acknowledged).mpr rfl,
    AcknowledgedHandoff.acknowledged_blocked names, (receipt.bind names).packetAt_bound⟩

end Minerva.Verification.DependentPayload.WriterHandoff

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.packetAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.packetAt

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.packetAt_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.packetAt_bound

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.packetAt_unbound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.packetAt_unbound

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Receipt.bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Receipt.bind

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Receipt.laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Receipt.laws

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Event.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Event.packet

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Event.model' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Event.model

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_handoff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_handoff

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_write

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_release

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_foreign_send' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_foreign_send

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_foreign_ack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_foreign_ack

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decodeWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decodeWord

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.observed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.observed

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.state

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.state_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.state_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decodeWord_packets' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decodeWord_packets

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.advance_projection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.advance_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.path_projection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.path_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.protocolWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.protocolWord

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.completedWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.completedWord

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_protocol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.decode_protocol

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.observed_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.observed_completion

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.model_step_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.model_step_realization

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.Binding.state_final_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.Binding.state_final_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.terminal_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.terminal_correspondence

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.enabled_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.enabled_correspondence

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.raw_path_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.raw_path_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoff.complete_from_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoff.complete_from_receipt
