import Minerva.Process.Scoped.SerialAcknowledgedHandoff
import Minerva.Process.Scoped.SerialAcknowledgedFlow
import Minerva.Process.Scoped.CompletionFlowCommunication
import Minerva.Verification.DependentPayload.WriterTurnover

set_option autoImplicit false

/-! Two supplied actual writer returns are associated with one finite serial source.
The second contact is the source's latent continuation, not a reset of a completed
handoff. Source occurrence identity and restored scalars grant no native chronology,
cell identity, authority, or recurring service. -/

namespace Minerva.Verification.DependentPayload.WriterSerialHandoff

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open dependent_writer (Produced Written)
open Minerva.Process
open Minerva.Process.Scoped
open MinervaOrder.Spine
open scoped BigOperators

variable {input : Fin 2 → Input} {capacity index : Fin 2 → Usize}
  {allowance : Fin 3 → Usize} {store : Fin 3 → U32}

/-- Each designated logical contact binds its own complete actual receipt. -/
def binding (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2) :
    WriterHandoff.Binding :=
  (receipts contact).bind (SerialAcknowledgedHandoff.contactNames names contact)

/-- Local phases are safety views, with no unqualified serial enabledness or terminal reflection. -/
def phase (contact : Fin 2) (stage : SerialAcknowledgedHandoff.Stage) : AcknowledgedHandoff.Stage :=
  if contact = 0 then
    match stage with
    | .offered0 => .offered
    | .received0 => .received
    | .worked0 => .worked
    | .offered1 | .received1 | .worked1 | .acknowledged => .acknowledged
  else
    match stage with
    | .offered0 | .received0 | .worked0 | .offered1 => .offered
    | .received1 => .received
    | .worked1 => .worked
    | .acknowledged => .acknowledged

/-- Exact serial occurrences and names are relabeled into one old local protocol. -/
def projectEvent (names : SerialAcknowledgedHandoff.Names) (contact : Fin 2) (event : Zipper.Event) :
    List Zipper.Event :=
  if event = SerialAcknowledgedHandoff.sendEvent names contact then
    [AcknowledgedHandoff.sendEvent (SerialAcknowledgedHandoff.contactNames names contact)]
  else if event = SerialAcknowledgedHandoff.workEvent contact then [AcknowledgedHandoff.workEvent]
  else if event = SerialAcknowledgedHandoff.ackEvent names contact then
    [AcknowledgedHandoff.ackEvent (SerialAcknowledgedHandoff.contactNames names contact)]
  else []

def projectWord (names : SerialAcknowledgedHandoff.Names) (contact : Fin 2) (events : List Zipper.Event) :
    List Zipper.Event := events.flatMap (projectEvent names contact)

/-- Metadata is interpreted only after exact serial occurrence and name matching. -/
def decode (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (contact : Fin 2) (event : Zipper.Event) : Option WriterHandoff.Event :=
  if event = SerialAcknowledgedHandoff.sendEvent names contact then
    some (.handoff (receipts contact).owner.packet)
  else if event = SerialAcknowledgedHandoff.workEvent contact then
    some (.write (receipts contact).owner.packet)
  else if event = SerialAcknowledgedHandoff.ackEvent names contact then
    some (.release (receipts contact).owner.packet)
  else none

def state (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (contact : Fin 2) (stage : SerialAcknowledgedHandoff.Stage) : WriterModel.State :=
  (binding names receipts contact).state (store contact.castSucc) (phase contact stage)

/-- Both local projections retain the actual whole packet at every serial prefix. -/
theorem state_packet (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (contact : Fin 2) (stage : SerialAcknowledgedHandoff.Stage) :
    (state names receipts contact stage).packet = (receipts contact).owner.packet :=
  WriterHandoff.Binding.state_packet _ _ _

/-- The same bound receipt supplies the actual call, original scalar, slot and callback. -/
theorem binding_laws (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2) :
    dependent_writer.produce (input contact) (capacity contact) (index contact)
        (allowance contact.castSucc) (store contact.castSucc) =
      ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
    (binding names receipts contact).packetAt (SerialAcknowledgedHandoff.contactNames names contact).owner =
      some (receipts contact).owner.packet ∧
    WriterCorrespondence.ProducedValid (receipts contact).owner ∧
    (receipts contact).owner.writer.resource = store contact.castSucc ∧
    WriterModel.Checked (input contact) (receipts contact).owner.packet ∧
    (receipts contact).owner.packet.index = index contact ∧
    (receipts contact).back = WriterCorrespondence.productionBack (store contact.castSucc) :=
  ⟨(receipts contact).returned, (binding names receipts contact).packetAt_bound,
    (receipts contact).laws⟩

/-- Actual channel metadata identifies the receipt packet through the checked flow.
No partner, serial phase, or native invocation is inferred from the receipt alone. -/
theorem send_packet_of_flow (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2)
    {before after : Zipper.Cut} {output : OutputId} {receiver : InputId}
    {subject payload : Origin}
    (safe : Completion.Flow.StateSafe (SerialAcknowledgedHandoff.completionPorts names)
      (SerialAcknowledgedFlow.envelope names) before.erase)
    (step : Zipper.Step before (.send output receiver subject payload) after)
    (channel : subject = (SerialAcknowledgedHandoff.completionPorts names contact).origin) :
    (binding names receipts contact).packetAt payload = some (receipts contact).owner.packet ∧
      decode names receipts contact (.send output receiver subject payload) =
        some (.handoff (receipts contact).owner.packet) := by
  obtain ⟨sent, heard, carried, _⟩ := safe.send_bounds step
  have producer : output = (SerialAcknowledgedHandoff.completionPorts names contact).producer :=
    (Completion.AllowedSubject.output_subject_iff sent contact).mpr channel
  have consumer : receiver = (SerialAcknowledgedHandoff.completionPorts names contact).consumer :=
    (Completion.AllowedSubject.input_subject_iff heard contact).mpr channel
  have owner : payload = (SerialAcknowledgedHandoff.contactNames names contact).owner := by
    apply Finset.mem_singleton.mp
    simpa only [channel, SerialAcknowledgedFlow.message_channel] using carried
  subst output receiver subject payload
  have event : Zipper.Event.send
      (SerialAcknowledgedHandoff.completionPorts names contact).producer
      (SerialAcknowledgedHandoff.completionPorts names contact).consumer
      (SerialAcknowledgedHandoff.completionPorts names contact).origin
      (SerialAcknowledgedHandoff.contactNames names contact).owner =
      SerialAcknowledgedHandoff.sendEvent names contact := by
    fin_cases contact <;> rfl
  refine ⟨(binding names receipts contact).packetAt_bound, ?_⟩
  rw [event]
  simp [decode]

/-- Every reached raw cut uses the same admitted envelope and whole actual receipt. -/
theorem raw_send_packet (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2)
    {actions : List Action} {before after : Zipper.Cut}
    {output : OutputId} {receiver : InputId} {subject payload : Origin}
    (path : Scoped.system.Path actions (SerialAcknowledgedHandoff.source names).initial before.erase)
    (step : Zipper.Step before (.send output receiver subject payload) after)
    (channel : subject = (SerialAcknowledgedHandoff.completionPorts names contact).origin) :
    (binding names receipts contact).packetAt payload = some (receipts contact).owner.packet ∧
      decode names receipts contact (.send output receiver subject payload) =
        some (.handoff (receipts contact).owner.packet) := by
  apply send_packet_of_flow names receipts contact _ step channel
  simpa only [SerialAcknowledgedFlow.verified_envelope] using
    (SerialAcknowledgedFlow.verified names).cut_safe path

/-- No metadata other than the three exact occurrences decodes for this contact. -/
theorem decode_iff (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (contact : Fin 2) (event : Zipper.Event) :
    (decode names receipts contact event).isSome = true ↔
      event = SerialAcknowledgedHandoff.sendEvent names contact ∨
      event = SerialAcknowledgedHandoff.workEvent contact ∨
      event = SerialAcknowledgedHandoff.ackEvent names contact := by
  simp only [decode]
  split_ifs <;> simp_all

/-- Each raw serial advance projects to the exact old acknowledged phase or stutters. -/
theorem advance_projection (names : SerialAcknowledgedHandoff.Names) (contact : Fin 2)
    {first last : SerialAcknowledgedHandoff.Stage} {event : Zipper.Event}
    (step : SerialAcknowledgedHandoff.Advance names first event last) :
    (AcknowledgedHandoff.system (SerialAcknowledgedHandoff.contactNames names contact)).Path
      (projectEvent names contact event) (phase contact first) (phase contact last) := by
  cases step <;> fin_cases contact
  all_goals
    simp [projectEvent, phase, SerialAcknowledgedHandoff.sendEvent,
      SerialAcknowledgedHandoff.workEvent, SerialAcknowledgedHandoff.ackEvent,
      SerialAcknowledgedHandoff.contactNames]
    first
      | exact .nil _
      | exact .cons AcknowledgedHandoff.Advance.send (.nil _)
      | exact .cons AcknowledgedHandoff.Advance.work (.nil _)
      | exact .cons AcknowledgedHandoff.Advance.ack (.nil _)

/-- Exact source steps change at most one local writer phase; handoff is administrative. -/
theorem writer_advance_projection (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2)
    {first last : SerialAcknowledgedHandoff.Stage} {event : Zipper.Event}
    (step : SerialAcknowledgedHandoff.Advance names first event last) :
    match decode names receipts contact event with
    | none => state names receipts contact last = state names receipts contact first
    | some decoded => match decoded.model with
      | none => state names receipts contact last = state names receipts contact first
      | some modeled =>
          WriterModel.Step (state names receipts contact first) modeled
            (state names receipts contact last) := by
  cases step <;> fin_cases contact
  all_goals
    simp [decode, state, binding, WriterHandoff.Receipt.bind,
      WriterHandoff.Binding.state, WriterHandoff.Event.model, phase,
      SerialAcknowledgedHandoff.sendEvent, SerialAcknowledgedHandoff.workEvent,
      SerialAcknowledgedHandoff.ackEvent] <;>
      first
      | exact WriterModel.Step.write _ _
      | exact WriterModel.Step.release _

/-- Every supplied path retains all contact-local steps in their original order. -/
theorem phase_path_projection (names : SerialAcknowledgedHandoff.Names) (contact : Fin 2)
    {first last : SerialAcknowledgedHandoff.Stage} {events : List Zipper.Event}
    (path : (SerialAcknowledgedHandoff.system names).Path events first last) :
    (AcknowledgedHandoff.system (SerialAcknowledgedHandoff.contactNames names contact)).Path
      (projectWord names contact events) (phase contact first) (phase contact last) := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih =>
      simpa only [projectWord, List.flatMap_cons] using
        (advance_projection names contact step).append ih

/-- Relabeling and packet decoding agree, including the other contact's empty replies. -/
theorem decode_projectWord (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (contact : Fin 2) (events : List Zipper.Event) :
    (binding names receipts contact).decodeWord (projectWord names contact events) =
      some (events.filterMap (decode names receipts contact)) := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      change (binding names receipts contact).decodeWord
          (projectEvent names contact event ++ projectWord names contact events) =
        some ((event :: events).filterMap (decode names receipts contact))
      rw [List.filterMap_cons]
      by_cases sent : event = SerialAcknowledgedHandoff.sendEvent names contact
      · have decoded : (binding names receipts contact).decode
            (AcknowledgedHandoff.sendEvent (SerialAcknowledgedHandoff.contactNames names contact)) =
          some (.handoff (receipts contact).owner.packet) :=
          (binding names receipts contact).decode_handoff
        rw [projectEvent, if_pos sent, decode, if_pos sent]
        simp only [List.singleton_append, WriterHandoff.Binding.decodeWord,
          decoded, ih]
        rfl
      · by_cases worked : event = SerialAcknowledgedHandoff.workEvent contact
        · have decoded : (binding names receipts contact).decode AcknowledgedHandoff.workEvent =
            some (.write (receipts contact).owner.packet) :=
            (binding names receipts contact).decode_write
          rw [projectEvent, if_neg sent, if_pos worked, decode, if_neg sent, if_pos worked]
          simp only [List.singleton_append, WriterHandoff.Binding.decodeWord,
            decoded, ih]
          rfl
        · by_cases acknowledged : event = SerialAcknowledgedHandoff.ackEvent names contact
          · have decoded : (binding names receipts contact).decode
                (AcknowledgedHandoff.ackEvent (SerialAcknowledgedHandoff.contactNames names contact)) =
              some (.release (receipts contact).owner.packet) :=
              (binding names receipts contact).decode_release
            rw [projectEvent, if_neg sent, if_neg worked, if_pos acknowledged,
              decode, if_neg sent, if_neg worked, if_pos acknowledged]
            simp only [List.singleton_append, WriterHandoff.Binding.decodeWord,
              decoded, ih]
            rfl
          · rw [projectEvent, if_neg sent, if_neg worked, if_neg acknowledged,
              decode, if_neg sent, if_neg worked, if_neg acknowledged]
            exact ih

/-- Exact per-contact packet words refine the existing writer model at every prefix. -/
theorem path_projection (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2)
    {first last : SerialAcknowledgedHandoff.Stage} {events : List Zipper.Event}
    (path : (SerialAcknowledgedHandoff.system names).Path events first last) :
    (binding names receipts contact).decodeWord (projectWord names contact events) =
        some (events.filterMap (decode names receipts contact)) ∧
      WriterModel.Run (state names receipts contact first)
        (WriterHandoff.observed (events.filterMap (decode names receipts contact)))
        (state names receipts contact last) ∧
      ∀ event ∈ events.filterMap (decode names receipts contact),
        event.packet = (receipts contact).owner.packet := by
  have projected := phase_path_projection names contact path
  obtain ⟨word, decoded, run, packets⟩ :=
    WriterHandoff.path_projection (binding names receipts contact) (store contact.castSucc) projected
  have same : word = events.filterMap (decode names receipts contact) :=
    Option.some.inj (decoded.symm.trans (decode_projectWord names receipts contact events))
  subst word
  exact ⟨decode_projectWord names receipts contact events, run, packets⟩

/-- Serial occurrence relabeling yields one complete old local protocol for each contact. -/
theorem project_protocol (names : SerialAcknowledgedHandoff.Names) (contact : Fin 2) :
    projectWord names contact (SerialAcknowledgedHandoff.protocolWord names) =
      WriterHandoff.protocolWord (SerialAcknowledgedHandoff.contactNames names contact) := by
  fin_cases contact <;>
    simp [projectWord, projectEvent, SerialAcknowledgedHandoff.protocolWord,
      SerialAcknowledgedHandoff.phaseWord,
      SerialAcknowledgedHandoff.sendEvent, SerialAcknowledgedHandoff.workEvent,
      SerialAcknowledgedHandoff.ackEvent, SerialAcknowledgedHandoff.contactNames,
      WriterHandoff.protocolWord]

/-- Complete serial decoding uses the same receipt binding as the actual generated calls. -/
theorem decode_protocol (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2) :
    (SerialAcknowledgedHandoff.protocolWord names).filterMap (decode names receipts contact) =
      WriterHandoff.completedWord (binding names receipts contact) := by
  apply Option.some.inj
  rw [← decode_projectWord, project_protocol]
  exact (binding names receipts contact).decode_protocol

/-- Both canonical phase calls restore the supplied successor scalar of this same contact. -/
theorem actual_completion (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (linked : WriterTurnover.StoreLinked receipts) (contact : Fin 2) :
    ∃ next writeBack releaseBack,
      dependent_writer.produce (input contact) (capacity contact) (index contact)
          (allowance contact.castSucc) (store contact.castSucc) =
        ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
      dependent_writer.Produced.write (receipts contact).owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next =
        ok (.Released (receipts contact).owner.packet, releaseBack) ∧
      (receipts contact).back
          (.Ok (writeBack (.Written (releaseBack (.Released (receipts contact).owner.packet))))) =
        store contact.succ ∧
      next.packet = (binding names receipts contact).packet ∧
      WriterModel.Checked (input contact) (binding names receipts contact).packet ∧
      (binding names receipts contact).packet.index = index contact := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, _, checked, _, packet, slot⟩ :=
    WriterCorrespondence.complete_from_return (receipts contact).returned
  exact ⟨next, writeBack, releaseBack, (receipts contact).returned, write, release,
    restore.trans (linked contact).symm, packet, checked, slot⟩

/-- A standard contact tag distinguishes equal packet data at different occurrences. -/
def trace (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (events : List Zipper.Event) : List (Fin 2 × WriterHandoff.Event) :=
  events.filterMap fun event =>
    match decode names receipts 0 event with
    | some first => some (0, first)
    | none => (decode names receipts 1 event).map fun second => (1, second)

/-- The full source word records both complete packets in the exact six-event order. -/
theorem trace_protocol (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) :
    trace names receipts (SerialAcknowledgedHandoff.protocolWord names) =
      [(0, .handoff (receipts 0).owner.packet), (0, .write (receipts 0).owner.packet),
        (0, .release (receipts 0).owner.packet), (1, .handoff (receipts 1).owner.packet),
        (1, .write (receipts 1).owner.packet), (1, .release (receipts 1).owner.packet)] := by
  simp [trace, decode, SerialAcknowledgedHandoff.protocolWord, SerialAcknowledgedHandoff.phaseWord,
    SerialAcknowledgedHandoff.sendEvent, SerialAcknowledgedHandoff.workEvent,
    SerialAcknowledgedHandoff.ackEvent]

/-- Each contact's model completes along its occurrence projection of the same serial word. -/
theorem complete_projection (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) (contact : Fin 2) :
    (binding names receipts contact).decodeWord
        (projectWord names contact (SerialAcknowledgedHandoff.protocolWord names)) =
      some (WriterHandoff.completedWord (binding names receipts contact)) ∧
    WriterModel.Run (state names receipts contact .offered0)
      [.write (receipts contact).owner.packet, .release (receipts contact).owner.packet]
      (state names receipts contact .acknowledged) := by
  constructor
  · rw [project_protocol]
    exact (binding names receipts contact).decode_protocol
  · fin_cases contact <;> exact WriterModel.complete _ _

/-- The actual first acknowledgement exposes the current second entry at its linked scalar. -/
theorem second_entry_linked (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (stores : WriterTurnover.StoreLinked receipts)
    (allowances : WriterTurnover.AllowanceLinked receipts (fun _ => 0)) :
    Zipper.system.Path (SerialAcknowledgedHandoff.phaseWord names .offered1)
      (SerialAcknowledgedHandoff.cut names .offered0) (SerialAcknowledgedHandoff.cut names .offered1) ∧
    state names receipts 0 .offered1 = .released (receipts 0).owner.packet ∧
    state names receipts 1 .offered1 =
      .pending (receipts 1).owner.packet (state names receipts 0 .offered1).store ∧
    (allowance 1).val = (receipts 0).after.val ∧
    Zipper.Step (SerialAcknowledgedHandoff.cut names .offered1)
      (SerialAcknowledgedHandoff.sendEvent names 1) (SerialAcknowledgedHandoff.cut names .received1) := by
  refine ⟨?_, rfl, ?_, ?_, SerialAcknowledgedHandoff.advance_realize names .send1⟩
  · apply SerialAcknowledgedHandoff.path_realize
    exact .cons .send0 (.cons .work0 (.cons .ack0 (.nil _)))
  · change WriterModel.State.pending (receipts 1).owner.packet (store 1) =
      .pending (receipts 1).owner.packet (WriterModel.numeral (receipts 0).owner.packet.completion)
    rw [show store 1 = WriterModel.numeral (receipts 0).owner.packet.completion by
      simpa using stores (0 : Fin 2)]
  · simpa using allowances (0 : Fin 2)

/-- The first local writer is terminal while the same serial source enables contact two. -/
theorem first_terminal_source_live (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store) :
    WriterModel.Terminal (state names receipts 0 .offered1) ∧
    ¬ Zipper.system.Terminal (SerialAcknowledgedHandoff.cut names .offered1) := by
  constructor
  · exact (WriterModel.terminal_iff_final _).mpr ⟨(receipts 0).owner.packet, rfl⟩
  · intro terminal
    exact terminal _ _ (SerialAcknowledgedHandoff.advance_realize names .send1)

/-- Every raw zipper prefix of this same source retains both actual receipt associations. -/
theorem zipper_path_projection (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    {events : List Zipper.Event} {next : Zipper.Cut}
    (path : Zipper.system.Path events (SerialAcknowledgedHandoff.cut names .offered0) next) :
    ∃ stage, next = SerialAcknowledgedHandoff.cut names stage ∧
      ∀ contact : Fin 2,
        (AcknowledgedHandoff.system (SerialAcknowledgedHandoff.contactNames names contact)).Path
          (projectWord names contact events) (phase contact .offered0) (phase contact stage) ∧
        (binding names receipts contact).decodeWord (projectWord names contact events) =
          some (events.filterMap (decode names receipts contact)) ∧
        WriterModel.Run (state names receipts contact .offered0)
          (WriterHandoff.observed (events.filterMap (decode names receipts contact)))
          (state names receipts contact stage) ∧
        (state names receipts contact stage).packet = (receipts contact).owner.packet ∧
        (binding names receipts contact).packetAt
            (SerialAcknowledgedHandoff.contactNames names contact).owner =
          some (receipts contact).owner.packet ∧
        dependent_writer.produce (input contact) (capacity contact) (index contact)
            (allowance contact.castSucc) (store contact.castSucc) =
          ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
        WriterModel.Checked (input contact) (receipts contact).owner.packet ∧
        (receipts contact).owner.packet.index = index contact ∧
        (receipts contact).owner.writer.resource = store contact.castSucc ∧
        (receipts contact).back = WriterCorrespondence.productionBack (store contact.castSucc) ∧
        ∀ event ∈ events.filterMap (decode names receipts contact),
          event.packet = (receipts contact).owner.packet := by
  obtain ⟨stage, phases, represented⟩ :=
    (SerialAcknowledgedHandoff.path_iff names .offered0 events next).mp path
  refine ⟨stage, represented, ?_⟩
  intro contact
  obtain ⟨decoded, modeled, packets⟩ := path_projection names receipts contact phases
  obtain ⟨actual, associated, _, scalar, checked, slot, callback⟩ := binding_laws names receipts contact
  exact ⟨phase_path_projection names contact phases, decoded, modeled,
    state_packet names receipts contact stage, associated, actual, checked, slot, scalar, callback, packets⟩

/-- Raw source words retain their exact endpoint; only the per-contact view relabels occurrences. -/
theorem raw_path_projection (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    {actions : List Action} {next : Scoped.State}
    (path : Scoped.system.Path actions (SerialAcknowledgedHandoff.source names).initial next) :
    ∃ stage events,
      events.map Zipper.Event.action = actions ∧
      next = (SerialAcknowledgedHandoff.cut names stage).erase ∧
      ∀ contact : Fin 2,
        (AcknowledgedHandoff.system (SerialAcknowledgedHandoff.contactNames names contact)).Path
          (projectWord names contact events) (phase contact .offered0) (phase contact stage) ∧
        WriterModel.Run (state names receipts contact .offered0)
          (WriterHandoff.observed (events.filterMap (decode names receipts contact)))
          (state names receipts contact stage) ∧
        (state names receipts contact stage).packet = (receipts contact).owner.packet ∧
        (binding names receipts contact).packetAt
            (SerialAcknowledgedHandoff.contactNames names contact).owner =
          some (receipts contact).owner.packet ∧
        dependent_writer.produce (input contact) (capacity contact) (index contact)
            (allowance contact.castSucc) (store contact.castSucc) =
          ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
        WriterModel.Checked (input contact) (receipts contact).owner.packet ∧
        (receipts contact).owner.packet.index = index contact := by
  rw [← SerialAcknowledgedHandoff.initial_erase] at path
  obtain ⟨events, stage, erased, phases, represented⟩ :=
    (SerialAcknowledgedHandoff.raw_path_iff names .offered0 actions next).mp path
  refine ⟨stage, events, erased, represented, ?_⟩
  intro contact
  obtain ⟨_, modeled, _⟩ := path_projection names receipts contact phases
  obtain ⟨actual, associated, _, _, checked, slot, _⟩ := binding_laws names receipts contact
  exact ⟨phase_path_projection names contact phases, modeled, state_packet names receipts contact stage,
    associated, actual, checked, slot⟩

/-- Every raw prefix keeps its actual receipts and the semantic completion-port ledger.
The occurrence budgets describe this logical source, not native custody or service. -/
theorem raw_path_completion_contract (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    {actions : List Action} {next : Scoped.State}
    (path : Scoped.system.Path actions (SerialAcknowledgedHandoff.source names).initial next) :
    let ports := SerialAcknowledgedHandoff.completionPorts names
    ∃ (stage : SerialAcknowledgedHandoff.Stage) (events : List Zipper.Event),
      events.map Zipper.Event.action = actions ∧
      next = (SerialAcknowledgedHandoff.cut names stage).erase ∧
      Completion.State.SubjectSafe ports next ∧
      ∀ contact : Fin 2,
        (state names receipts contact stage).packet = (receipts contact).owner.packet ∧
        (binding names receipts contact).packetAt
            (SerialAcknowledgedHandoff.contactNames names contact).owner =
          some (receipts contact).owner.packet ∧
        dependent_writer.produce (input contact) (capacity contact) (index contact)
            (allowance contact.castSucc) (store contact.castSucc) =
          ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
        WriterModel.Checked (input contact) (receipts contact).owner.packet ∧
        (receipts contact).owner.packet.index = index contact ∧
        next.frontier.count (.output (ports contact).producer) +
            (Completion.suspended next).count (.output (ports contact).producer) +
            (consumed actions).count (.output (ports contact).producer) = 1 ∧
        next.frontier.count (.input (ports contact).consumer) +
            (Completion.suspended next).count (.input (ports contact).consumer) +
            (consumed actions).count (.input (ports contact).consumer) = 1 ∧
        actions.count (.communicate (ports contact).producer (ports contact).consumer) =
            (consumed actions).count (.output (ports contact).producer) ∧
        actions.count (.communicate (ports contact).producer (ports contact).consumer) =
            (consumed actions).count (.input (ports contact).consumer) ∧
        actions.count (.communicate (ports contact).producer (ports contact).consumer) ≤ 1 ∧
        (Prefix.output (ports contact).producer ∈ consumed actions ↔
          Prefix.input (ports contact).consumer ∈ consumed actions) := by
  obtain ⟨stage, events, recorded, represented, views⟩ := raw_path_projection names receipts path
  refine ⟨stage, events, recorded, represented,
    (SerialAcknowledgedFlow.verified names).subject_safe path, ?_⟩
  intro contact
  obtain ⟨_, _, packet, associated, actual, checked, slot⟩ := views contact
  exact ⟨packet, associated, actual, checked, slot,
    SerialAcknowledgedHandoff.completion_ledger names path contact⟩

/-- Finite source completion and actual callback links use exactly these two supplied receipts. -/
theorem two_contact_completion (names : SerialAcknowledgedHandoff.Names)
    (receipts : WriterTurnover.Receipts input capacity index allowance store)
    (stores : WriterTurnover.StoreLinked receipts)
    (allowances : WriterTurnover.AllowanceLinked receipts (fun _ => 0)) :
    Zipper.system.Path (SerialAcknowledgedHandoff.protocolWord names)
      (SerialAcknowledgedHandoff.cut names .offered0)
      (SerialAcknowledgedHandoff.cut names .acknowledged) ∧
    (allowance 2).val + ∑ contact : Fin 2, WriterTurnover.cost (input contact) =
      (allowance 0).val ∧
    ∀ contact : Fin 2,
      (binding names receipts contact).decodeWord
          (projectWord names contact (SerialAcknowledgedHandoff.protocolWord names)) =
        some (WriterHandoff.completedWord (binding names receipts contact)) ∧
      WriterModel.Run (state names receipts contact .offered0)
        [.write (receipts contact).owner.packet, .release (receipts contact).owner.packet]
        (state names receipts contact .acknowledged) ∧
      ∃ next writeBack releaseBack,
        dependent_writer.produce (input contact) (capacity contact) (index contact)
            (allowance contact.castSucc) (store contact.castSucc) =
          ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
        dependent_writer.Produced.write (receipts contact).owner = ok (.Written next, writeBack) ∧
        dependent_writer.Written.release next =
          ok (.Released (receipts contact).owner.packet, releaseBack) ∧
        (receipts contact).back
            (.Ok (writeBack (.Written (releaseBack (.Released (receipts contact).owner.packet))))) =
          store contact.succ ∧
        next.packet = (binding names receipts contact).packet ∧
        WriterModel.Checked (input contact) (binding names receipts contact).packet ∧
        (binding names receipts contact).packet.index = index contact := by
  refine ⟨SerialAcknowledgedHandoff.round_trip names, ?_, ?_⟩
  · simpa using WriterTurnover.finite_conservation receipts (fun _ => 0) allowances
  · intro contact
    exact ⟨(complete_projection names receipts contact).1,
      (complete_projection names receipts contact).2, actual_completion names receipts stores contact⟩

end Minerva.Verification.DependentPayload.WriterSerialHandoff

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.state_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.state_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.binding_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.binding_laws

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.decode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.decode_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.advance_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.advance_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.writer_advance_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.writer_advance_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.phase_path_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.phase_path_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.decode_projectWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.decode_projectWord

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.path_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.path_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.project_protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.project_protocol

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.decode_protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.decode_protocol

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.actual_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.actual_completion

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.trace_protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.trace_protocol

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.send_packet_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.send_packet_of_flow

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.raw_send_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.raw_send_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.complete_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.complete_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.second_entry_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.second_entry_linked

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.first_terminal_source_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.first_terminal_source_live

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.zipper_path_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.zipper_path_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.raw_path_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.raw_path_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.two_contact_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.two_contact_completion

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoff.raw_path_completion_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoff.raw_path_completion_contract
