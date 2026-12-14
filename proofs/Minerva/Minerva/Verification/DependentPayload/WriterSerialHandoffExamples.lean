import Minerva.Verification.DependentPayload.WriterSerialHandoff

set_option autoImplicit false

/-! One inhabited finite source hosts two actual producer returns and no credit.
Its allowance boundaries are fourteen, eight and two; the first callback changes
the original scalar ninety-one to one before the second supplied call. -/

namespace Minerva.Verification.DependentPayload.WriterSerialHandoffExamples

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open dependent_payload.continuation (Completion)
open dependent_writer (Packet)
open Minerva.Process.Scoped
open WriterSerialHandoff
open scoped BigOperators

private def names : SerialAcknowledgedHandoff.Names where
  first := ⟨⟨7⟩, ⟨11⟩, by decide⟩
  second := ⟨⟨13⟩, ⟨17⟩, by decide⟩
  channel_channel := by decide
  channel_owner := by decide
  owner_channel := by decide
  owner_owner := by decide

private def firstCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def secondCompletion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Zero, .Two .One⟩

private def firstPacket : Packet := ⟨0#usize, firstCompletion⟩
private def secondPacket : Packet := ⟨2#usize, secondCompletion⟩

private theorem firstRun :
    dependent_payload.continuation.run .One 5#usize 0#usize 14#usize =
      ok (.Ok firstCompletion, 8#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem secondRun :
    dependent_payload.continuation.run .Two 5#usize 2#usize 8#usize =
      ok (.Ok secondCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private def firstReceipt : WriterHandoff.Receipt .One 5#usize 0#usize 14#usize 91#u32 where
  owner := WriterCorrespondence.pending firstPacket 91#u32
  back := WriterCorrespondence.productionBack 91#u32
  after := 8#usize
  returned := WriterCorrespondence.produce_exact 91#u32 firstRun

private def secondReceipt : WriterHandoff.Receipt .Two 5#usize 2#usize 8#usize 1#u32 where
  owner := WriterCorrespondence.pending secondPacket 1#u32
  back := WriterCorrespondence.productionBack 1#u32
  after := 2#usize
  returned := WriterCorrespondence.produce_exact 1#u32 secondRun

private def inputs : Fin 2 → Input := Fin.cases .One (Fin.cases .Two Fin.elim0)
private def indices : Fin 2 → Usize := Fin.cases 0#usize (Fin.cases 2#usize Fin.elim0)
private def allowances : Fin 3 → Usize :=
  Fin.cases 14#usize (Fin.cases 8#usize (Fin.cases 2#usize Fin.elim0))
private def stores : Fin 3 → U32 :=
  Fin.cases 91#u32 (Fin.cases 1#u32 (Fin.cases 1#u32 Fin.elim0))

private def receipts : WriterTurnover.Receipts inputs (fun _ => 5#usize) indices allowances stores :=
  Fin.cases firstReceipt (Fin.cases secondReceipt (fun impossible => Fin.elim0 impossible))

private theorem allowanceLinked : WriterTurnover.AllowanceLinked receipts (fun _ => 0) := by
  intro contact
  fin_cases contact <;> rfl

private theorem storeLinked : WriterTurnover.StoreLinked receipts := by
  intro contact
  fin_cases contact
  all_goals
    apply UScalar.eq_of_val_eq
    rfl

/-- The two concrete supplied returns retain their distinct packets, slots and allowances. -/
theorem two_actual_returns :
    dependent_writer.produce .One 5#usize 0#usize 14#usize 91#u32 =
      ok (.Ok firstReceipt.owner, firstReceipt.back, 8#usize) ∧
    dependent_writer.produce .Two 5#usize 2#usize 8#usize 1#u32 =
      ok (.Ok secondReceipt.owner, secondReceipt.back, 2#usize) ∧
    (binding names receipts 0).packet = firstPacket ∧
    (binding names receipts 1).packet = secondPacket ∧
    firstPacket ≠ secondPacket ∧
    WriterTurnover.AllowanceLinked receipts (fun _ => 0) ∧
    WriterTurnover.StoreLinked receipts := by
  refine ⟨firstReceipt.returned, secondReceipt.returned, rfl, rfl, ?_, allowanceLinked, storeLinked⟩
  intro same
  have slot := congrArg Packet.index same
  have value := congrArg (fun value : Usize => value.val) slot
  change (0 : Nat) = 2 at value
  omega

/-- The first actual restoration changes ninety-one to one; the second starts at one. -/
theorem both_actual_callback_chains :
    (stores 0).val = 91 ∧ (stores 1).val = 1 ∧ (stores 2).val = 1 ∧
    ∀ contact : Fin 2, ∃ next writeBack releaseBack,
      dependent_writer.Produced.write (receipts contact).owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next =
        ok (.Released (receipts contact).owner.packet, releaseBack) ∧
      (receipts contact).back
          (.Ok (writeBack (.Written (releaseBack (.Released (receipts contact).owner.packet))))) =
        stores contact.succ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro contact
  obtain ⟨next, writeBack, releaseBack, _, write, release, restore, _⟩ :=
    actual_completion names receipts storeLinked contact
  exact ⟨next, writeBack, releaseBack, write, release, restore⟩

/-- Replacing the first restored scalar by its original ninety-one violates linkage. -/
theorem wrong_successor_scalar_refused :
    ¬ 91#u32 = WriterModel.numeral firstReceipt.owner.packet.completion := by
  intro same
  have value := congrArg (fun value : U32 => value.val) same
  change (91 : Nat) = 1 at value
  omega

/-- Restoring fourteen after the first return of eight cannot have zero added credit. -/
theorem allowance_reset_without_credit_refused :
    ¬ (14#usize).val = firstReceipt.after.val + 0 := by decide

/-- The same single source records both exact packets, with no third receipt at its exit. -/
theorem complete_serial_source_and_packets :
    Zipper.system.Path (SerialAcknowledgedHandoff.protocolWord names)
      (SerialAcknowledgedHandoff.cut names .offered0)
      (SerialAcknowledgedHandoff.cut names .acknowledged) ∧
    (SerialAcknowledgedHandoff.protocolWord names).length = 6 ∧
    trace names receipts (SerialAcknowledgedHandoff.protocolWord names) =
      [(0, .handoff firstPacket), (0, .write firstPacket), (0, .release firstPacket),
        (1, .handoff secondPacket), (1, .write secondPacket), (1, .release secondPacket)] ∧
    (allowances 2).val = 2 ∧ (stores 2).val = 1 ∧
    (allowances 2).val + ∑ contact : Fin 2, WriterTurnover.cost (inputs contact) =
      (allowances 0).val := by
  have completed := two_contact_completion names receipts storeLinked allowanceLinked
  exact ⟨completed.1, rfl, trace_protocol names receipts, rfl, rfl, completed.2.1⟩

/-- Second operational entry uses the first actual scalar restoration and remainder. -/
theorem current_second_entry_uses_restored_scalar :
    Zipper.system.Path (SerialAcknowledgedHandoff.phaseWord names .offered1)
      (SerialAcknowledgedHandoff.cut names .offered0) (SerialAcknowledgedHandoff.cut names .offered1) ∧
    state names receipts 0 .offered1 = .released firstPacket ∧
    state names receipts 1 .offered1 = .pending secondPacket 1#u32 ∧
    (allowances 1).val = firstReceipt.after.val ∧
    Prefix.output ⟨3⟩ ∈ (SerialAcknowledgedHandoff.cut names .offered1).erase.frontier ∧
    Prefix.input ⟨2⟩ ∈ (SerialAcknowledgedHandoff.cut names .offered1).erase.frontier ∧
    Zipper.Step (SerialAcknowledgedHandoff.cut names .offered1)
      (.send ⟨3⟩ ⟨2⟩ ⟨13⟩ ⟨17⟩) (SerialAcknowledgedHandoff.cut names .received1) := by
  obtain ⟨path, first, second, budget, entry⟩ := second_entry_linked names receipts storeLinked allowanceLinked
  exact ⟨path, first, second, budget, (SerialAcknowledgedHandoff.second_exposed names).1,
    (SerialAcknowledgedHandoff.second_exposed names).2, entry⟩

/-- Local release of contact zero does not terminate the serial source. -/
theorem first_view_terminal_while_second_send_enabled :
    WriterModel.Terminal (state names receipts 0 .offered1) ∧
    ¬ Zipper.system.Terminal (SerialAcknowledgedHandoff.cut names .offered1) ∧
    Zipper.Step (SerialAcknowledgedHandoff.cut names .offered1)
      (SerialAcknowledgedHandoff.sendEvent names 1) (SerialAcknowledgedHandoff.cut names .received1) :=
  ⟨(first_terminal_source_live names receipts).1,
    (first_terminal_source_live names receipts).2, SerialAcknowledgedHandoff.advance_realize names .send1⟩

/-- Familiar local metadata with the wrong serial occurrence or owner cannot bind contact one. -/
theorem foreign_serial_metadata_refused :
    decode names receipts 1 (.send ⟨0⟩ ⟨0⟩ ⟨13⟩ ⟨17⟩) = none ∧
    decode names receipts 1 (.send ⟨3⟩ ⟨2⟩ ⟨13⟩ ⟨11⟩) = none ∧
    decode names receipts 1 (.receive ⟨4⟩ ⟨3⟩ ⟨17⟩ ⟨11⟩) = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- A pending local writer view does not expose the source's still dormant second sender. -/
theorem early_second_entry_refused_despite_local_enabledness :
    WriterModel.Enabled (state names receipts 1 .offered0) ∧
    ∀ next, ¬ Zipper.Step (SerialAcknowledgedHandoff.cut names .offered0)
      (SerialAcknowledgedHandoff.sendEvent names 1) next := by
  constructor
  · exact ⟨.write secondPacket, .written secondPacket, .write secondPacket 1#u32⟩
  · intro next legal
    obtain ⟨after, advance, _⟩ :=
      (SerialAcknowledgedHandoff.step_iff names .offered0
        (SerialAcknowledgedHandoff.sendEvent names 1) next).mp legal
    cases advance

/-- The first packet association survives, while its retired send cannot be replayed. -/
theorem retired_first_send_cannot_replay :
    (binding names receipts 0).packetAt names.first.owner = some firstPacket ∧
    Prefix.output ⟨0⟩ ∈ consumed
      ((SerialAcknowledgedHandoff.phaseWord names .offered1).map Zipper.Event.action) ∧
    ∀ input next, ¬ Minerva.Process.Scoped.Step (SerialAcknowledgedHandoff.cut names .offered1).erase
      (.communicate ⟨0⟩ input) next := by
  have path := Zipper.erase_path (second_entry_linked names receipts storeLinked allowanceLinked).1
  rw [SerialAcknowledgedHandoff.initial_erase] at path
  have retired := (SerialAcknowledgedHandoff.first_retired names).1
  exact ⟨(binding names receipts 0).packetAt_bound, retired,
    fun input next => SerialAcknowledgedHandoff.no_replay names path ⟨0⟩ retired input next⟩

/-- The first acknowledgement completes only its local writer; the second local trace is empty. -/
theorem first_ack_prefix_keeps_second_writer_pending :
    (binding names receipts 0).decodeWord
        (projectWord names 0 (SerialAcknowledgedHandoff.phaseWord names .offered1)) =
      some (WriterHandoff.completedWord (binding names receipts 0)) ∧
    (binding names receipts 1).decodeWord
        (projectWord names 1 (SerialAcknowledgedHandoff.phaseWord names .offered1)) = some [] ∧
    WriterModel.Run (state names receipts 0 .offered0)
      [.write firstPacket, .release firstPacket] (state names receipts 0 .offered1) ∧
    WriterModel.Run (state names receipts 1 .offered0) [] (state names receipts 1 .offered1) :=
  ⟨rfl, rfl, .cons (.write firstPacket 91#u32) (.cons (.release firstPacket) (.nil _)), .nil _⟩

/-- The live serial boundary retains four names and differs from the old two-name terminal cut. -/
theorem serial_boundary_is_not_old_terminal_cut :
    SerialAcknowledgedHandoff.cut names .offered1 ≠
      AcknowledgedHandoff.cut names.first .acknowledged := by
  intro same
  have size := congrArg (fun cut : Zipper.Cut => cut.allocated.card) same
  change (4 : Nat) = 2 at size
  omega

/-- Every raw prefix of the inhabited source preserves both exact actual producer equations. -/
theorem all_raw_prefixes_keep_actual_returns {actions : List Action} {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path actions (SerialAcknowledgedHandoff.source names).initial next) :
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
        dependent_writer.produce (inputs contact) 5#usize (indices contact)
            (allowances contact.castSucc) (stores contact.castSucc) =
          ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
        WriterModel.Checked (inputs contact) (receipts contact).owner.packet ∧
        (receipts contact).owner.packet.index = indices contact :=
  raw_path_projection names receipts path

/-- Semantic completion safety retains actual packets even though the conservative checker rejects. -/
theorem all_raw_prefixes_keep_semantic_completion {actions : List Action}
    {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path actions (SerialAcknowledgedHandoff.source names).initial next) :
    let ports := SerialAcknowledgedHandoff.completionPorts names
    Completion.check ports (SerialAcknowledgedHandoff.source names) = false ∧
      ∃ (stage : SerialAcknowledgedHandoff.Stage) (events : List Zipper.Event),
        events.map Zipper.Event.action = actions ∧
        next = (SerialAcknowledgedHandoff.cut names stage).erase ∧
        Completion.State.SubjectSafe ports next ∧
        ∀ contact : Fin 2,
          (state names receipts contact stage).packet = (receipts contact).owner.packet ∧
          (receipts contact).owner.packet.index = indices contact ∧
          dependent_writer.produce (inputs contact) 5#usize (indices contact)
              (allowances contact.castSucc) (stores contact.castSucc) =
            ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
          actions.count (.communicate (ports contact).producer (ports contact).consumer) =
              (consumed actions).count (.output (ports contact).producer) ∧
          actions.count (.communicate (ports contact).producer (ports contact).consumer) =
              (consumed actions).count (.input (ports contact).consumer) ∧
          actions.count (.communicate (ports contact).producer (ports contact).consumer) ≤ 1 ∧
          (Prefix.output (ports contact).producer ∈ consumed actions ↔
            Prefix.input (ports contact).consumer ∈ consumed actions) := by
  obtain ⟨stage, events, recorded, represented, safe, facts⟩ := raw_path_completion_contract names receipts path
  refine ⟨by decide, stage, events, recorded, represented, safe, ?_⟩
  intro contact
  obtain ⟨packet, _, actual, _, slot, _, _, counts⟩ := facts contact
  exact ⟨packet, slot, actual, counts⟩

/-- Both designated contacts are collected while retained names leave the final source blocked. -/
theorem final_collected_receipts_remain_blocked :
    let ports := SerialAcknowledgedHandoff.completionPorts names
    Completion.Collected ports (SerialAcknowledgedHandoff.cut names .acknowledged).erase ∧
      Completion.State.SubjectSafe ports (SerialAcknowledgedHandoff.cut names .acknowledged).erase ∧
      (SerialAcknowledgedHandoff.cut names .acknowledged).erase.readiness = .blocked ∧
      ∀ contact : Fin 2,
        (binding names receipts contact).packetAt
            (SerialAcknowledgedHandoff.contactNames names contact).owner =
          some (receipts contact).owner.packet ∧
        (receipts contact).owner.packet.index = indices contact ∧
        dependent_writer.produce (inputs contact) 5#usize (indices contact)
            (allowances contact.castSucc) (stores contact.castSucc) =
          ok (.Ok (receipts contact).owner, (receipts contact).back, (receipts contact).after) ∧
        ((SerialAcknowledgedHandoff.protocolWord names).map Zipper.Event.action).count
            (.communicate (ports contact).producer (ports contact).consumer) = 1 ∧
        WriterModel.Terminal (state names receipts contact .acknowledged) := by
  have path := SerialAcknowledgedHandoff.raw_round_trip names
  obtain ⟨_, _, _, _, safe, facts⟩ := raw_path_completion_contract names receipts path
  have collected := SerialAcknowledgedHandoff.final_collected names
  have present := SerialAcknowledgedHandoff.completion_occurrences_present names
  have counts := (Completion.Source.SubjectSafe.collected_iff
    (SerialAcknowledgedHandoff.source_subject_safe names)
    (fun contact => (present contact).2) path).mp collected
  refine ⟨collected, safe, SerialAcknowledgedHandoff.final_blocked names, ?_⟩
  intro contact
  obtain ⟨_, associated, actual, _, slot, _⟩ := facts contact
  refine ⟨associated, slot, actual, counts contact, ?_⟩
  fin_cases contact <;> exact (WriterModel.terminal_iff_final _).mpr ⟨_, rfl⟩

private theorem initialFlowCutPath :
    Minerva.Process.Scoped.system.Path [] (SerialAcknowledgedHandoff.source names).initial
      (SerialAcknowledgedHandoff.cut names .offered0).erase := by
  rw [← SerialAcknowledgedHandoff.initial_erase names]
  exact .nil _

private theorem offered1RawPath :
    Minerva.Process.Scoped.system.Path
      ([SerialAcknowledgedHandoff.sendEvent names 0,
        SerialAcknowledgedHandoff.workEvent 0,
        SerialAcknowledgedHandoff.ackEvent names 0].map Zipper.Event.action)
      (SerialAcknowledgedHandoff.source names).initial
      (SerialAcknowledgedHandoff.cut names .offered1).erase := by
  have phases : (SerialAcknowledgedHandoff.system names).Path
      [SerialAcknowledgedHandoff.sendEvent names 0,
        SerialAcknowledgedHandoff.workEvent 0,
        SerialAcknowledgedHandoff.ackEvent names 0] .offered0 .offered1 :=
    .cons .send0 (.cons .work0 (.cons .ack0 (.nil _)))
  have raw := Zipper.erase_path (SerialAcknowledgedHandoff.path_realize names phases)
  rw [SerialAcknowledgedHandoff.initial_erase names] at raw
  exact raw

/-- The initial channel send identifies the supplied whole packet through flow bounds. -/
theorem first_actual_send_packet_from_flow :
    (binding names receipts 0).packetAt names.first.owner = some firstPacket ∧
      decode names receipts 0
          (.send ⟨0⟩ ⟨0⟩ names.first.channel names.first.owner) =
        some (.handoff firstPacket) := by
  have safe := (SerialAcknowledgedFlow.verified names).cut_safe initialFlowCutPath
  have step := SerialAcknowledgedHandoff.advance_realize names .send0
  have result := send_packet_of_flow names receipts (0 : Fin 2) safe step rfl
  simpa [binding, receipts, firstReceipt, decode, WriterCorrespondence.pending,
    WriterExecution.produced, SerialAcknowledgedHandoff.contactNames,
    SerialAcknowledgedHandoff.sendEvent] using result

/-- The later raw reached send identifies its supplied packet without choosing a partner. -/
theorem reached_second_send_packet_from_flow :
    (binding names receipts 1).packetAt names.second.owner = some secondPacket ∧
      decode names receipts 1
          (.send ⟨3⟩ ⟨2⟩ names.second.channel names.second.owner) =
        some (.handoff secondPacket) := by
  have step := SerialAcknowledgedHandoff.advance_realize names .send1
  have result := raw_send_packet names receipts (1 : Fin 2) offered1RawPath step rfl
  have receiptAtOne : receipts (1 : Fin 2) = secondReceipt := rfl
  rw [receiptAtOne] at result
  simpa [binding, receipts, secondReceipt, decode, WriterCorrespondence.pending,
    WriterExecution.produced, SerialAcknowledgedHandoff.contactNames,
    SerialAcknowledgedHandoff.sendEvent] using result

private def wrongContactCut : Zipper.Cut :=
  ⟨(Closure.output ⟨0⟩ (0 : Fin 4) (3 : Fin 4) (Process.zero : Process 4)
      (SerialAcknowledgedHandoff.interface names)) ::ₘ 0,
    (Closure.input ⟨0⟩ (0 : Fin 4) (Process.zero : Process 5)
      (SerialAcknowledgedHandoff.interface names)) ::ₘ 0,
    Assembly.publicOrigins (SerialAcknowledgedHandoff.interface names)⟩

private def wrongContactAfter : Zipper.Cut :=
  ⟨0, 0, Assembly.publicOrigins (SerialAcknowledgedHandoff.interface names)⟩

private theorem wrongContactRawStep : Zipper.Step wrongContactCut
    (.send ⟨0⟩ ⟨0⟩ names.first.channel names.second.owner) wrongContactAfter := by
  simpa [wrongContactCut, wrongContactAfter, expose,
    SerialAcknowledgedHandoff.interface] using
    (Zipper.Step.send (n := 4) (m := 4) ⟨0⟩ ⟨0⟩ (0 : Fin 4) (3 : Fin 4) (0 : Fin 4)
      (Process.zero : Process 4) (Process.zero : Process 5)
      (SerialAcknowledgedHandoff.interface names) (SerialAcknowledgedHandoff.interface names)
      0 0 (Assembly.publicOrigins (SerialAcknowledgedHandoff.interface names)) rfl)

private theorem wrongContactCut_not_flow_safe :
    ¬ Completion.Flow.StateSafe (SerialAcknowledgedHandoff.completionPorts names)
      (SerialAcknowledgedFlow.envelope names) wrongContactCut.erase := by
  intro safe
  have member : Closure.output ⟨0⟩ (0 : Fin 4) (3 : Fin 4) (Process.zero : Process 4)
      (SerialAcknowledgedHandoff.interface names) ∈ wrongContactCut.erase.active := by
    simp [wrongContactCut, Zipper.Cut.erase]
  obtain ⟨bound, matched, checked⟩ := safe _ member
  have subjectBound : names.first.channel ∈ bound 0 := by
    simpa [SerialAcknowledgedHandoff.interface] using matched (0 : Fin 4)
  have payloadBound : names.second.owner ∈ bound 3 := by
    simpa [SerialAcknowledgedHandoff.interface] using matched (3 : Fin 4)
  have included := checked.2.1 names.first.channel subjectBound
  have foreign : names.second.owner ∈
      (SerialAcknowledgedFlow.envelope names).messageBound names.first.channel :=
    included payloadBound
  have channelBound :
      (SerialAcknowledgedFlow.envelope names).messageBound names.first.channel =
        {names.first.owner} := by
    simpa [SerialAcknowledgedHandoff.completionPorts,
      SerialAcknowledgedHandoff.contactNames] using
      SerialAcknowledgedFlow.message_channel names (0 : Fin 2)
  rw [channelBound] at foreign
  simp only [Finset.mem_singleton] at foreign
  exact names.owner_owner foreign.symm

/-- A first-channel send with the other contact's payload is a legal raw edge,
but the same endpoint cannot satisfy the checked singleton flow bound. -/
theorem raw_wrong_contact_payload_is_legal_but_flow_rejects :
    Zipper.Step wrongContactCut
        (.send ⟨0⟩ ⟨0⟩ names.first.channel names.second.owner) wrongContactAfter ∧
      Minerva.Process.Scoped.Step wrongContactCut.erase (.communicate ⟨0⟩ ⟨0⟩)
        wrongContactAfter.erase ∧
      ¬ Completion.Flow.StateSafe (SerialAcknowledgedHandoff.completionPorts names)
        (SerialAcknowledgedFlow.envelope names) wrongContactCut.erase ∧
      (binding names receipts 0).packetAt names.second.owner = none ∧
      decode names receipts 0
          (.send ⟨0⟩ ⟨0⟩ names.first.channel names.second.owner) = none := by
  exact ⟨wrongContactRawStep, by simpa [Zipper.Event.action] using wrongContactRawStep.erase,
    wrongContactCut_not_flow_safe, by decide, by decide⟩

end Minerva.Verification.DependentPayload.WriterSerialHandoffExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.two_actual_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.two_actual_returns

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.both_actual_callback_chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.both_actual_callback_chains

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.wrong_successor_scalar_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.wrong_successor_scalar_refused

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.allowance_reset_without_credit_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.allowance_reset_without_credit_refused

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.complete_serial_source_and_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.complete_serial_source_and_packets

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.current_second_entry_uses_restored_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.current_second_entry_uses_restored_scalar

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.first_view_terminal_while_second_send_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.first_view_terminal_while_second_send_enabled

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.foreign_serial_metadata_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.foreign_serial_metadata_refused

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.early_second_entry_refused_despite_local_enabledness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.early_second_entry_refused_despite_local_enabledness

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.retired_first_send_cannot_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.retired_first_send_cannot_replay

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.first_ack_prefix_keeps_second_writer_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.first_ack_prefix_keeps_second_writer_pending

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.serial_boundary_is_not_old_terminal_cut' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.serial_boundary_is_not_old_terminal_cut

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.all_raw_prefixes_keep_actual_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.all_raw_prefixes_keep_actual_returns

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.all_raw_prefixes_keep_semantic_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.all_raw_prefixes_keep_semantic_completion

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.final_collected_receipts_remain_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.final_collected_receipts_remain_blocked

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.first_actual_send_packet_from_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.first_actual_send_packet_from_flow

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.reached_second_send_packet_from_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.reached_second_send_packet_from_flow

/-- info: 'Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.raw_wrong_contact_payload_is_legal_but_flow_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterSerialHandoffExamples.raw_wrong_contact_payload_is_legal_but_flow_rejects
