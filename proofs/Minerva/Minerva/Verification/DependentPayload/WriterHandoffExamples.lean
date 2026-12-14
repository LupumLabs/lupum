import Minerva.Verification.DependentPayload.WriterHandoff

/-! Actual generated receipts and exact logical name association; no native communication. -/

namespace Minerva.Verification.DependentPayload.WriterHandoffExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input Payload)
open dependent_payload.continuation (Completion)

private def firstCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def secondCompletion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Zero, .Two .One⟩

private def firstPacket : Packet := ⟨0#usize, firstCompletion⟩
private def secondPacket : Packet := ⟨2#usize, secondCompletion⟩

private def names : Minerva.Process.Scoped.Handoff.Names := ⟨⟨7⟩, ⟨11⟩, by decide⟩
private def otherNames : Minerva.Process.Scoped.Handoff.Names := ⟨⟨7⟩, ⟨13⟩, by decide⟩

private theorem firstRun : dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
    ok (.Ok firstCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem secondRun : dependent_payload.continuation.run .Two 5#usize 2#usize 8#usize =
    ok (.Ok secondCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem firstProduction : dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
    ok (.Ok (WriterCorrespondence.pending firstPacket 91#u32),
      WriterCorrespondence.productionBack 91#u32, 2#usize) :=
  WriterCorrespondence.produce_exact 91#u32 firstRun

private theorem secondProduction : dependent_writer.produce .Two 5#usize 2#usize 8#usize 91#u32 =
    ok (.Ok (WriterCorrespondence.pending secondPacket 91#u32),
      WriterCorrespondence.productionBack 91#u32, 2#usize) :=
  WriterCorrespondence.produce_exact 91#u32 secondRun

private theorem firstScalar : WriterModel.numeral firstCompletion = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

private theorem secondScalar : WriterModel.numeral secondCompletion = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

private def firstReceipt : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize 91#u32 where
  owner := WriterCorrespondence.pending firstPacket 91#u32
  back := WriterCorrespondence.productionBack 91#u32
  after := 2#usize
  returned := firstProduction

private def secondReceipt : WriterHandoff.Receipt .Two 5#usize 2#usize 8#usize 91#u32 where
  owner := WriterCorrespondence.pending secondPacket 91#u32
  back := WriterCorrespondence.productionBack 91#u32
  after := 2#usize
  returned := secondProduction

private abbrev firstBinding := firstReceipt.bind names
private abbrev secondBinding := secondReceipt.bind otherNames

/-- Equal written scalars retain two actual slots, complete packets and explicit name associations. -/
theorem actual_same_scalar_receipts_remain_distinct :
    dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
      ok (.Ok firstReceipt.owner, firstReceipt.back, firstReceipt.after) ∧
      dependent_writer.produce .Two 5#usize 2#usize 8#usize 91#u32 =
        ok (.Ok secondReceipt.owner, secondReceipt.back, secondReceipt.after) ∧
      WriterCorrespondence.ProducedValid firstReceipt.owner ∧
      WriterCorrespondence.ProducedValid secondReceipt.owner ∧
      WriterModel.Checked .One firstBinding.packet ∧
      WriterModel.Checked .Two secondBinding.packet ∧
      firstBinding.packet.index = 0#usize ∧ secondBinding.packet.index = 2#usize ∧
      firstBinding.packet.completion.selected = .One false ∧
      secondBinding.packet.completion.selected = .Two .Zero ∧
      firstBinding.packet.completion.collected.input = .One ∧
      secondBinding.packet.completion.collected.input = .Two ∧
      WriterModel.numeral firstBinding.packet.completion = 1#u32 ∧
      WriterModel.numeral secondBinding.packet.completion = 1#u32 ∧
      firstBinding.packet ≠ secondBinding.packet ∧
      firstBinding.packetAt names.owner = some firstPacket ∧
      secondBinding.packetAt otherNames.owner = some secondPacket ∧
      firstBinding.packetAt otherNames.owner = none ∧
      secondBinding.packetAt names.owner = none := by
  have first := firstReceipt.laws
  have second := secondReceipt.laws
  refine ⟨firstReceipt.returned, secondReceipt.returned, first.1, second.1,
    first.2.2.1, second.2.2.1, first.2.2.2.1, second.2.2.2.1,
    rfl, rfl, rfl, rfl, firstScalar, secondScalar, ?_, firstBinding.packetAt_bound,
    secondBinding.packetAt_bound, ?_, ?_⟩
  · intro same
    have indices := congrArg (fun packet : Packet => packet.index.val) same
    change (0 : Nat) = 2 at indices
    omega
  · exact firstBinding.packetAt_unbound otherNames.owner (by decide)
  · exact secondBinding.packetAt_unbound names.owner (by decide)

private def Completed {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (names : Minerva.Process.Scoped.Handoff.Names) : Prop :=
  ∃ next writeBack releaseBack,
    dependent_writer.Produced.write receipt.owner = ok (.Written next, writeBack) ∧
    dependent_writer.Written.release next = ok (.Released receipt.owner.packet, releaseBack) ∧
    receipt.back (.Ok (writeBack (.Written (releaseBack (.Released receipt.owner.packet))))) = 1#u32 ∧
    next.packet = receipt.owner.packet ∧ next.writer.resource = 1#u32 ∧
    WriterModel.Checked input receipt.owner.packet ∧ receipt.owner.packet.index = index ∧
    Minerva.Process.Scoped.Zipper.system.Path (WriterHandoff.protocolWord names)
      (Minerva.Process.Scoped.AcknowledgedHandoff.cut names .offered)
      (Minerva.Process.Scoped.AcknowledgedHandoff.cut names .acknowledged) ∧
    (receipt.bind names).decodeWord (WriterHandoff.protocolWord names) =
      some (WriterHandoff.completedWord (receipt.bind names)) ∧
    WriterHandoff.observed (WriterHandoff.completedWord (receipt.bind names)) =
      [.write receipt.owner.packet, .release receipt.owner.packet] ∧
    WriterModel.Run (.pending receipt.owner.packet before)
      [.write receipt.owner.packet, .release receipt.owner.packet] (.released receipt.owner.packet) ∧
    Minerva.Process.Scoped.Zipper.system.Terminal
      (Minerva.Process.Scoped.AcknowledgedHandoff.cut names .acknowledged) ∧
    (Minerva.Process.Scoped.AcknowledgedHandoff.cut names .acknowledged).erase.readiness = .blocked ∧
    (receipt.bind names).packetAt names.owner = some receipt.owner.packet

private theorem completed {input : Input} {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (names : Minerva.Process.Scoped.Handoff.Names)
    (scalar : WriterModel.numeral receipt.owner.packet.completion = 1#u32) :
    Completed receipt names := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, checked, retained, slot,
    physical, decoded, observed, terminal, blocked, association⟩ :=
    WriterHandoff.complete_from_receipt receipt names
  have represented := WriterCorrespondence.produced_representation receipt.owner receipt.laws.1
  rw [receipt.laws.2.1] at represented
  have canonical := WriterCorrespondence.write_exact receipt.owner.packet before
  have returned := write
  rw [represented] at returned
  have same : next = WriterCorrespondence.written receipt.owner.packet :=
    WriteOutcome.Written.inj (congrArg Prod.fst (Result.ok.inj (returned.symm.trans canonical)))
  have store : next.writer.resource = 1#u32 := by
    rw [same]
    exact scalar
  have phases : (Minerva.Process.Scoped.AcknowledgedHandoff.system names).Path
      (WriterHandoff.protocolWord names) .offered .acknowledged :=
    .cons .send (.cons .work (.cons .ack (.nil _)))
  obtain ⟨word, actualDecoded, run, _⟩ :=
    WriterHandoff.path_projection (receipt.bind names) before phases
  have wordSame : word = WriterHandoff.completedWord (receipt.bind names) :=
    Option.some.inj (actualDecoded.symm.trans decoded)
  rw [wordSame, WriterHandoff.observed_completion] at run
  exact ⟨next, writeBack, releaseBack, write, release, restore.trans scalar, retained, store,
    checked, slot, physical, decoded, observed, run, terminal, blocked, association⟩

/-- Both genuine receipts complete their actual callbacks and exact three-event logical protocols. -/
theorem both_actual_callback_chains_restore_one :
    Completed firstReceipt names ∧ Completed secondReceipt otherNames ∧
      firstReceipt.after = 2#usize ∧ secondReceipt.after = 2#usize ∧
      WriterHandoff.completedWord firstBinding =
        [.handoff firstPacket, .write firstPacket, .release firstPacket] ∧
      WriterHandoff.completedWord secondBinding =
        [.handoff secondPacket, .write secondPacket, .release secondPacket] ∧
      WriterHandoff.protocolWord names =
        [.send ⟨0⟩ ⟨0⟩ ⟨7⟩ ⟨11⟩, .peer (.silent ⟨0⟩), .receive ⟨1⟩ ⟨1⟩ ⟨11⟩ ⟨11⟩] ∧
      WriterHandoff.protocolWord otherNames =
        [.send ⟨0⟩ ⟨0⟩ ⟨7⟩ ⟨13⟩, .peer (.silent ⟨0⟩), .receive ⟨1⟩ ⟨1⟩ ⟨13⟩ ⟨13⟩] := by
  exact ⟨completed firstReceipt names firstScalar,
    completed secondReceipt otherNames secondScalar, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Metadata decoding rejects foreign names and direction changes without dropping failed events. -/
theorem decoder_retains_packet_name_and_direction :
    firstBinding.decode (Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent names) =
      some (.handoff firstPacket) ∧
      secondBinding.decode (Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent otherNames) =
        some (.handoff secondPacket) ∧
      firstBinding.decode (Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent otherNames) = none ∧
      firstBinding.decode (Minerva.Process.Scoped.AcknowledgedHandoff.ackEvent otherNames) = none ∧
      firstBinding.decode (.receive ⟨0⟩ ⟨0⟩ names.channel names.owner) = none ∧
      firstBinding.decode (.component (.silent ⟨0⟩)) = none ∧
      firstBinding.decode (.send ⟨1⟩ ⟨0⟩ names.channel names.owner) = none ∧
      firstBinding.decodeWord
        [Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent names,
          Minerva.Process.Scoped.AcknowledgedHandoff.workEvent,
          Minerva.Process.Scoped.AcknowledgedHandoff.ackEvent otherNames] = none ∧
      firstBinding.decode (Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent names) ≠
        some (.handoff secondPacket) := by
  refine ⟨firstBinding.decode_handoff, secondBinding.decode_handoff,
    firstBinding.decode_foreign_send otherNames.owner (by decide),
    firstBinding.decode_foreign_ack otherNames.owner (by decide),
    rfl, rfl, rfl, rfl, ?_⟩
  intro same
  have bound : firstBinding.decode (Minerva.Process.Scoped.AcknowledgedHandoff.sendEvent names) =
      some (.handoff firstPacket) := firstBinding.decode_handoff
  have packet := WriterHandoff.Event.handoff.inj (Option.some.inj (bound.symm.trans same))
  have indices := congrArg (fun packet : Packet => packet.index.val) packet
  change (0 : Nat) = 2 at indices
  omega

private theorem workRun : dependent_payload.continuation.run .One 5#usize 5#usize 4#usize =
    ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem selectionRun : dependent_payload.continuation.run .One 5#usize 5#usize 7#usize =
    ok (.Err (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize),
      2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem tailRun : dependent_payload.continuation.run .One 5#usize 1#usize 5#usize =
    ok (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true)),
      0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem noReceipt {input : Input} {capacity index remaining after : Usize}
    {before : U32} {error : dependent_payload.continuation.Error}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (refused : dependent_writer.produce input capacity index remaining before =
      ok (.Err error, back, after)) :
    ¬ Nonempty (WriterHandoff.Receipt input capacity index remaining before) := by
  intro ⟨receipt⟩
  have returned := receipt.returned
  rw [refused] at returned
  cases returned

/-- Every refused prefix retains its store callback and cannot fabricate a successful receipt. -/
theorem refused_prefixes_have_no_handoff_receipt :
    dependent_writer.produce .One 5#usize 5#usize 4#usize 91#u32 =
      ok (.Err (.Collection .Work), fun _ => 91#u32, 4#usize) ∧
      dependent_writer.produce .One 5#usize 5#usize 7#usize 91#u32 =
        ok (.Err (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize),
          fun _ => 91#u32, 2#usize) ∧
      dependent_writer.produce .One 5#usize 1#usize 5#usize 91#u32 =
        ok (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true)),
          fun _ => 91#u32, 0#usize) ∧
      _root_.DependentPayload.Continuation.OutcomeChecked .One 1#usize
        (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true))) ∧
      ¬ Nonempty (WriterHandoff.Receipt .One 5#usize 5#usize 4#usize 91#u32) ∧
      ¬ Nonempty (WriterHandoff.Receipt .One 5#usize 5#usize 7#usize 91#u32) ∧
      ¬ Nonempty (WriterHandoff.Receipt .One 5#usize 1#usize 5#usize 91#u32) := by
  have work := WriterExecution.produce_refusal 91#u32 workRun
  have selection := WriterExecution.produce_refusal 91#u32 selectionRun
  have tail := WriterExecution.produce_refusal 91#u32 tailRun
  exact ⟨work, selection, tail, WriterExecution.produce_evidence tail,
    noReceipt work, noReceipt selection, noReceipt tail⟩

end Minerva.Verification.DependentPayload.WriterHandoffExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoffExamples.actual_same_scalar_receipts_remain_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoffExamples.actual_same_scalar_receipts_remain_distinct

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoffExamples.both_actual_callback_chains_restore_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoffExamples.both_actual_callback_chains_restore_one

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoffExamples.decoder_retains_packet_name_and_direction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoffExamples.decoder_retains_packet_name_and_direction

/-- info: 'Minerva.Verification.DependentPayload.WriterHandoffExamples.refused_prefixes_have_no_handoff_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterHandoffExamples.refused_prefixes_have_no_handoff_receipt
