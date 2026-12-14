import Minerva.Verification.DependentPayload.WriterExecution

/-! Concrete generated calls retain packet association and complete restoration.
Supplied callback arguments below are logical frames, not constructible native owners. -/

namespace Minerva.Verification.DependentPayload.WriterExecution.Examples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input Payload)
open dependent_payload.continuation (Completion)

private def zero : Completion :=
  ⟨⟨.Zero, _root_.DependentPayload.Collection.vector .Zero⟩, .Zero, .Zero true⟩

private def oneFalse : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def oneTrue : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One true, .One .Two⟩

private def twoZero : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Zero, .Two .One⟩

private def twoOne : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .One, .Two .Two⟩

private def twoTwo : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Two, .Two .Three⟩

private def scalarBack (before : U32) :
    core.result.Result Produced dependent_payload.continuation.Error → U32
  | .Ok owner => owner.writer.resource
  | .Err _ => before

private theorem run_zero : dependent_payload.continuation.run .Zero 1#usize 0#usize 2#usize =
    ok (.Ok zero, 0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_false : dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
    ok (.Ok oneFalse, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_true : dependent_payload.continuation.run .One 5#usize 1#usize 8#usize =
    ok (.Ok oneTrue, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_two_zero : dependent_payload.continuation.run .Two 5#usize 2#usize 8#usize =
    ok (.Ok twoZero, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_two_one : dependent_payload.continuation.run .Two 5#usize 3#usize 8#usize =
    ok (.Ok twoOne, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_two_two : dependent_payload.continuation.run .Two 5#usize 4#usize 8#usize =
    ok (.Ok twoTwo, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem produce_zero : dependent_writer.produce .Zero 1#usize 0#usize 2#usize 91#u32 =
    ok (.Ok (produced ⟨0#usize, zero⟩ 91#u32 1#u32), scalarBack 91#u32, 0#usize) :=
  produce_success 91#u32 1#u32 run_zero rfl

private theorem produce_false : dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
    ok (.Ok (produced ⟨0#usize, oneFalse⟩ 91#u32 1#u32), scalarBack 91#u32, 2#usize) :=
  produce_success 91#u32 1#u32 run_false rfl

private theorem produce_true : dependent_writer.produce .One 5#usize 1#usize 8#usize 91#u32 =
    ok (.Ok (produced ⟨1#usize, oneTrue⟩ 91#u32 2#u32), scalarBack 91#u32, 2#usize) :=
  produce_success 91#u32 2#u32 run_true rfl

/-- Every selected fibre feeds its actual child numeral to the existing writer. -/
theorem all_returned_fibres :
    dependent_writer.produce .Zero 1#usize 0#usize 2#usize 91#u32 =
      ok (.Ok (produced ⟨0#usize, zero⟩ 91#u32 1#u32), scalarBack 91#u32, 0#usize) ∧
    dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
      ok (.Ok (produced ⟨0#usize, oneFalse⟩ 91#u32 1#u32), scalarBack 91#u32, 2#usize) ∧
    dependent_writer.produce .One 5#usize 1#usize 8#usize 91#u32 =
      ok (.Ok (produced ⟨1#usize, oneTrue⟩ 91#u32 2#u32), scalarBack 91#u32, 2#usize) ∧
    dependent_writer.produce .Two 5#usize 2#usize 8#usize 91#u32 =
      ok (.Ok (produced ⟨2#usize, twoZero⟩ 91#u32 1#u32), scalarBack 91#u32, 2#usize) ∧
    dependent_writer.produce .Two 5#usize 3#usize 8#usize 91#u32 =
      ok (.Ok (produced ⟨3#usize, twoOne⟩ 91#u32 2#u32), scalarBack 91#u32, 2#usize) ∧
    dependent_writer.produce .Two 5#usize 4#usize 8#usize 91#u32 =
      ok (.Ok (produced ⟨4#usize, twoTwo⟩ 91#u32 3#u32), scalarBack 91#u32, 2#usize) := by
  exact ⟨produce_zero, produce_false, produce_true,
    produce_success 91#u32 1#u32 run_two_zero rfl,
    produce_success 91#u32 2#u32 run_two_one rfl,
    produce_success 91#u32 3#u32 run_two_two rfl⟩

/-- Equal dimensions preserve distinct numeric slots, selected rows and returned children. -/
theorem equal_dimension_occurrences_remain_distinct :
    _root_.DependentPayload.Continuation.Checked .One 0#usize oneFalse ∧
    _root_.DependentPayload.Continuation.Checked .One 1#usize oneTrue ∧
    (_root_.DependentPayload.Collection.decode oneFalse.selected).1 =
      (_root_.DependentPayload.Collection.decode oneTrue.selected).1 ∧
    (produced ⟨0#usize, oneFalse⟩ 91#u32 1#u32).packet.index = 0#usize ∧
    (produced ⟨1#usize, oneTrue⟩ 91#u32 2#u32).packet.index = 1#usize ∧
    oneFalse.selected = .One false ∧ oneTrue.selected = .One true ∧
    dependent_writer.value oneFalse = ok 1#u32 ∧
    dependent_writer.value oneTrue = ok 2#u32 := by
  have first := produce_evidence produce_false
  have second := produce_evidence produce_true
  exact ⟨first.2.1, second.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def writeBack (packet : Packet) (target : U32) : WriteOutcome → Produced :=
  fun outcome => produced packet (match outcome with
    | .Written owner => owner.writer.resource
    | _ => target) target

private def packet : Packet := ⟨1#usize, oneTrue⟩
private def otherPacket : Packet := ⟨4#usize, twoTwo⟩

/-- The actual producer, write and release retain the complete selected packet and work. -/
theorem actual_phases_retain_packet_and_work :
    dependent_writer.produce .One 5#usize 1#usize 8#usize 91#u32 =
      ok (.Ok (produced packet 91#u32 2#u32), scalarBack 91#u32, 2#usize) ∧
    dependent_writer.Produced.write (produced packet 91#u32 2#u32) =
      ok (.Written (written packet 2#u32), writeBack packet 2#u32) ∧
    dependent_writer.Written.release (written packet 2#u32) =
      ok (.Released packet, fun _ => written packet 2#u32) ∧
    packet.index = 1#usize ∧ packet.completion = oneTrue ∧
    packet.completion.collected.values.val =
      [.One false, .One true, .Two .Zero, .Two .One, .Two .Two] ∧
    (2#usize).val = (8#usize).val - 5 - 1 := by
  exact ⟨produce_true, write_exact packet 91#u32 2#u32, release_exact packet 2#u32,
    rfl, rfl, rfl, rfl⟩

private theorem run_capacity : dependent_payload.continuation.run .One 0#usize 5#usize 0#usize =
    ok (.Err (.Collection .Capacity), 0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_work : dependent_payload.continuation.run .One 5#usize 5#usize 4#usize =
    ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_selection : dependent_payload.continuation.run .One 5#usize 5#usize 7#usize =
    ok (.Err (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize),
      2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_tail : dependent_payload.continuation.run .One 5#usize 1#usize 5#usize =
    ok (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true)),
      0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

/-- Refusals preserve the precise producer prefix and a constant store restoration. -/
theorem refusals_keep_exact_prefix_and_store :
    dependent_writer.produce .One 0#usize 5#usize 0#usize 73#u32 =
      ok (.Err (.Collection .Capacity), fun _ => 73#u32, 0#usize) ∧
    dependent_writer.produce .One 5#usize 5#usize 4#usize 73#u32 =
      ok (.Err (.Collection .Work), fun _ => 73#u32, 4#usize) ∧
    dependent_writer.produce .One 5#usize 5#usize 7#usize 73#u32 =
      ok (.Err (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize),
        fun _ => 73#u32, 2#usize) ∧
    dependent_writer.produce .One 5#usize 1#usize 5#usize 73#u32 =
      ok (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true)),
        fun _ => 73#u32, 0#usize) ∧
    _root_.DependentPayload.Continuation.OutcomeChecked .One 5#usize
      (.Err (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize)) ∧
    _root_.DependentPayload.Continuation.OutcomeChecked .One 1#usize
      (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true))) := by
  exact ⟨produce_refusal 73#u32 run_capacity, produce_refusal 73#u32 run_work,
    produce_refusal 73#u32 run_selection, produce_refusal 73#u32 run_tail,
    produce_evidence (produce_refusal 73#u32 run_selection),
    produce_evidence (produce_refusal 73#u32 run_tail)⟩

private def uncertainFrame : dependent_writer.Uncertain :=
  ⟨otherPacket, ⟨88#u32, .Pending 9#u32⟩⟩

private def currentFrame : issy_lifecycle.release.borrowed.field.Pair := ⟨55#u32, 67#u32⟩

/-- The whole generated callback accepts the latest resource but retains its original packet. -/
theorem write_back_uses_latest_resource_and_original_packet :
    dependent_writer.Produced.write (produced packet 91#u32 2#u32) =
      ok (.Written (written packet 2#u32), writeBack packet 2#u32) ∧
    writeBack packet 2#u32 (.Written (written otherPacket 77#u32)) =
      produced packet 77#u32 2#u32 ∧
    writeBack packet 2#u32 (.ReleasedEarly otherPacket) = produced packet 2#u32 2#u32 ∧
    writeBack packet 2#u32 (.Uncertain uncertainFrame) = produced packet 2#u32 2#u32 ∧
    { currentFrame with left :=
        (writeBack packet 2#u32 (.Written (written otherPacket 77#u32))).writer.resource } =
      (⟨77#u32, 67#u32⟩ : issy_lifecycle.release.borrowed.field.Pair) ∧
    scalarBack 91#u32 (.Ok (produced otherPacket 79#u32 3#u32)) = 79#u32 ∧
    scalarBack 91#u32 (.Err (.Collection .Work)) = 91#u32 := by
  exact ⟨write_exact packet 91#u32 2#u32, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every logical result argument restores the original ready frame after actual release. -/
theorem release_back_keeps_original_ready_frame :
    dependent_writer.Written.release (written packet 2#u32) =
      ok (.Released packet, fun _ => written packet 2#u32) ∧
    (fun _ : ReleaseOutcome => written packet 2#u32) (.Released otherPacket) =
      written packet 2#u32 ∧
    (fun _ : ReleaseOutcome => written packet 2#u32) (.Retryable (written otherPacket 77#u32)) =
      written packet 2#u32 ∧
    (fun _ : ReleaseOutcome => written packet 2#u32) (.Uncertain uncertainFrame) =
      written packet 2#u32 := by
  exact ⟨release_exact packet 2#u32, rfl, rfl, rfl⟩

end Minerva.Verification.DependentPayload.WriterExecution.Examples

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.Examples.all_returned_fibres' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.Examples.all_returned_fibres

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.Examples.equal_dimension_occurrences_remain_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.Examples.equal_dimension_occurrences_remain_distinct

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.Examples.actual_phases_retain_packet_and_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.Examples.actual_phases_retain_packet_and_work

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.Examples.refusals_keep_exact_prefix_and_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.Examples.refusals_keep_exact_prefix_and_store

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.Examples.write_back_uses_latest_resource_and_original_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.Examples.write_back_uses_latest_resource_and_original_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.Examples.release_back_keeps_original_ready_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.Examples.release_back_keeps_original_ready_frame
