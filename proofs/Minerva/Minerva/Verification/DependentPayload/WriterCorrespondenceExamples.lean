import Minerva.Verification.DependentPayload.WriterCorrespondence

/-! Actual returns establish the packet and phase evidence used by the independent model.
Forged generated records below are logical counterexamples, not native constructions. -/

namespace Minerva.Verification.DependentPayload.WriterCorrespondenceExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input Payload)
open dependent_payload.continuation (Completion)
open WriterCorrespondence

private def completion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Two, .Two .Three⟩

private def packet : Packet := ⟨4#usize, completion⟩

private def swapped : Packet := ⟨3#usize, completion⟩

private theorem child_scalar : WriterModel.numeral completion = 3#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

private theorem run_success : dependent_payload.continuation.run .Two 5#usize 4#usize 9#usize =
    ok (.Ok completion, 3#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem production : dependent_writer.produce .Two 5#usize 4#usize 9#usize 91#u32 =
    ok (.Ok (pending packet 91#u32), productionBack 91#u32, 3#usize) :=
  produce_exact 91#u32 run_success

/-- Actual production establishes the full selected row, numeric slot and allowance. -/
theorem actual_return_checks_full_packet :
    dependent_writer.produce .Two 5#usize 4#usize 9#usize 91#u32 =
      ok (.Ok (pending packet 91#u32), productionBack 91#u32, 3#usize) ∧
    ProducedValid (pending packet 91#u32) ∧ WriterModel.Checked .Two packet ∧
    packet.index = 4#usize ∧ packet.completion.collected.input = .Two ∧
    packet.completion.collected.values.val =
      [.One false, .One true, .Two .Zero, .Two .One, .Two .Two] ∧
    packet.completion.selected = .Two .Two ∧ packet.completion.advanced = .Two .Three ∧
    dependent_writer.value packet.completion = ok 3#u32 ∧
    (3#usize).val = (9#usize).val - 5 - 1 := by
  obtain ⟨_, _, _, _, valid, checked⟩ := produce_actual production
  exact ⟨production, valid, checked, rfl, rfl, rfl, rfl, rfl,
    (value_exact completion).trans (congrArg ok child_scalar), rfl⟩

/-- Actual calls and composed restoration realize the closed scoped word with the exact packet. -/
theorem complete_actual_chain_has_scoped_realization :
    ∃ next writeBack releaseBack config,
      dependent_writer.Produced.write (pending packet 91#u32) = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released packet, releaseBack) ∧
      productionBack 91#u32 (.Ok (writeBack (.Written (releaseBack (.Released packet))))) = 3#u32 ∧
      WriterModel.Run (.pending packet 91#u32)
        [.write packet, .release packet] (.released packet) ∧
      WriterModel.Checked .Two packet ∧
      Minerva.Process.Scoped.system.Path (WriterCoordination.realizationWord [0, 1])
        (Minerva.Process.Scoped.CoordinationGraph.source WriterCoordination.graph).initial
        (Minerva.Process.Scoped.CoordinationGraph.state WriterCoordination.graph config) ∧
      Minerva.Process.Scoped.CoordinationGraph.Available WriterCoordination.graph config ∧
      config.phase = .done 2 ∧
      Minerva.Process.Scoped.system.Terminal
        (Minerva.Process.Scoped.CoordinationGraph.state WriterCoordination.graph config) ∧
      WriterCoordination.projected packet (WriterCoordination.realizationWord [0, 1]) =
        [.write packet, .release packet] ∧
      next.packet = packet ∧ packet.index = 4#usize := by
  obtain ⟨next, writeBack, releaseBack, config, write, release, restored, history, checked,
    path, available, done, terminal, projected, retained, slot⟩ :=
    complete_coordination_from_return production
  exact ⟨next, writeBack, releaseBack, config, write, release,
    restored.trans child_scalar, history, checked, path, available, done,
    terminal, projected, retained, slot⟩

/-- An equal numeral cannot justify replacing a model event's packet or endpoint. -/
theorem same_numeral_wrong_packet_rejected :
    WriterModel.numeral swapped.completion = WriterModel.numeral packet.completion ∧
    ¬ WriterModel.Checked .Two swapped ∧
    ¬ WriterModel.Step (.pending packet 91#u32) (.write swapped) (.written swapped) ∧
    ¬ WriterModel.Step (.pending packet 91#u32) (.write packet) (.written swapped) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro checked
    have selected := WriterModel.checked_slot checked
    change (some (.Two .One) : Option Payload) = some (.Two .Two) at selected
    cases selected
  · intro step
    have same := congrArg (fun p => p.index.val) (WriterModel.step_packet step).2
    change (3 : Nat) = 4 at same
    omega
  · intro step
    have same := congrArg (fun p => p.index.val) (WriterModel.step_packet step).1
    change (3 : Nat) = 4 at same
    omega

/-- The actual written owner still has an enabled release obligation. -/
theorem actual_written_retains_release_obligation :
    ∃ next back,
      dependent_writer.Produced.write (pending packet 91#u32) = ok (.Written next, back) ∧
      WrittenValid next ∧ next.packet = packet ∧ next.writer.resource = 3#u32 ∧
      WriterModel.Step (.pending packet 91#u32) (.write packet) (.written next.packet) ∧
      WriterModel.Enabled (.written next.packet) ∧
      ¬ WriterModel.Terminal (.written next.packet) ∧
      (WriterModel.State.written next.packet).obligation = some (.release next.packet) ∧
      ∃ released releaseBack,
        dependent_writer.Written.release next = ok (.Released released, releaseBack) ∧
        released = next.packet ∧
        WriterModel.Step (.written next.packet) (.release next.packet) (.released released) ∧
        (releaseBack (.Released released)).writer.resource = next.writer.resource := by
  obtain ⟨_, _, _, _, valid, _⟩ := produce_actual production
  obtain ⟨next, back, write, ready, retained, step, store, _⟩ := write_refines _ valid
  have scalar : next.writer.resource = 3#u32 := by
    change next.writer.resource = WriterModel.numeral next.packet.completion at store
    rw [retained] at store
    exact store.trans child_scalar
  exact ⟨next, back, write, ready, retained, scalar, step,
    WriterModel.written_enabled next.packet, WriterModel.written_not_terminal next.packet,
    rfl, release_refines next ready⟩

private theorem run_work_refusal :
    dependent_payload.continuation.run .Two 5#usize 4#usize 4#usize =
      ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_tail_refusal :
    dependent_payload.continuation.run .Two 5#usize 4#usize 5#usize =
      ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
        0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem work_refusal : dependent_writer.produce .Two 5#usize 4#usize 4#usize 91#u32 =
    ok (.Err (.Collection .Work), fun _ => 91#u32, 4#usize) :=
  WriterExecution.produce_refusal 91#u32 run_work_refusal

private theorem tail_refusal : dependent_writer.produce .Two 5#usize 4#usize 5#usize 91#u32 =
    ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
      fun _ => 91#u32, 0#usize) :=
  WriterExecution.produce_refusal 91#u32 run_tail_refusal

/-- Refusals keep their actual allowance and constant cell callback without returning an owner. -/
theorem refusals_preserve_prefix_without_produced_owner :
    ∃ workBack tailBack,
      dependent_writer.produce .Two 5#usize 4#usize 4#usize 91#u32 =
        ok (.Err (.Collection .Work), workBack, 4#usize) ∧
      dependent_writer.produce .Two 5#usize 4#usize 5#usize 91#u32 =
        ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
          tailBack, 0#usize) ∧
      _root_.DependentPayload.Continuation.OutcomeChecked .Two 4#usize
        (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two))) ∧
      (∀ supplied, workBack supplied = 91#u32 ∧ tailBack supplied = 91#u32) ∧
      (¬ ∃ owner back after, ProducedValid owner ∧
        dependent_writer.produce .Two 5#usize 4#usize 4#usize 91#u32 = ok (.Ok owner, back, after)) ∧
      (¬ ∃ owner back after, ProducedValid owner ∧
        dependent_writer.produce .Two 5#usize 4#usize 5#usize 91#u32 = ok (.Ok owner, back, after)) := by
  refine ⟨fun _ => 91#u32, fun _ => 91#u32, work_refusal, tail_refusal,
    WriterExecution.produce_evidence tail_refusal, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨owner, back, after, _, success⟩
    rw [work_refusal] at success
    cases success
  · rintro ⟨owner, back, after, _, success⟩
    rw [tail_refusal] at success
    cases success

/-- Public Lean record construction does not grant the representation required by refinement. -/
theorem forged_child_target_not_valid :
    ¬ ProducedValid (WriterExecution.produced packet 91#u32 0#u32) ∧
    dependent_writer.Produced.write (WriterExecution.produced packet 91#u32 0#u32) =
      ok (.Written (WriterExecution.written packet 0#u32), fun outcome =>
        WriterExecution.produced packet (match outcome with
          | .Written owner => owner.writer.resource
          | _ => 0#u32) 0#u32) ∧
    ¬ WrittenValid (WriterExecution.written packet 0#u32) ∧
    (WriterExecution.written packet 0#u32).writer.resource ≠
      (WriterModel.State.written packet).store := by
  have differs : (0#u32) ≠ WriterModel.numeral packet.completion := by
    intro same
    have impossible := congrArg UScalar.val same
    change (0 : Nat) = 3 at impossible
    omega
  refine ⟨?_, WriterExecution.write_exact packet 91#u32 0#u32, ?_, differs⟩
  · intro valid
    change issy_lifecycle.release.borrowed.field.WriteOnce.Pending 0#u32 =
      issy_lifecycle.release.borrowed.field.WriteOnce.Pending (WriterModel.numeral packet.completion) at valid
    exact differs (issy_lifecycle.release.borrowed.field.WriteOnce.Pending.inj valid)
  · intro valid
    exact differs valid.2

end Minerva.Verification.DependentPayload.WriterCorrespondenceExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.actual_return_checks_full_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.actual_return_checks_full_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.complete_actual_chain_has_scoped_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.complete_actual_chain_has_scoped_realization

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.same_numeral_wrong_packet_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.same_numeral_wrong_packet_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.actual_written_retains_release_obligation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.actual_written_retains_release_obligation

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.refusals_preserve_prefix_without_produced_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.refusals_preserve_prefix_without_produced_owner

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.forged_child_target_not_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondenceExamples.forged_child_target_not_valid
