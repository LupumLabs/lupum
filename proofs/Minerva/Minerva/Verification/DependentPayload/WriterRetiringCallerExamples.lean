import Minerva.Verification.DependentPayload.WriterRetiringCaller

/-! Contacts with the actual generated caller and its two restoration arguments.
Supplied callback values are logical controls, not new native authority. -/

namespace Minerva.Verification.DependentPayload.WriterRetiringCallerExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Written WriteOutcome)
open dependent_payload.continuation (Completion)
open issy_lifecycle.runtime (Retiring)
open issy_lifecycle.release.borrowed (Borrowed)
open WriterRetiringCaller

private def owner : Retiring Bool (Borrowed U32 Bool) :=
  ⟨7#u32, true, ⟨91#u32, false⟩, ()⟩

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

private theorem caller_success :
    dependent_writer.write_from_retiring .Two 5#usize 4#usize 9#usize owner =
      ok (.Ok (.Written (WriterCorrespondence.written packet)),
        successViewBack owner packet, resourceBack owner, 3#usize) :=
  success_exact owner run_success

/-- The actual caller keeps the whole producer packet, rather than just its scalar. -/
theorem actual_retiring_call_keeps_complete_packet :
    dependent_writer.write_from_retiring .Two 5#usize 4#usize 9#usize owner =
      ok (.Ok (.Written (WriterCorrespondence.written packet)),
        successViewBack owner packet, resourceBack owner, 3#usize) ∧
    WriterModel.Checked .Two packet ∧ packet.index = 4#usize ∧
    packet.completion.collected.values.val =
      [.One false, .One true, .Two .Zero, .Two .One, .Two .Two] ∧
    packet.completion.selected = .Two .Two ∧ packet.completion.advanced = .Two .Three ∧
    (WriterCorrespondence.written packet).writer.resource = 3#u32 ∧
    (3#usize).val = (9#usize).val - 5 - 1 := by
  exact ⟨caller_success, _root_.DependentPayload.Continuation.formed run_success,
    rfl, rfl, rfl, rfl, child_scalar, rfl⟩

/-- The view callback and owner callback accept different arguments and retain one original frame. -/
theorem distinct_callbacks_restore_latest_scalar :
    ∃ viewBack ownerBack,
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 9#usize owner =
        ok (.Ok (.Written (WriterCorrespondence.written packet)), viewBack, ownerBack, 3#usize) ∧
      viewBack (.Ok (.Written (WriterExecution.written swapped 44#u32))) =
        ⟨7#u32, true, ⟨44#u32, false⟩, ()⟩ ∧
      ownerBack ⟨99#u32, false, ⟨57#u32, true⟩, ()⟩ =
        ⟨7#u32, true, ⟨57#u32, false⟩, ()⟩ ∧
      ownerBack (viewBack (.Ok (.Written (WriterExecution.written swapped 44#u32)))) =
        ⟨7#u32, true, ⟨44#u32, false⟩, ()⟩ ∧
      viewBack (.Err (.Collection .Work)) = ⟨7#u32, true, ⟨3#u32, false⟩, ()⟩ := by
  refine ⟨successViewBack owner packet, resourceBack owner,
    caller_success, rfl, rfl, rfl, ?_⟩
  change restoreResource owner (WriterModel.numeral completion) = _
  rw [child_scalar]
  rfl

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

/-- Both refusal prefixes preserve the original scalar through the result callback. -/
theorem refusals_keep_prefix_and_distinct_owner_callback :
    ∃ viewBack ownerBack,
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 4#usize owner =
        ok (.Err (.Collection .Work), viewBack, ownerBack, 4#usize) ∧
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 5#usize owner =
        ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
          viewBack, ownerBack, 0#usize) ∧
      (∀ supplied, viewBack supplied = owner) ∧
      ownerBack ⟨99#u32, false, ⟨57#u32, true⟩, ()⟩ =
        ⟨7#u32, true, ⟨57#u32, false⟩, ()⟩ :=
  ⟨fun _ => owner, resourceBack owner,
    refusal_exact owner run_work_refusal, refusal_exact owner run_tail_refusal,
    fun _ => rfl, rfl⟩

/-- Returning the written result does not discharge its explicit release obligation. -/
theorem actual_written_retains_release_obligation :
    ∃ next : Written,
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 9#usize owner =
        ok (.Ok (.Written next), successViewBack owner packet, resourceBack owner, 3#usize) ∧
      next.packet = packet ∧ next.writer.resource = 3#u32 ∧
      (WriterModel.State.written next.packet).obligation = some (.release next.packet) ∧
      ¬ WriterModel.Terminal (.written next.packet) ∧
      dependent_writer.Written.release next = ok (.Released next.packet, fun _ => next) ∧
      resourceBack owner (successViewBack owner packet (.Ok (.Written next))) =
        ⟨7#u32, true, ⟨3#u32, false⟩, ()⟩ := by
  obtain ⟨next, same, _, _, _, _, _, obligation, terminal, release, _, restored⟩ :=
    success_obligation caller_success
  cases WriteOutcome.Written.inj same
  refine ⟨WriterCorrespondence.written packet, caller_success, rfl, child_scalar,
    obligation, terminal, release, ?_⟩
  change restoreResource owner (WriterModel.numeral completion) = _
  rw [child_scalar]
  rfl

end Minerva.Verification.DependentPayload.WriterRetiringCallerExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.actual_retiring_call_keeps_complete_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.actual_retiring_call_keeps_complete_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.distinct_callbacks_restore_latest_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.distinct_callbacks_restore_latest_scalar

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.refusals_keep_prefix_and_distinct_owner_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.refusals_keep_prefix_and_distinct_owner_callback

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.actual_written_retains_release_obligation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerExamples.actual_written_retains_release_obligation
