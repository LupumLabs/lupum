import DependentPayload.Writer.Funs
import DependentPayload.ContinuationFormation
import Minerva.Verification.Issy.LifecycleFieldRestoration

/-! Generated phases retain the actual producer packet and complete borrow restoration.
These equations describe generated values, not native authority or external effects. -/

namespace Minerva.Verification.DependentPayload.WriterExecution

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input)
open dependent_payload.continuation (Completion)
open Minerva.Verification.Issy

/-- The first-phase representation carries the original pending write. -/
def produced (packet : Packet) (before target : U32) : Produced :=
  ⟨packet, ⟨before, .Pending target⟩⟩

/-- The second-phase representation carries the updated resource and ready capability. -/
def written (packet : Packet) (target : U32) : Written :=
  ⟨packet, ⟨target, .Ready⟩⟩

/-- The actual generated child observation is total, with its exact finite numeral. -/
theorem value_total (completion : Completion) :
    ∃ target : U32, dependent_writer.value completion = ok target ∧
      target.val = (_root_.DependentPayload.Continuation.decode completion.advanced).2.val ∧
      target.val ≤ 3 := by
  cases observed : completion.advanced with
  | Zero bit =>
    cases bit
    · refine ⟨0#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
    · refine ⟨1#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
  | One trit =>
    cases trit
    · refine ⟨0#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
    · refine ⟨1#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
    · refine ⟨2#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
  | Two quart =>
    cases quart
    · refine ⟨0#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
    · refine ⟨1#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
    · refine ⟨2#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]
    · refine ⟨3#u32, ?_, ?_, ?_⟩ <;>
        simp [dependent_writer.value, dependent_writer.continuation.Completion.impl.advanced,
          observed, _root_.DependentPayload.Continuation.decode]

theorem value_observes {completion : Completion} {target : U32}
    (returned : dependent_writer.value completion = ok target) :
    target.val = (_root_.DependentPayload.Continuation.decode completion.advanced).2.val ∧
      target.val ≤ 3 := by
  obtain ⟨actual, equation, numeral, bound⟩ := value_total completion
  have same : actual = target := Result.ok.inj (equation.symm.trans returned)
  subst target
  exact ⟨numeral, bound⟩

/-- Restoration takes the latest returned resource while keeping the original packet and phase. -/
theorem write_exact (packet : Packet) (before target : U32) :
    dependent_writer.Produced.write (produced packet before target) =
      ok (.Written (written packet target), fun outcome =>
        produced packet (match outcome with
          | .Written owner => owner.writer.resource
          | _ => target) target) := by
  have attempted :=
    LifecycleResource.retry_exact
      dependent_writer.release.borrowed.field.WriteOnce.Insts.Dependent_writerReleaseBorrowedReleaseResourceU32
      before target (.Pending target) .Ready (LifecycleFieldRestoration.write_pending before target)
  simp [dependent_writer.Produced.write, produced, written,
    dependent_writer.release.borrowed.Borrowed.try_release, attempted]
  funext outcome
  cases outcome <;> rfl

/-- Completion restores the original second-phase frame for every supplied return value. -/
theorem release_exact (packet : Packet) (target : U32) :
    dependent_writer.Written.release (written packet target) =
      ok (.Released packet, fun _ => written packet target) := by
  have attempted :=
    LifecycleResource.released_exact
      dependent_writer.release.borrowed.field.WriteOnce.Insts.Dependent_writerReleaseBorrowedReleaseResourceU32
      target target .Ready (LifecycleFieldRestoration.write_ready target)
  simp [dependent_writer.Written.release, written,
    dependent_writer.release.borrowed.Borrowed.try_release, attempted]

/-- The new owner contains the actual returned completion and requested numeric occurrence. -/
theorem produce_success {input : Input} {capacity index remaining after : Usize}
    {completion : Completion} (before target : U32)
    (returned : dependent_payload.continuation.run input capacity index remaining =
      ok (.Ok completion, after))
    (observed : dependent_writer.value completion = ok target) :
    dependent_writer.produce input capacity index remaining before =
      ok (.Ok (produced ⟨index, completion⟩ before target), fun result =>
        match result with
        | .Ok owner => owner.writer.resource
        | .Err _ => before, after) := by
  simp [dependent_writer.produce, dependent_writer.continuation.run, returned,
    observed, dependent_writer.release.borrowed.Borrowed.new,
    LifecycleResource.new_exact, produced]
  funext result
  cases result <;> rfl

/-- A producer refusal retains its prefix and allowance without forming a cell owner. -/
theorem produce_refusal {input : Input} {capacity index remaining after : Usize}
    {error : dependent_payload.continuation.Error} (before : U32)
    (returned : dependent_payload.continuation.run input capacity index remaining =
      ok (.Err error, after)) :
    dependent_writer.produce input capacity index remaining before =
      ok (.Err error, fun _ => before, after) := by
  simp [dependent_writer.produce, dependent_writer.continuation.run, returned]

/-- The concrete producer reaches only outer normal results, including normal refusals. -/
theorem produce_total (input : Input) (capacity index remaining : Usize) (before : U32) :
    ∃ result back after, dependent_writer.produce input capacity index remaining before =
      ok (result, back, after) := by
  rcases modelEquation : _root_.DependentPayload.Continuation.model input capacity index remaining with
    ⟨result, after⟩
  have returned : dependent_payload.continuation.run input capacity index remaining =
      ok (result, after) := by
    rw [_root_.DependentPayload.Continuation.run_exact, modelEquation]
  cases result with
  | Err error => exact ⟨_, _, _, produce_refusal before returned⟩
  | Ok completion =>
    obtain ⟨target, observed, _, _⟩ := value_total completion
    exact ⟨_, _, _, produce_success before target returned observed⟩

/-- Admission evidence comes from the actual producer return, not generated-record privacy. -/
theorem produce_evidence {input : Input} {capacity index remaining after : Usize}
    {before : U32} {result : core.result.Result Produced dependent_payload.continuation.Error}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      ok (result, back, after)) :
    match result with
    | .Ok owner => owner.packet.index = index ∧
        _root_.DependentPayload.Continuation.Checked input index owner.packet.completion ∧
        (_root_.DependentPayload.Collection.required input).val < remaining.val ∧
        after.val = remaining.val - (_root_.DependentPayload.Collection.required input).val - 1
    | .Err error => _root_.DependentPayload.Continuation.OutcomeChecked input index (.Err error) := by
  rcases modelEquation : _root_.DependentPayload.Continuation.model input capacity index remaining with
    ⟨actual, actualAfter⟩
  have producerReturned : dependent_payload.continuation.run input capacity index remaining =
      ok (actual, actualAfter) := by
    rw [_root_.DependentPayload.Continuation.run_exact, modelEquation]
  cases actual with
  | Err error =>
    have exactReturn := produce_refusal before producerReturned
    cases Result.ok.inj (returned.symm.trans exactReturn)
    exact _root_.DependentPayload.Continuation.returned_checked producerReturned
  | Ok completion =>
    obtain ⟨target, observed, _, _⟩ := value_total completion
    have exactReturn := produce_success before target producerReturned observed
    cases Result.ok.inj (returned.symm.trans exactReturn)
    obtain ⟨enough, work⟩ := _root_.DependentPayload.Continuation.success_work producerReturned
    exact ⟨rfl, _root_.DependentPayload.Continuation.formed producerReturned, enough, work⟩

end Minerva.Verification.DependentPayload.WriterExecution

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.value_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.value_total

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.value_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.value_observes

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.write_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.write_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.release_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.release_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.produce_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.produce_success

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.produce_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.produce_refusal

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.produce_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.produce_total

/-- info: 'Minerva.Verification.DependentPayload.WriterExecution.produce_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterExecution.produce_evidence
