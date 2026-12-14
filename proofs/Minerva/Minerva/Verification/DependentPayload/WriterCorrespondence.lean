import Minerva.Verification.DependentPayload.WriterExecution
import Minerva.Verification.DependentPayload.WriterModel
import Minerva.Verification.DependentPayload.WriterCoordination

/-! Actual generated returns establish the representations used by the closed phase model.
The composed backward functions restore the cell after write and release. -/

namespace Minerva.Verification.DependentPayload.WriterCorrespondence

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written WriteOutcome ReleaseOutcome)
open dependent_payload.collection (Input)
open dependent_payload.continuation (Completion)

def productionBack (before : U32) :
    core.result.Result Produced dependent_payload.continuation.Error → U32
  | .Ok owner => owner.writer.resource
  | .Err _ => before

def pending (packet : Packet) (before : U32) : Produced :=
  WriterExecution.produced packet before (WriterModel.numeral packet.completion)

def written (packet : Packet) : Written :=
  WriterExecution.written packet (WriterModel.numeral packet.completion)

def ProducedValid (owner : Produced) : Prop :=
  owner.writer.capability = .Pending (WriterModel.numeral owner.packet.completion)

def WrittenValid (owner : Written) : Prop :=
  owner.writer.capability = .Ready ∧
    owner.writer.resource = WriterModel.numeral owner.packet.completion

theorem value_exact (completion : Completion) :
    dependent_writer.value completion = ok (WriterModel.numeral completion) := by
  obtain ⟨target, observed, coordinate, _⟩ := WriterExecution.value_total completion
  have same : target = WriterModel.numeral completion :=
    UScalar.eq_of_val_eq (coordinate.trans (WriterModel.numeral_val completion).symm)
  simpa only [same] using observed

theorem pending_valid (packet : Packet) (before : U32) :
    ProducedValid (pending packet before) := rfl

theorem written_valid (packet : Packet) : WrittenValid (written packet) := ⟨rfl, rfl⟩

/-- The complete producer return retains its actual child, slot, allowance and restoration. -/
theorem produce_exact {input : Input} {capacity index remaining after : Usize}
    {completion : Completion} (before : U32)
    (returned : dependent_payload.continuation.run input capacity index remaining =
      ok (.Ok completion, after)) :
    dependent_writer.produce input capacity index remaining before =
      ok (.Ok (pending ⟨index, completion⟩ before), productionBack before, after) :=
  WriterExecution.produce_success before (WriterModel.numeral completion) returned (value_exact completion)

/-- Generated record fields alone grant no validity; this evidence comes from the invocation. -/
theorem produce_actual {input : Input} {capacity index remaining after : Usize} {before : U32}
    {owner : Produced}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      ok (.Ok owner, back, after)) :
    ∃ completion, dependent_payload.continuation.run input capacity index remaining =
        ok (.Ok completion, after) ∧
      owner = pending ⟨index, completion⟩ before ∧ back = productionBack before ∧
      ProducedValid owner ∧ WriterModel.Checked input owner.packet := by
  rcases modelEquation : _root_.DependentPayload.Continuation.model input capacity index remaining with
    ⟨result, actualAfter⟩
  have actual : dependent_payload.continuation.run input capacity index remaining =
      ok (result, actualAfter) := by
    rw [_root_.DependentPayload.Continuation.run_exact, modelEquation]
  cases result with
  | Err error =>
      have exactReturn := WriterExecution.produce_refusal before actual
      cases Result.ok.inj (returned.symm.trans exactReturn)
  | Ok completion =>
      have exactReturn := produce_exact before actual
      cases Result.ok.inj (returned.symm.trans exactReturn)
      exact ⟨completion, actual, rfl, rfl, pending_valid _ _,
        _root_.DependentPayload.Continuation.formed actual⟩

theorem produced_representation (owner : Produced) (valid : ProducedValid owner) :
    owner = pending owner.packet owner.writer.resource := by
  rcases owner with ⟨packet, resource, capability⟩
  change capability = .Pending (WriterModel.numeral packet.completion) at valid
  cases valid
  rfl

theorem written_representation (owner : Written) (valid : WrittenValid owner) :
    owner = written owner.packet := by
  rcases owner with ⟨packet, resource, capability⟩
  rcases valid with ⟨phase, value⟩
  change capability = .Ready at phase
  change resource = WriterModel.numeral packet.completion at value
  cases phase
  cases value
  rfl

/-- The actual write spends the pending phase and restores the latest returned cell value. -/
theorem write_exact (packet : Packet) (before : U32) :
    dependent_writer.Produced.write (pending packet before) =
      ok (.Written (written packet), fun outcome =>
        pending packet (match outcome with
          | .Written owner => owner.writer.resource
          | _ => WriterModel.numeral packet.completion)) :=
  WriterExecution.write_exact packet before (WriterModel.numeral packet.completion)

theorem release_exact (packet : Packet) :
    dependent_writer.Written.release (written packet) =
      ok (.Released packet, fun _ => written packet) :=
  WriterExecution.release_exact packet (WriterModel.numeral packet.completion)

theorem write_refines (owner : Produced) (valid : ProducedValid owner) :
    ∃ next back, dependent_writer.Produced.write owner = ok (.Written next, back) ∧
      WrittenValid next ∧ next.packet = owner.packet ∧
      WriterModel.Step (.pending owner.packet owner.writer.resource) (.write owner.packet)
        (.written next.packet) ∧
      next.writer.resource = (WriterModel.State.written next.packet).store ∧
      (back (.Written next)).writer.resource = next.writer.resource := by
  have representation := produced_representation owner valid
  refine ⟨written owner.packet, (fun outcome => pending owner.packet
    (match outcome with
      | .Written next => next.writer.resource
      | _ => WriterModel.numeral owner.packet.completion)),
    ?_, written_valid _, rfl, .write _ _, rfl, rfl⟩
  conv_lhs => rw [representation]
  exact write_exact _ _

theorem release_refines (owner : Written) (valid : WrittenValid owner) :
    ∃ packet back, dependent_writer.Written.release owner = ok (.Released packet, back) ∧
      packet = owner.packet ∧
      WriterModel.Step (.written owner.packet) (.release owner.packet) (.released packet) ∧
      (back (.Released packet)).writer.resource = owner.writer.resource := by
  have representation := written_representation owner valid
  refine ⟨owner.packet, fun _ => written owner.packet, ?_, rfl, .release _, ?_⟩
  · conv_lhs => rw [representation]
    exact release_exact _
  · exact valid.2.symm

/-- Both actual phase calls restore the final scalar through the original producer callback. -/
theorem complete_from_return {input : Input} {capacity index remaining after : Usize}
    {before : U32} {owner : Produced}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      ok (.Ok owner, back, after)) :
    ∃ next writeBack releaseBack,
      dependent_writer.Produced.write owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released owner.packet, releaseBack) ∧
      back (.Ok (writeBack (.Written (releaseBack (.Released owner.packet))))) =
        WriterModel.numeral owner.packet.completion ∧
      WriterModel.Run (.pending owner.packet before)
        [.write owner.packet, .release owner.packet] (.released owner.packet) ∧
      WriterModel.Checked input owner.packet ∧ WrittenValid next ∧
      next.packet = owner.packet ∧ owner.packet.index = index := by
  obtain ⟨completion, _, same, restored, _, checked⟩ := produce_actual returned
  subst owner
  subst back
  refine ⟨written ⟨index, completion⟩, _, fun _ => written ⟨index, completion⟩,
    write_exact _ _, release_exact _, rfl, WriterModel.complete _ _, checked,
    written_valid _, rfl, rfl⟩

/-- Actual phase completion has a complete logical realization in the scoped calculus. -/
theorem complete_coordination_from_return {input : Input}
    {capacity index remaining after : Usize} {before : U32} {owner : Produced}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      ok (.Ok owner, back, after)) :
    ∃ next writeBack releaseBack config,
      dependent_writer.Produced.write owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released owner.packet, releaseBack) ∧
      back (.Ok (writeBack (.Written (releaseBack (.Released owner.packet))))) =
        WriterModel.numeral owner.packet.completion ∧
      WriterModel.Run (.pending owner.packet before)
        [.write owner.packet, .release owner.packet] (.released owner.packet) ∧
      WriterModel.Checked input owner.packet ∧
      Minerva.Process.Scoped.system.Path (WriterCoordination.realizationWord [0, 1])
        (Minerva.Process.Scoped.CoordinationGraph.source WriterCoordination.graph).initial
        (Minerva.Process.Scoped.CoordinationGraph.state WriterCoordination.graph config) ∧
      Minerva.Process.Scoped.CoordinationGraph.Available WriterCoordination.graph config ∧
      config.phase = .done 2 ∧
      Minerva.Process.Scoped.system.Terminal
        (Minerva.Process.Scoped.CoordinationGraph.state WriterCoordination.graph config) ∧
      WriterCoordination.projected owner.packet (WriterCoordination.realizationWord [0, 1]) =
        [.write owner.packet, .release owner.packet] ∧
      next.packet = owner.packet ∧ owner.packet.index = index := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, run, checked, _,
    packet, slot⟩ := complete_from_return returned
  obtain ⟨config, physical, done, available, terminal, projected, _⟩ :=
    WriterCoordination.complete_realization owner.packet before
  exact ⟨next, writeBack, releaseBack, config, write, release, restore, run,
    checked, physical, available, done, terminal, projected, packet, slot⟩

end Minerva.Verification.DependentPayload.WriterCorrespondence

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.productionBack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.productionBack

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.pending

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.written

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.ProducedValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.ProducedValid

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.WrittenValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.WrittenValid

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.value_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.value_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.pending_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.pending_valid

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.written_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.written_valid

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.produce_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.produce_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.produce_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.produce_actual

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.produced_representation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.produced_representation

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.written_representation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.written_representation

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.write_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.write_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.release_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.release_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.write_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.write_refines

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.release_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.release_refines

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.complete_from_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.complete_from_return

/-- info: 'Minerva.Verification.DependentPayload.WriterCorrespondence.complete_coordination_from_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCorrespondence.complete_coordination_from_return
