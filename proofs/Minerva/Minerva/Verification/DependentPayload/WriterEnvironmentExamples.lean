import Minerva.Verification.DependentPayload.WriterEnvironment

/-! An evolving certified environment separates an actual historical return from
current entry permission. The send is a logical protocol/name correspondence. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced)
open dependent_payload.continuation (Completion)
open Minerva.Process.Scoped
open Minerva.Transition
open WriterEnvironment

private inductive Lease where
  | Fresh (generation : Nat)
  | Spent (generation : Nat)
  deriving DecidableEq

private inductive Certificate : Lease → Type
  | fresh (generation : Nat) : Certificate (.Fresh generation)
  | spent (generation : Nat) : Certificate (.Spent generation)

private abbrev Current := Residual Lease Certificate

private def fresh (generation : Nat) : Current := ⟨.Fresh generation, .fresh generation⟩
private def spent (generation : Nat) : Current := ⟨.Spent generation, .spent generation⟩

private inductive Action where
  | tick
  | externalSpend

private inductive EnvironmentStep : Current → Action → Current → Prop
  | tick (generation : Nat) : EnvironmentStep (fresh generation) .tick (fresh (generation + 1))
  | externalSpend (generation : Nat) :
      EnvironmentStep (fresh generation) .externalSpend (spent generation)

private structure Ticket (generation : Nat) where
  stamp : Nat
  current : stamp = generation

private def Permission (residual : Current) : Type := match residual.data with
  | .Fresh generation => Ticket generation
  | .Spent _ => Empty

private inductive Consume : Current → Current → Prop
  | use (generation : Nat) : Consume (fresh generation) (spent generation)

private def policy : Policy Current Action where
  environment := ⟨EnvironmentStep⟩
  Permission := Permission
  consume := Consume

private def completion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def packet : Packet := ⟨0#usize, completion⟩
private def names : Handoff.Names := ⟨⟨7⟩, ⟨11⟩, by decide⟩

private theorem producerRun : dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
    ok (.Ok completion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem production : dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
    ok (.Ok (WriterCorrespondence.pending packet 91#u32),
      WriterCorrespondence.productionBack 91#u32, 2#usize) :=
  WriterCorrespondence.produce_exact 91#u32 producerRun

private def receipt : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize 91#u32 where
  owner := WriterCorrespondence.pending packet 91#u32
  back := WriterCorrespondence.productionBack 91#u32
  after := 2#usize
  returned := production

private def returned : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, fresh 0⟩

private def spentSuffix : Execution policy.environment (fresh 0) (spent 0) :=
  .cons .externalSpend (.externalSpend 0) (.nil _)

private def delayedSuffix : Execution policy.environment (fresh 0) (fresh 1) :=
  .cons .tick (.tick 0) (.nil _)

private def lawfulEntry : Entry policy where
  pre := fresh 1
  post := spent 1
  permission := ⟨1, rfl⟩
  witnessed := .entry ⟨⟨1, rfl⟩⟩ (.use 1)

private abbrev waitingReply :=
  (selector returned).run (environmentExecution policy spentSuffix) .offered ⟨fresh 0⟩

private abbrev enteredReply :=
  (selector returned).run (suffixEntry policy lawfulEntry delayedSuffix) .offered ⟨fresh 0⟩

/-- A genuine producer success survives Fresh→Spent, while historical permission is stale. -/
theorem stale_permission_invalid_after_environment_step :
    dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
      ok (.Ok waitingReply.memory.receipt.owner, waitingReply.memory.receipt.back,
        waitingReply.memory.receipt.after) ∧
      Nonempty (policy.Permission returned.returnedResidual) ∧
      waitingReply.memory.current = spent 0 ∧
      waitingReply.word = [] ∧ waitingReply.state = .offered ∧
      WriterModel.Checked .One waitingReply.memory.receipt.owner.packet ∧
      ¬ Nonempty (policy.Permission waitingReply.memory.current) ∧
      ∀ next : Current, ¬ (system policy).step ⟨spent 0, .offered⟩ .entry ⟨next, .received⟩ := by
  have actual := (Frame.laws waitingReply.memory).1
  have checked := (Frame.laws waitingReply.memory).2.2.2.1
  have selected := run_environment returned policy spentSuffix
  refine ⟨actual, ⟨⟨0, rfl⟩⟩, congrArg (fun reply => reply.memory.current) selected,
    congrArg Reply.word selected, congrArg Reply.state selected, checked, ?_, ?_⟩
  · rw [congrArg (fun reply => reply.memory.current) selected]
    rintro ⟨permission⟩
    exact Empty.elim permission
  · intro next step
    cases step with
    | entry permission _ =>
        obtain ⟨impossible⟩ := permission
        exact Empty.elim impossible

/-- The same selector resumes after a genuine environment tick and consumes current permission. -/
theorem lawful_delayed_entry_consumes_current_permission :
    lawfulEntry.pre ≠ returned.returnedResidual ∧
      Nonempty (policy.Permission lawfulEntry.pre) ∧
      enteredReply =
        ((selector returned).run (environmentExecution policy delayedSuffix) .offered
          ⟨fresh 0⟩).append
          ((selector returned).run lawfulEntry.execution
            ((selector returned).run (environmentExecution policy delayedSuffix) .offered
              ⟨fresh 0⟩).state
            ((selector returned).run (environmentExecution policy delayedSuffix) .offered
              ⟨fresh 0⟩).memory) ∧
      enteredReply.word = [.send ⟨0⟩ ⟨0⟩ ⟨7⟩ ⟨11⟩] ∧
      enteredReply.state = .received ∧ enteredReply.memory.current = spent 1 ∧
      ¬ Nonempty (policy.Permission enteredReply.memory.current) ∧
      (AcknowledgedHandoff.system names).Path enteredReply.word .offered .received ∧
      Zipper.Step (AcknowledgedHandoff.cut names .offered)
        (AcknowledgedHandoff.sendEvent names) (AcknowledgedHandoff.cut names .received) ∧
      returned.binding.decode (AcknowledgedHandoff.sendEvent names) = some (.handoff packet) ∧
      ∀ next, ¬ (system policy).step ⟨lawfulEntry.post, .received⟩ .entry next := by
  obtain ⟨word, stage, current, path, _, _, _⟩ :=
    suffix_entry_certificate returned policy lawfulEntry delayedSuffix
  have projection := entry_projection returned lawfulEntry
  have currentHere : enteredReply.memory.current = spent 1 := current
  have stageHere : enteredReply.state = .received := stage
  have pathHere : (AcknowledgedHandoff.system names).Path enteredReply.word .offered
      enteredReply.state := path
  refine ⟨?_, ⟨lawfulEntry.permission⟩,
    suffix_entry_same_selector returned policy lawfulEntry delayedSuffix,
    word, stage, current, ?_, ?_, projection.2.2.1, projection.2.2.2.1, ?_⟩
  · intro same
    have generations := congrArg (fun residual : Current => residual.data) same
    cases generations
  · rw [currentHere]
    rintro ⟨permission⟩
    exact Empty.elim permission
  · rw [stageHere] at pathHere
    exact pathHere
  · exact entry_cannot_repeat policy lawfulEntry

private theorem scalar : WriterModel.numeral completion = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

/-- Delayed entry keeps the complete generated packet and both actual restoration calls. -/
theorem delayed_entry_retains_actual_callbacks_and_packet :
    enteredReply.memory.receipt.owner.packet = packet ∧
      returned.returnedResidual = fresh 0 ∧ lawfulEntry.pre = fresh 1 ∧
      returned.binding.state 91#u32 .received = .pending packet 91#u32 ∧
      ∃ next writeBack releaseBack,
        dependent_writer.Produced.write enteredReply.memory.receipt.owner =
          ok (.Written next, writeBack) ∧
        dependent_writer.Written.release next = ok (.Released packet, releaseBack) ∧
        enteredReply.memory.receipt.back (.Ok (writeBack (.Written (releaseBack (.Released packet))))) =
          1#u32 ∧
        next.packet = packet ∧ WriterModel.Checked .One packet ∧ packet.index = 0#usize := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, checked, retained, slot,
    _, _, _, _, _, _⟩ := WriterHandoff.complete_from_receipt receipt names
  exact ⟨rfl, rfl, rfl, rfl,
    next, writeBack, releaseBack, write, release, restore.trans scalar, retained, checked, slot⟩

/-- Successful production has an empty legal continuation before any entry is taken. -/
theorem actual_success_can_stop_before_entry :
    dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
      ok (.Ok receipt.owner, receipt.back, receipt.after) ∧
      (system policy).Path [] ⟨returned.returnedResidual, .offered⟩
        ⟨returned.returnedResidual, .offered⟩ ∧
      (selector returned).run
        (Execution.nil (⟨returned.returnedResidual, .offered⟩ : Configuration Current) :
          Execution (system policy) _ _) .offered ⟨returned.returnedResidual⟩ =
        (⟨[], .offered, ⟨returned.returnedResidual⟩⟩ :
          Reply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) :=
  ⟨receipt.returned, .nil _, rfl⟩

private theorem refusalRun : dependent_payload.continuation.run .One 5#usize 5#usize 4#usize =
    ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

/-- Normal refusal retains its actual callback and creates neither receipt nor return. -/
theorem normal_refusal_has_no_fabricated_return :
    dependent_writer.produce .One 5#usize 5#usize 4#usize 91#u32 =
      ok (.Err (.Collection .Work), fun _ => 91#u32, 4#usize) ∧
      ¬ Nonempty (Return Current .One 5#usize 5#usize 4#usize 91#u32) ∧
      ¬ Nonempty (WriterHandoff.Receipt .One 5#usize 5#usize 4#usize 91#u32) := by
  have refused := WriterExecution.produce_refusal 91#u32 refusalRun
  refine ⟨refused, refusal_no_return refused, ?_⟩
  rintro ⟨fabricated⟩
  have success := fabricated.returned
  rw [refused] at success
  cases success

end Minerva.Verification.DependentPayload.WriterEnvironmentExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentExamples.stale_permission_invalid_after_environment_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentExamples.stale_permission_invalid_after_environment_step

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentExamples.lawful_delayed_entry_consumes_current_permission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentExamples.lawful_delayed_entry_consumes_current_permission

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentExamples.delayed_entry_retains_actual_callbacks_and_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentExamples.delayed_entry_retains_actual_callbacks_and_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentExamples.actual_success_can_stop_before_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentExamples.actual_success_can_stop_before_entry

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentExamples.normal_refusal_has_no_fabricated_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentExamples.normal_refusal_has_no_fabricated_return
