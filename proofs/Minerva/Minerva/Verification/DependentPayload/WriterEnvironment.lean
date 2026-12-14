import Minerva.Verification.DependentPayload.WriterHandoff
import Minerva.Transition.Matching

/-! Actual producer evidence is historical. A recorded environment suffix updates
the current certified residual before one logical, name-sensitive entry. This
adapter models that entry only; writer work/release keep their existing laws. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironment

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced)
open dependent_payload.collection (Input)
open Minerva.Process.Scoped
open MinervaOrder.Spine
open Minerva.Transition

universe u v w

/-- Current residual data and its certificate travel together as recorded data. -/
structure Residual (Data : Type u) (Certificate : Data → Type v) where
  data : Data
  certificate : Certificate data

/-- Production records one historical residual; it grants no current permission. -/
structure Return (R : Type u) (input : Input) (capacity index remaining : Usize)
    (before : U32) where
  receipt : WriterHandoff.Receipt input capacity index remaining before
  names : Handoff.Names
  returnedResidual : R

variable {R : Type u} {A : Type v} {input : Input} {capacity index remaining : Usize}
    {before : U32}

def Return.binding (returned : Return R input capacity index remaining before) :
    WriterHandoff.Binding := returned.receipt.bind returned.names

/-- The actual return is an immutable index, separate from the current residual. -/
structure Frame (returned : Return R input capacity index remaining before) where
  current : R

def Frame.receipt {returned : Return R input capacity index remaining before}
    (_frame : Frame returned) : WriterHandoff.Receipt input capacity index remaining before :=
  returned.receipt

/-- Every frame keeps the complete actual return, packet and restoration callback. -/
theorem Frame.laws {returned : Return R input capacity index remaining before}
    (frame : Frame returned) :
    dependent_writer.produce input capacity index remaining before =
        ok (.Ok frame.receipt.owner, frame.receipt.back, frame.receipt.after) ∧
      WriterCorrespondence.ProducedValid frame.receipt.owner ∧
      frame.receipt.owner.writer.resource = before ∧
      WriterModel.Checked input frame.receipt.owner.packet ∧
      frame.receipt.owner.packet.index = index ∧
      frame.receipt.back = WriterCorrespondence.productionBack before :=
  ⟨returned.receipt.returned, returned.receipt.laws⟩

/-- Permissions are current data. The legal entry relation describes their update. -/
structure Policy (R : Type u) (A : Type v) where
  environment : LTS R A
  Permission : R → Type w
  consume : R → R → Prop

structure Configuration (R : Type u) where
  residual : R
  stage : AcknowledgedHandoff.Stage

inductive Event (A : Type v) where
  | environment (action : A)
  | entry

/-- Environment movement occurs before entry; the single entry advances its phase. -/
inductive Step (policy : Policy R A) : Configuration R → Event A → Configuration R → Prop
  | environment {first last : R} (action : A)
      (legal : policy.environment.step first action last) :
      Step policy ⟨first, .offered⟩ (.environment action) ⟨last, .offered⟩
  | entry {first last : R} (permission : Nonempty (policy.Permission first))
      (legal : policy.consume first last) :
      Step policy ⟨first, .offered⟩ .entry ⟨last, .received⟩

def system (policy : Policy R A) : LTS (Configuration R) (Event A) := ⟨Step policy⟩

/-- An actual entry retains both residuals, current permission and its witnessed step. -/
structure Entry (policy : Policy R A) where
  pre : R
  post : R
  permission : policy.Permission pre
  witnessed : (system policy).step ⟨pre, .offered⟩ .entry ⟨post, .received⟩

theorem Entry.step {policy : Policy R A} (entry : Entry policy) :
    (system policy).step ⟨entry.pre, .offered⟩ .entry ⟨entry.post, .received⟩ :=
  entry.witnessed

def Entry.execution {policy : Policy R A} (entry : Entry policy) :
    Execution (system policy) ⟨entry.pre, .offered⟩ ⟨entry.post, .received⟩ :=
  .cons .entry entry.step (.nil _)

/-- Lift the existing typed trajectory; no new path carrier is introduced. -/
def environmentExecution (policy : Policy R A) {first last : R}
    (execution : Execution policy.environment first last) :
    Execution (system policy) ⟨first, .offered⟩ ⟨last, .offered⟩ :=
  match execution with
  | .nil _ => .nil _
  | .cons action legal rest =>
      .cons (.environment action) (.environment action legal) (environmentExecution policy rest)

/-- A fixed selector uses only the recorded step and its current frame. -/
def selector (returned : Return R input capacity index remaining before) :
    Selector (Configuration R) (Event A) AcknowledgedHandoff.Stage Zipper.Event (Frame returned) where
  reply := fun _ stage _ event last => match event with
    | .environment _ => ⟨[], stage, ⟨last.residual⟩⟩
    | .entry => ⟨[AcknowledgedHandoff.sendEvent returned.names], .received, ⟨last.residual⟩⟩

def Related (returned : Return R input capacity index remaining before)
    (concrete : Configuration R) (stage : AcknowledgedHandoff.Stage) (frame : Frame returned) : Prop :=
  concrete.stage = stage ∧ concrete.residual = frame.current

def observe (returned : Return R input capacity index remaining before) : Event A → List Zipper.Event
  | .environment _ => []
  | .entry => [AcknowledgedHandoff.sendEvent returned.names]

/-- Local certification reuses the actual acknowledged-handoff send step. -/
theorem selector_correct (returned : Return R input capacity index remaining before)
    (policy : Policy R A) :
    (selector returned).Correct (system policy) (AcknowledgedHandoff.system returned.names)
      (Related returned) (observe returned) (fun event => [event]) := by
  constructor
  intro first last stage frame related event legal
  cases legal with
  | environment action legal =>
      have same : AcknowledgedHandoff.Stage.offered = stage := related.1
      subst stage
      exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
  | entry permission legal =>
      have same : AcknowledgedHandoff.Stage.offered = stage := related.1
      subst stage
      exact ⟨.cons .send (.nil _), ⟨rfl, rfl⟩, rfl⟩

/-- The current frame changes while the complete historical receipt survives every run. -/
theorem run_retains_actual_return (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : Configuration R}
    (execution : Execution (system policy) first last)
    {stage : AcknowledgedHandoff.Stage} {frame : Frame returned}
    (initial : Related returned first stage frame) :
    let reply := (selector returned).run execution stage frame
    (AcknowledgedHandoff.system returned.names).Path reply.word stage reply.state ∧
      Related returned last reply.state reply.memory ∧
      execution.word.flatMap (observe returned) = reply.word ∧
      dependent_writer.produce input capacity index remaining before =
        ok (.Ok reply.memory.receipt.owner, reply.memory.receipt.back, reply.memory.receipt.after) ∧
      WriterCorrespondence.ProducedValid reply.memory.receipt.owner ∧
      reply.memory.receipt.owner.writer.resource = before ∧
      WriterModel.Checked input reply.memory.receipt.owner.packet ∧
      reply.memory.receipt.owner.packet.index = index ∧
      reply.memory.receipt.back = WriterCorrespondence.productionBack before := by
  obtain ⟨path, related, observed⟩ := (selector_correct returned policy).run execution initial
  exact ⟨path, related, by simpa using observed, (Frame.laws _).1, (Frame.laws _).2⟩

/-- Arbitrarily many legal environment steps produce no entry event. -/
theorem run_environment (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : R} (execution : Execution policy.environment first last) :
    (selector returned).run (environmentExecution policy execution) .offered ⟨first⟩ =
      (⟨[], .offered, ⟨last⟩⟩ : Reply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) := by
  induction execution with
  | nil => rfl
  | cons action legal rest ih =>
      simpa only [environmentExecution, Selector.run, selector, Reply.append, List.nil_append] using ih

/-- Entry corresponds to the logical send of the actual receipt's owner name. -/
theorem entry_projection (returned : Return R input capacity index remaining before)
    {policy : Policy R A} (entry : Entry policy) :
    (system policy).step ⟨entry.pre, .offered⟩ .entry ⟨entry.post, .received⟩ ∧
      AcknowledgedHandoff.Advance returned.names .offered
        (AcknowledgedHandoff.sendEvent returned.names) .received ∧
      Zipper.Step (AcknowledgedHandoff.cut returned.names .offered)
        (AcknowledgedHandoff.sendEvent returned.names)
        (AcknowledgedHandoff.cut returned.names .received) ∧
      returned.binding.decode (AcknowledgedHandoff.sendEvent returned.names) =
        some (.handoff returned.receipt.owner.packet) ∧
      returned.binding.state before .received = .pending returned.receipt.owner.packet before :=
  ⟨entry.step, .send,
    (AcknowledgedHandoff.step_iff _ _ _ _).mpr ⟨.received, .send, rfl⟩,
    returned.binding.decode_handoff, rfl⟩

def suffixEntry (policy : Policy R A) (entry : Entry policy) {first : R}
    (suffix : Execution policy.environment first entry.pre) :
    Execution (system policy) ⟨first, .offered⟩ ⟨entry.post, .received⟩ :=
  (environmentExecution policy suffix).append entry.execution

/-- The same selector resumes at its selected current residual for the actual entry. -/
theorem suffix_entry_same_selector (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (entry : Entry policy)
    (suffix : Execution policy.environment returned.returnedResidual entry.pre) :
    (selector returned).run (suffixEntry policy entry suffix) .offered ⟨returned.returnedResidual⟩ =
      ((selector returned).run (environmentExecution policy suffix) .offered
        ⟨returned.returnedResidual⟩).append
        ((selector returned).run entry.execution
          ((selector returned).run (environmentExecution policy suffix) .offered
            ⟨returned.returnedResidual⟩).state
          ((selector returned).run (environmentExecution policy suffix) .offered
            ⟨returned.returnedResidual⟩).memory) :=
  Selector.run_append _ _ _ _ _

/-- The finite suffix and actual entry certify the current endpoint and historical packet. -/
theorem suffix_entry_certificate (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (entry : Entry policy)
    (suffix : Execution policy.environment returned.returnedResidual entry.pre) :
    let reply := (selector returned).run (suffixEntry policy entry suffix) .offered
      ⟨returned.returnedResidual⟩
    reply.word = [AcknowledgedHandoff.sendEvent returned.names] ∧
      reply.state = .received ∧ reply.memory.current = entry.post ∧
      (AcknowledgedHandoff.system returned.names).Path reply.word .offered reply.state ∧
      WriterModel.Checked input reply.memory.receipt.owner.packet ∧
      reply.memory.receipt.owner.packet.index = index ∧
      reply.memory.receipt.back = WriterCorrespondence.productionBack before := by
  have assembled := suffix_entry_same_selector returned policy entry suffix
  rw [run_environment] at assembled
  have exactReply : (selector returned).run (suffixEntry policy entry suffix) .offered
      ⟨returned.returnedResidual⟩ =
      (⟨[AcknowledgedHandoff.sendEvent returned.names], .received, ⟨entry.post⟩⟩ :
        Reply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) := assembled
  obtain ⟨path, _, _, _, _, _, checked, slot, callback⟩ :=
    run_retains_actual_return returned policy (suffixEntry policy entry suffix) ⟨rfl, rfl⟩
  exact ⟨congrArg Reply.word exactReply, congrArg Reply.state exactReply,
    congrArg (fun reply => reply.memory.current) exactReply, path, checked, slot, callback⟩

/-- This boundary permits one entry, because it advances out of the offered phase. -/
theorem entry_cannot_repeat (policy : Policy R A) (entry : Entry policy)
    (next : Configuration R) : ¬ (system policy).step ⟨entry.post, .received⟩ .entry next := by
  intro repeated
  cases repeated

/-- A normal producer refusal supplies no historical success record. -/
theorem refusal_no_return {after : Usize} {error : dependent_payload.continuation.Error}
    {back : core.result.Result Produced dependent_payload.continuation.Error → U32}
    (refused : dependent_writer.produce input capacity index remaining before =
      ok (.Err error, back, after)) :
    ¬ Nonempty (Return R input capacity index remaining before) := by
  rintro ⟨returned⟩
  have actual := returned.receipt.returned
  rw [refused] at actual
  cases actual

end Minerva.Verification.DependentPayload.WriterEnvironment

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.Frame.laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.Frame.laws

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.Entry.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.Entry.step

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.selector_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.selector_correct

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.run_retains_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.run_retains_actual_return

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.run_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.run_environment

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.entry_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.entry_projection

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.suffix_entry_same_selector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.suffix_entry_same_selector

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.suffix_entry_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.suffix_entry_certificate

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.entry_cannot_repeat' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.entry_cannot_repeat

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironment.refusal_no_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironment.refusal_no_return
