import Minerva.Verification.DependentPayload.WriterEnvironment
import Minerva.Transition.GuardedProductivity

/-! Raw pre-entry fragments retain the actual receipt and current residual.
An optional all-environment rank bounds finite waiting; it never forces entry. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentRecording

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment

universe u v w

variable {R : Type u} {A : Type v} {input : Input} {capacity index remaining : Usize}
  {before : U32}

/-- Full-edge data uses only the current recorded edge and immutable actual return. -/
def fragments (returned : Return R input capacity index remaining before) :
    FragmentSelector (Configuration R) (Event A) AcknowledgedHandoff.Stage Zipper.Event (Frame returned) where
  reply _ _ _ event last := match event with
    | .environment _ => ⟨[], ⟨last.residual⟩⟩
    | .entry => ⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨last.residual⟩⟩

theorem projection (returned : Return R input capacity index remaining before) :
    (fragments returned (A := A)).toSelector = WriterEnvironment.selector returned := by
  apply congrArg Selector.mk
  funext first stage frame event last
  cases event <;> rfl

/-- Word, endpoint and complete frame agree with the existing fold. -/
theorem run_agreement (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : Configuration R}
    (execution : Execution (system policy) first last) (stage : AcknowledgedHandoff.Stage)
    (frame : Frame returned) :
    ((fragments returned).run execution stage frame).toReply stage =
      (WriterEnvironment.selector returned).run execution stage frame := by
  rw [FragmentSelector.run_toSelector, projection]

theorem lawful (returned : Return R input capacity index remaining before) (policy : Policy R A) :
    (fragments returned).Lawful (system policy) (AcknowledgedHandoff.system returned.names)
      (Related returned) (observe returned) (fun event => [event]) := by
  constructor
  · intro first last stage frame event aligned legal
    cases legal with
    | environment action legal => exact True.intro
    | entry permission legal =>
        have same : AcknowledgedHandoff.Stage.offered = stage := aligned.1
        subst stage
        exact ⟨.send, True.intro⟩
  · rw [projection]
    exact selector_correct returned policy

theorem run_environment (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : R} (execution : Execution policy.environment first last) :
    (fragments returned).run (environmentExecution policy execution) .offered ⟨first⟩ =
      (⟨[], ⟨last⟩⟩ : FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) := by
  induction execution with
  | nil => rfl
  | cons action legal rest ih =>
      simpa only [environmentExecution, FragmentSelector.run, RecordedEdges.ofExecution,
        FragmentSelector.runEdges, fragments, FragmentReply.append, List.nil_append,
        RecordedEdges.finish] using ih

theorem suffix_entry_exact (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (entry : Entry policy) {first : R}
    (suffix : Execution policy.environment first entry.pre) :
    (fragments returned).run (suffixEntry policy entry suffix) .offered ⟨first⟩ =
      (⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨entry.post⟩⟩ :
        FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) := by
  rw [suffixEntry, FragmentSelector.run_append, run_environment]
  rfl

theorem retains_actual_return (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : Configuration R}
    (execution : Execution (system policy) first last) (stage : AcknowledgedHandoff.Stage)
    (frame : Frame returned) :
    let reply := (fragments returned).run execution stage frame
    reply.memory.receipt = returned.receipt ∧
      dependent_writer.produce input capacity index remaining before =
        ok (.Ok reply.memory.receipt.owner, reply.memory.receipt.back, reply.memory.receipt.after) ∧
      WriterModel.Checked input reply.memory.receipt.owner.packet ∧
      reply.memory.receipt.owner.packet.index = index ∧
      reply.memory.receipt.back = WriterCorrespondence.productionBack before := by
  exact ⟨rfl, (Frame.laws _).1, (Frame.laws _).2.2.2.1,
    (Frame.laws _).2.2.2.2.1, (Frame.laws _).2.2.2.2.2⟩

/-- Every legal policy edge decreases; the policy itself remains unrestricted. -/
def EnvironmentDescent (policy : Policy R A) (rank : R → Nat) : Prop :=
  ∀ {first last : R} {action : A}, policy.environment.step first action last → rank last < rank first

def residualRank (returned : Return R input capacity index remaining before) (rank : R → Nat) :
    Configuration R → AcknowledgedHandoff.Stage → Frame returned → Nat :=
  fun concrete _ _ => rank concrete.residual

theorem rank_current_agreement (returned : Return R input capacity index remaining before)
    (rank : R → Nat) {concrete : Configuration R} {stage : AcknowledgedHandoff.Stage}
    {frame : Frame returned} (aligned : Related returned concrete stage frame) :
    residualRank returned rank concrete stage frame = rank frame.current :=
  congrArg rank aligned.2

theorem empty_descent_iff (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (rank : R → Nat) :
    GuardedProductivity.EmptyDescent (fragments returned) (system policy) (Related returned)
      (residualRank returned rank) ↔ EnvironmentDescent policy rank := by
  constructor
  · intro descent first last action legal
    exact descent (first := ⟨first, .offered⟩) (last := ⟨last, .offered⟩)
      (state := .offered) (memory := ⟨first⟩) (event := .environment action)
      ⟨rfl, rfl⟩ (.environment action legal) rfl
  · intro descent first last stage frame event aligned legal
    dsimp only
    intro empty
    cases legal with
    | environment action legal => exact descent legal
    | entry permission legal => cases empty

theorem environment_length_rank (policy : Policy R A) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) {first last : R}
    (execution : Execution policy.environment first last) :
    execution.word.length + rank last ≤ rank first := by
  induction execution with
  | nil => simp only [Execution.word, List.length_nil, Nat.zero_add, Nat.le_refl]
  | cons action legal rest ih =>
      have lowered := descent legal
      simp only [Execution.word, List.length_cons]
      omega

private theorem environment_word_length (policy : Policy R A) {first last : R}
    (execution : Execution policy.environment first last) :
    (environmentExecution policy execution).word.length = execution.word.length := by
  induction execution with
  | nil => rfl
  | cons action legal rest ih => exact congrArg Nat.succ ih

theorem suffix_entry_length_bound (policy : Policy R A) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) (entry : Entry policy) {first : R}
    (suffix : Execution policy.environment first entry.pre) :
    (suffixEntry policy entry suffix).word.length ≤ rank first + 1 := by
  have bounded := environment_length_rank policy rank descent suffix
  rw [suffixEntry, Execution.word_append, List.length_append, environment_word_length]
  change suffix.word.length + 1 ≤ _
  omega

theorem received_terminal (policy : Policy R A) (residual : R) :
    (system policy).Terminal ⟨residual, .received⟩ := by
  intro event last legal
  cases legal

/-- One entry is the only emitted full edge in this pre-entry adapter. -/
theorem selected_length_le_one (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : Configuration R}
    (execution : Execution (system policy) first last) {stage : AcknowledgedHandoff.Stage}
    {frame : Frame returned} (aligned : Related returned first stage frame) :
    ((fragments returned).run execution stage frame).edges.length ≤ 1 := by
  induction execution generalizing stage frame with
  | nil => exact Nat.zero_le _
  | cons event legal rest ih =>
      cases legal with
      | environment action legal =>
          have same : AcknowledgedHandoff.Stage.offered = stage := aligned.1
          subst stage
          simpa only [FragmentSelector.run, RecordedEdges.ofExecution, FragmentSelector.runEdges,
            fragments, FragmentReply.append, List.nil_append, RecordedEdges.finish] using
            ih (stage := .offered) (frame := ⟨_⟩) ⟨rfl, rfl⟩
      | entry permission legal =>
          cases rest with
          | nil => exact Nat.le_refl _
          | cons event legal tail => cases legal

/-- Rank-derived productivity contradicts this adapter's single-entry bound.
The theorem excludes a supplied infinite recording; it neither creates one nor forces entry. -/
theorem no_infinite_recording (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (rank : R → Nat) (descent : EnvironmentDescent policy rank)
    {run : (system policy).InfiniteRun ⟨returned.returnedResidual, .offered⟩}
    (recording : InfiniteRecording.Recording run) : False := by
  have productive := GuardedProductivity.productive recording (fragments returned) .offered
    ⟨returned.returnedResidual⟩ (residualRank returned rank) (lawful returned policy) ⟨rfl, rfl⟩
    ((empty_descent_iff returned policy rank).mpr descent)
  obtain ⟨n, enough⟩ := productive 2
  have bounded := selected_length_le_one returned policy (recording.prefix n)
    (stage := .offered) (frame := ⟨returned.returnedResidual⟩) ⟨rfl, rfl⟩
  change (recording.selected (fragments returned) .offered ⟨returned.returnedResidual⟩ n).edges.length ≤ 1 at bounded
  omega

end Minerva.Verification.DependentPayload.WriterEnvironmentRecording

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.fragments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.fragments

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.projection

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.run_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.run_agreement

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.lawful

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.run_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.run_environment

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.suffix_entry_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.suffix_entry_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.retains_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.retains_actual_return

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.EnvironmentDescent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.EnvironmentDescent

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.residualRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.residualRank

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.rank_current_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.rank_current_agreement

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.empty_descent_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.empty_descent_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.environment_length_rank' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.environment_length_rank

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.suffix_entry_length_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.suffix_entry_length_bound

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.received_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.received_terminal

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.selected_length_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.selected_length_le_one

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecording.no_infinite_recording' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecording.no_infinite_recording
