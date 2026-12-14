import Minerva.Verification.DependentPayload.WriterEnvironmentMaximal

set_option autoImplicit false

/-! One current-permission entry followed by the existing closed writer protocol.
The post-entry residual stays fixed; completion introduces no recurring reset. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentCompletion

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment WriterEnvironmentRecording

universe u v w

variable {R : Type u} {A : Type v} {input : Input} {capacity index remaining : Usize}
  {before : U32}

abbrev Event (A : Type v) := WriterEnvironment.Event A ⊕ Zipper.Event

/-- All original waiting steps survive. Only the closed work and acknowledgement are added. -/
inductive Step (policy : Policy R A) (names : Handoff.Names) :
    Configuration R → Event A → Configuration R → Prop
  | pre {first last : Configuration R} {event : WriterEnvironment.Event A}
      (legal : WriterEnvironment.Step policy first event last) :
      Step policy names first (.inl event) last
  | work (residual : R) : Step policy names ⟨residual, .received⟩
      (.inr AcknowledgedHandoff.workEvent) ⟨residual, .worked⟩
  | ack (residual : R) : Step policy names ⟨residual, .worked⟩
      (.inr (AcknowledgedHandoff.ackEvent names)) ⟨residual, .acknowledged⟩

def system (policy : Policy R A) (names : Handoff.Names) :
    LTS (Configuration R) (Event A) := ⟨Step policy names⟩

/-- Recorded pre-entry labels are copied directly, without recovering data from move evidence. -/
def preentryExecution (names : Handoff.Names) {policy : Policy R A}
    {first last : Configuration R} (execution : Execution (WriterEnvironment.system policy) first last) :
    Execution (system policy names) first last :=
  match execution with
  | .nil _ => .nil _
  | .cons event legal rest => .cons (.inl event) (.pre legal) (preentryExecution names rest)

/-- Raw replies depend on the recorded edge and immutable receipt, never its legality proof. -/
def fragments (returned : Return R input capacity index remaining before) :
    FragmentSelector (Configuration R) (Event A) AcknowledgedHandoff.Stage Zipper.Event
      (Frame returned) where
  reply _ _ _ event last := match event with
    | .inl (.environment _) => ⟨[], ⟨last.residual⟩⟩
    | .inl .entry => ⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨last.residual⟩⟩
    | .inr event => ⟨[(event, last.stage)], ⟨last.residual⟩⟩

def observe (returned : Return R input capacity index remaining before) : Event A → List Zipper.Event
  | .inl event => WriterEnvironment.observe returned event
  | .inr event => [event]

theorem lawful (returned : Return R input capacity index remaining before) (policy : Policy R A) :
    (fragments returned).Lawful (system policy returned.names)
      (AcknowledgedHandoff.system returned.names) (Related returned) (observe returned)
      (fun event => [event]) := by
  constructor
  · intro first last stage frame event aligned legal
    cases legal with
    | pre legal =>
        cases legal with
        | environment action legal => exact True.intro
        | entry permission legal =>
            have same : AcknowledgedHandoff.Stage.offered = stage := aligned.1
            subst stage
            exact ⟨.send, True.intro⟩
    | work residual =>
        have same : AcknowledgedHandoff.Stage.received = stage := aligned.1
        subst stage
        exact ⟨.work, True.intro⟩
    | ack residual =>
        have same : AcknowledgedHandoff.Stage.worked = stage := aligned.1
        subst stage
        exact ⟨.ack, True.intro⟩
  · constructor
    intro first last stage frame aligned event legal
    cases legal with
    | pre legal =>
        cases legal with
        | environment action legal =>
            have same : AcknowledgedHandoff.Stage.offered = stage := aligned.1
            subst stage
            exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
        | entry permission legal =>
            have same : AcknowledgedHandoff.Stage.offered = stage := aligned.1
            subst stage
            exact ⟨.cons .send (.nil _), ⟨rfl, rfl⟩, rfl⟩
    | work residual =>
        have same : AcknowledgedHandoff.Stage.received = stage := aligned.1
        subst stage
        exact ⟨.cons .work (.nil _), ⟨rfl, rfl⟩, rfl⟩
    | ack residual =>
        have same : AcknowledgedHandoff.Stage.worked = stage := aligned.1
        subst stage
        exact ⟨.cons .ack (.nil _), ⟨rfl, rfl⟩, rfl⟩

/-- Extending the phases leaves every old raw reply unchanged on its embedded execution. -/
theorem preentry_agreement (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : Configuration R}
    (execution : Execution (WriterEnvironment.system policy) first last)
    (stage : AcknowledgedHandoff.Stage) (frame : Frame returned) :
    (fragments returned).run (preentryExecution returned.names execution) stage frame =
      (WriterEnvironmentRecording.fragments returned).run execution stage frame := by
  induction execution generalizing stage frame with
  | nil => rfl
  | @cons first middle last event legal rest ih =>
      cases event with
      | environment action =>
          change (⟨[], ⟨middle.residual⟩⟩ : FragmentReply _ _ (Frame returned)).append
              ((fragments returned).run (preentryExecution returned.names rest) stage ⟨middle.residual⟩) =
            (⟨[], ⟨middle.residual⟩⟩ : FragmentReply _ _ (Frame returned)).append
              ((WriterEnvironmentRecording.fragments returned).run rest stage ⟨middle.residual⟩)
          exact congrArg (FragmentReply.append ⟨[], ⟨middle.residual⟩⟩) (ih stage ⟨middle.residual⟩)
      | entry =>
          change (⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨middle.residual⟩⟩ :
              FragmentReply _ _ (Frame returned)).append
              ((fragments returned).run (preentryExecution returned.names rest) .received ⟨middle.residual⟩) =
            (⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨middle.residual⟩⟩ :
              FragmentReply _ _ (Frame returned)).append
              ((WriterEnvironmentRecording.fragments returned).run rest .received ⟨middle.residual⟩)
          exact congrArg (FragmentReply.append
            ⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨middle.residual⟩⟩)
              (ih .received ⟨middle.residual⟩)

/-- Every supplied prefix keeps the actual invocation, complete packet and current residual. -/
theorem run_retains_actual_return (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {first last : Configuration R}
    (execution : Execution (system policy returned.names) first last)
    {stage : AcknowledgedHandoff.Stage} {frame : Frame returned}
    (initial : Related returned first stage frame) :
    let reply := (fragments returned).run execution stage frame
    RecordedEdges.Valid (AcknowledgedHandoff.system returned.names) stage reply.edges ∧
      Related returned last (RecordedEdges.finish stage reply.edges) reply.memory ∧
      execution.word.flatMap (observe returned) = RecordedEdges.word reply.edges ∧
      reply.memory.receipt = returned.receipt ∧
      dependent_writer.produce input capacity index remaining before =
        ok (.Ok reply.memory.receipt.owner, reply.memory.receipt.back, reply.memory.receipt.after) ∧
      WriterCorrespondence.ProducedValid reply.memory.receipt.owner ∧
      reply.memory.receipt.owner.writer.resource = before ∧
      WriterModel.Checked input reply.memory.receipt.owner.packet ∧
      reply.memory.receipt.owner.packet.index = index ∧
      reply.memory.receipt.back = WriterCorrespondence.productionBack before ∧
      Zipper.system.Path (RecordedEdges.word reply.edges) (AcknowledgedHandoff.cut returned.names stage)
        (AcknowledgedHandoff.cut returned.names last.stage) ∧
      (returned.binding.state before last.stage).packet = reply.memory.receipt.owner.packet ∧
      returned.binding.packetAt returned.names.owner = some reply.memory.receipt.owner.packet := by
  obtain ⟨valid, aligned, observed⟩ := (lawful returned policy).run execution initial
  have physical := (AcknowledgedHandoff.path_iff returned.names stage _
    (AcknowledgedHandoff.cut returned.names last.stage)).mpr
      ⟨last.stage, aligned.1.symm ▸ RecordedEdges.path valid, rfl⟩
  obtain ⟨actual, ownerValid, store, checked, slot, callback⟩ :=
    Frame.laws ((fragments returned).run execution stage frame).memory
  exact ⟨valid, aligned, by simpa using observed, rfl, actual, ownerValid, store, checked, slot, callback,
    physical, returned.binding.state_packet before last.stage, returned.binding.packetAt_bound⟩

/-- The four exact recorded prefixes of the existing closed protocol. -/
def phaseEdges (names : Handoff.Names) : AcknowledgedHandoff.Stage →
    RecordedEdges AcknowledgedHandoff.Stage Zipper.Event
  | .offered => []
  | .received => [(AcknowledgedHandoff.sendEvent names, .received)]
  | .worked => [(AcknowledgedHandoff.sendEvent names, .received), (AcknowledgedHandoff.workEvent, .worked)]
  | .acknowledged => [(AcknowledgedHandoff.sendEvent names, .received),
      (AcknowledgedHandoff.workEvent, .worked), (AcknowledgedHandoff.ackEvent names, .acknowledged)]

private theorem recorded_prefix (names : Handoff.Names)
    (edges : RecordedEdges AcknowledgedHandoff.Stage Zipper.Event)
    (valid : RecordedEdges.Valid (AcknowledgedHandoff.system names) .offered edges) :
    edges = phaseEdges names (RecordedEdges.finish .offered edges) := by
  cases edges with
  | nil => rfl
  | cons edge rest =>
      rcases edge with ⟨event, middle⟩
      obtain ⟨first, tail⟩ := valid
      cases first
      cases rest with
      | nil => rfl
      | cons edge rest =>
          rcases edge with ⟨event, middle⟩
          obtain ⟨second, tail⟩ := tail
          cases second
          cases rest with
          | nil => rfl
          | cons edge rest =>
              rcases edge with ⟨event, middle⟩
              obtain ⟨third, tail⟩ := tail
              cases third
              cases rest with
              | nil => rfl
              | cons edge rest =>
                  rcases edge with ⟨event, middle⟩
                  cases tail.1

theorem prefix_edges (returned : Return R input capacity index remaining before)
    (policy : Policy R A) {last : Configuration R}
    (execution : Execution (system policy returned.names) ⟨returned.returnedResidual, .offered⟩ last) :
    let reply := (fragments returned).run execution .offered ⟨returned.returnedResidual⟩
    reply.edges = phaseEdges returned.names last.stage ∧ reply.memory.current = last.residual := by
  obtain ⟨valid, aligned, _⟩ := (lawful returned policy).run execution ⟨rfl, rfl⟩
  exact ⟨aligned.1.symm ▸ recorded_prefix returned.names _ valid, aligned.2.symm⟩

theorem offered_terminal_iff (policy : Policy R A) (names : Handoff.Names) (residual : R) :
    (system policy names).Terminal ⟨residual, .offered⟩ ↔
      policy.environment.Terminal residual ∧
        ¬ (Nonempty (policy.Permission residual) ∧ ∃ post, policy.consume residual post) := by
  apply Iff.trans ?_ (WriterEnvironmentMaximal.offered_terminal_iff policy residual)
  constructor
  · intro terminal event last legal
    exact terminal (.inl event) last (.pre legal)
  · intro terminal event last legal
    cases legal with
    | pre legal => exact terminal _ _ legal

/-- Full completion permits current blocking before entry, or complete acknowledgement. -/
theorem terminal_iff (policy : Policy R A) (names : Handoff.Names) (configuration : Configuration R) :
    (system policy names).Terminal configuration ↔
      (configuration.stage = .offered ∧ policy.environment.Terminal configuration.residual ∧
        ¬ (Nonempty (policy.Permission configuration.residual) ∧
          ∃ post, policy.consume configuration.residual post)) ∨ configuration.stage = .acknowledged := by
  rcases configuration with ⟨residual, stage⟩
  cases stage with
  | offered => simpa using offered_terminal_iff policy names residual
  | received =>
      constructor
      · intro terminal
        exact False.elim (terminal _ _ (.work residual))
      · intro impossible
        simp at impossible
  | worked =>
      constructor
      · intro terminal
        exact False.elim (terminal _ _ (.ack residual))
      · intro impossible
        simp at impossible
  | acknowledged =>
      constructor
      · intro _
        exact Or.inr rfl
      · intro _ event last legal
        cases legal with
        | pre legal => cases legal

/-- At offered, policy blocking need not agree with the enabled closed send. -/
theorem post_entry_terminal_correspondence (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (residual : R) (stage : AcknowledgedHandoff.Stage)
    (pastOffered : stage ≠ .offered) :
    ((system policy returned.names).Terminal ⟨residual, stage⟩ ↔
      Zipper.system.Terminal (AcknowledgedHandoff.cut returned.names stage)) ∧
    ((system policy returned.names).Terminal ⟨residual, stage⟩ ↔
      WriterModel.Terminal (returned.binding.state before stage)) := by
  have physical : (system policy returned.names).Terminal ⟨residual, stage⟩ ↔
      Zipper.system.Terminal (AcknowledgedHandoff.cut returned.names stage) := by
    rw [terminal_iff, AcknowledgedHandoff.terminal_iff]
    simp only [pastOffered, false_and, false_or]
  exact ⟨physical, physical.trans (WriterHandoff.terminal_correspondence returned.binding before stage)⟩

theorem post_entry_enabled_correspondence (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (residual : R) (stage : AcknowledgedHandoff.Stage)
    (pastOffered : stage ≠ .offered) :
    ((∃ event next, (system policy returned.names).step ⟨residual, stage⟩ event next) ↔
      (AcknowledgedHandoff.cut returned.names stage).erase.enabled = true) ∧
    ((∃ event next, (system policy returned.names).step ⟨residual, stage⟩ event next) ↔
      WriterModel.Enabled (returned.binding.state before stage)) := by
  have physical : (∃ event next, (system policy returned.names).step ⟨residual, stage⟩ event next) ↔
      (AcknowledgedHandoff.cut returned.names stage).erase.enabled = true := by
    rw [AcknowledgedHandoff.enabled_iff]
    cases stage with
    | offered => exact False.elim (pastOffered rfl)
    | received =>
        constructor
        · intro _ impossible
          cases impossible
        · intro _
          exact ⟨_, _, .work residual⟩
    | worked =>
        constructor
        · intro _ impossible
          cases impossible
        · intro _
          exact ⟨_, _, .ack residual⟩
    | acknowledged =>
        constructor
        · rintro ⟨event, next, legal⟩
          cases legal with
          | pre legal => cases legal
        · intro impossible
          exact False.elim (impossible rfl)
  exact ⟨physical, physical.trans (WriterHandoff.enabled_correspondence returned.binding before stage)⟩

private def phaseRank (rank : R → Nat) (configuration : Configuration R) : Nat :=
  match configuration.stage with
  | .offered => rank configuration.residual + 3
  | .received => 2
  | .worked => 1
  | .acknowledged => 0

private theorem step_decreases (policy : Policy R A) (names : Handoff.Names) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) {first last : Configuration R} {event : Event A}
    (legal : (system policy names).step first event last) : phaseRank rank last < phaseRank rank first := by
  cases legal with
  | pre legal =>
      cases legal with
      | environment action legal => exact Nat.add_lt_add_right (descent legal) 3
      | entry permission legal =>
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 (rank _))
  | work residual => exact Nat.lt_succ_self 1
  | ack residual => exact Nat.lt_succ_self 0

/-- Entry lowers the phase measure regardless of its post-entry residual rank. -/
theorem offered_mustComplete (policy : Policy R A) (names : Handoff.Names) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) (residual : R) :
    (system policy names).MustComplete ⟨residual, .offered⟩ := by
  have accessible : ∀ n, ∀ configuration : Configuration R, phaseRank rank configuration = n →
      Acc (fun last first => (system policy names).Move first last) configuration := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro configuration equal
        refine Acc.intro configuration ?_
        rintro last ⟨event, legal⟩
        exact ih (phaseRank rank last) (equal ▸ step_decreases policy names rank descent legal) last rfl
  exact accessible _ _ rfl

theorem completeRun_finishes (policy : Policy R A) (names : Handoff.Names) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) (residual : R)
    (complete : (system policy names).CompleteRun ⟨residual, .offered⟩) : complete.Finishes := by
  cases complete with
  | finite => trivial
  | infinite run =>
      have bounded : ∀ n, n + phaseRank rank (run.state n) ≤ phaseRank rank (run.state 0) := by
        intro n
        induction n with
        | zero => simp only [Nat.zero_add, Nat.le_refl]
        | succ n ih =>
            obtain ⟨event, legal⟩ := run.next n
            have lowered := step_decreases policy names rank descent legal
            calc
              n + 1 + phaseRank rank (run.state (n + 1)) =
                  (n + phaseRank rank (run.state (n + 1))) + 1 := by rw [Nat.add_right_comm]
              _ ≤ n + phaseRank rank (run.state n) :=
                Nat.succ_le_of_lt (Nat.add_lt_add_left lowered n)
              _ ≤ phaseRank rank (run.state 0) := ih
      have impossible := bounded (phaseRank rank (run.state 0) + 1)
      exact Nat.not_succ_le_self _ ((Nat.le_add_right _ _).trans impossible)

private theorem execution_length_rank (policy : Policy R A) (names : Handoff.Names) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) {first last : Configuration R}
    (execution : Execution (system policy names) first last) :
    execution.word.length + phaseRank rank last ≤ phaseRank rank first := by
  induction execution with
  | nil => exact Nat.zero_add _ ▸ Nat.le_refl _
  | @cons first middle last event legal rest ih =>
      have lowered := step_decreases policy names rank descent legal
      change rest.word.length + 1 + phaseRank rank last ≤ phaseRank rank first
      calc
        rest.word.length + 1 + phaseRank rank last =
            (rest.word.length + phaseRank rank last) + 1 := by rw [Nat.add_right_comm]
        _ ≤ phaseRank rank middle + 1 := Nat.add_le_add_right ih 1
        _ ≤ phaseRank rank first := Nat.succ_le_of_lt lowered

theorem execution_length_bound (policy : Policy R A) (names : Handoff.Names) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) {residual : R} {last : Configuration R}
    (execution : Execution (system policy names) ⟨residual, .offered⟩ last) :
    execution.word.length ≤ rank residual + 3 := by
  have bounded := execution_length_rank policy names rank descent execution
  change execution.word.length + phaseRank rank last ≤ rank residual + 3 at bounded
  exact (Nat.le_add_right _ _).trans bounded

/-- A proposition about the existing phase calls, not a replacement owner or receipt. -/
def GeneratedCompletion (returned : Return R input capacity index remaining before) : Prop :=
  ∃ next writeBack releaseBack,
    dependent_writer.Produced.write returned.receipt.owner = ok (.Written next, writeBack) ∧
    dependent_writer.Written.release next = ok (.Released returned.receipt.owner.packet, releaseBack) ∧
    returned.receipt.back (.Ok (writeBack (.Written (releaseBack (.Released returned.receipt.owner.packet))))) =
      WriterModel.numeral returned.receipt.owner.packet.completion ∧
    next.packet = returned.receipt.owner.packet

theorem generated_completion (returned : Return R input capacity index remaining before) :
    GeneratedCompletion returned := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, _, packet, _⟩ :=
    WriterHandoff.complete_from_receipt returned.receipt returned.names
  exact ⟨next, writeBack, releaseBack, write, release, restore, packet⟩

def TerminalOutcome (returned : Return R input capacity index remaining before) (policy : Policy R A)
    (last : Configuration R)
    (reply : FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) : Prop :=
  reply.memory.current = last.residual ∧ reply.memory.receipt = returned.receipt ∧
    dependent_writer.produce input capacity index remaining before =
      ok (.Ok reply.memory.receipt.owner, reply.memory.receipt.back, reply.memory.receipt.after) ∧
    WriterModel.Checked input reply.memory.receipt.owner.packet ∧ reply.memory.receipt.owner.packet.index = index ∧
    ((last.stage = .offered ∧ reply.edges = [] ∧ policy.environment.Terminal last.residual ∧
      ¬ (Nonempty (policy.Permission last.residual) ∧ ∃ post, policy.consume last.residual post) ∧
      returned.binding.state before last.stage = .pending reply.memory.receipt.owner.packet before ∧
      WriterModel.Enabled (returned.binding.state before last.stage)) ∨
    (last.stage = .acknowledged ∧ reply.edges = phaseEdges returned.names .acknowledged ∧
      returned.binding.state before last.stage = .released reply.memory.receipt.owner.packet ∧
      WriterModel.Terminal (returned.binding.state before last.stage) ∧ GeneratedCompletion returned ∧
      Zipper.system.Terminal (AcknowledgedHandoff.cut returned.names last.stage) ∧
      (AcknowledgedHandoff.cut returned.names last.stage).erase.readiness = .blocked))

/-- Finite maximal supplied trajectories either currently block or discharge the full writer obligation. -/
theorem terminal_execution (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (rank : R → Nat) (descent : EnvironmentDescent policy rank)
    {last : Configuration R}
    (execution : Execution (system policy returned.names) ⟨returned.returnedResidual, .offered⟩ last)
    (terminal : (system policy returned.names).Terminal last) :
    execution.word.length ≤ rank returned.returnedResidual + 3 ∧
      TerminalOutcome returned policy last
        ((fragments returned).run execution .offered ⟨returned.returnedResidual⟩) := by
  obtain ⟨edges, current⟩ := prefix_edges returned policy execution
  refine ⟨execution_length_bound policy returned.names rank descent execution,
    current, rfl, returned.receipt.returned, returned.receipt.laws.2.2.1,
    returned.receipt.laws.2.2.2.1, ?_⟩
  rcases (terminal_iff policy returned.names last).mp terminal with ⟨stage, blocked⟩ | stage
  · have pending : returned.binding.state before last.stage = .pending returned.receipt.owner.packet before := by
      rw [stage]
      rfl
    refine Or.inl ⟨stage, by simpa [stage, phaseEdges] using edges, blocked.1, blocked.2, pending, ?_⟩
    rw [pending]
    exact ⟨_, _, .write _ before⟩
  · have released : returned.binding.state before last.stage = .released returned.receipt.owner.packet := by
      rw [stage]
      rfl
    refine Or.inr ⟨stage, by simpa [stage] using edges, released, ?_, generated_completion returned,
      (AcknowledgedHandoff.terminal_iff returned.names last.stage).mpr stage, ?_⟩
    · rw [released]
      exact (WriterModel.terminal_iff_final _).mpr ⟨_, rfl⟩
    · rw [stage]
      exact AcknowledgedHandoff.acknowledged_blocked returned.names

/-- A supplied actual entry follows its recorded environment suffix, then the two closed phase steps. -/
def suffixCompletion (policy : Policy R A) (names : Handoff.Names) (entry : Entry policy) {first : R}
    (suffix : Execution policy.environment first entry.pre) :
    Execution (system policy names) ⟨first, .offered⟩ ⟨entry.post, .acknowledged⟩ :=
  (preentryExecution names (suffixEntry policy entry suffix)).append
    (.cons (.inr AcknowledgedHandoff.workEvent) (.work entry.post)
      (.cons (.inr (AcknowledgedHandoff.ackEvent names)) (.ack entry.post) (.nil _)))

theorem suffix_completion_exact (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (entry : Entry policy) {first : R}
    (suffix : Execution policy.environment first entry.pre) :
    (fragments returned).run (suffixCompletion policy returned.names entry suffix) .offered ⟨first⟩ =
      (⟨phaseEdges returned.names .acknowledged, ⟨entry.post⟩⟩ :
        FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) := by
  rw [suffixCompletion, FragmentSelector.run_append, preentry_agreement,
    WriterEnvironmentRecording.suffix_entry_exact]
  rfl

end Minerva.Verification.DependentPayload.WriterEnvironmentCompletion

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.Event

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.Step

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.system' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.system

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.preentryExecution' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.preentryExecution

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.fragments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.fragments

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.observe

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.lawful

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.preentry_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.preentry_agreement

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.run_retains_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.run_retains_actual_return

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.phaseEdges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.phaseEdges

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.prefix_edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.prefix_edges

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.offered_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.offered_terminal_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.terminal_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.terminal_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.post_entry_terminal_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.post_entry_terminal_correspondence

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.post_entry_enabled_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.post_entry_enabled_correspondence

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.offered_mustComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.offered_mustComplete

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.completeRun_finishes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.completeRun_finishes

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.execution_length_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.execution_length_bound

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.GeneratedCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.GeneratedCompletion

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.generated_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.generated_completion

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.TerminalOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.TerminalOutcome

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.terminal_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.terminal_execution

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.suffixCompletion' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.suffixCompletion

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.suffix_completion_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletion.suffix_completion_exact
