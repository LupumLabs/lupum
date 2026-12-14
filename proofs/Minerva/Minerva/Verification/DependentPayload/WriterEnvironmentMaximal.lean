import Minerva.Verification.DependentPayload.WriterEnvironmentRecording

set_option autoImplicit false

/-! Ranked maximal waiting ends at current blocking or one actual-name entry.
Both endpoints retain a pending writer obligation. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentMaximal

open Aeneas Aeneas.Std Result
open dependent_payload.collection (Input)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment WriterEnvironmentRecording

universe u v w

variable {R : Type u} {A : Type v} {input : Input} {capacity index remaining : Usize}
  {before : U32}

private def phaseRank (rank : R → Nat) (configuration : Configuration R) : Nat :=
  match configuration.stage with
  | .offered => rank configuration.residual + 1
  | .received | .worked | .acknowledged => 0

private theorem step_decreases (policy : Policy R A) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) {first last : Configuration R} {event : Event A}
    (legal : (system policy).step first event last) : phaseRank rank last < phaseRank rank first := by
  cases legal with
  | environment action legal => exact Nat.add_lt_add_right (descent legal) 1
  | entry permission legal => exact Nat.zero_lt_succ _

/-- The phase measure decreases on entry even if consumption replenishes the residual rank. -/
theorem offered_mustComplete (policy : Policy R A) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) (residual : R) :
    (system policy).MustComplete ⟨residual, .offered⟩ := by
  have accessible : ∀ n, ∀ configuration : Configuration R, phaseRank rank configuration = n →
      Acc (fun last first => (system policy).Move first last) configuration := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro configuration equal
        refine Acc.intro configuration ?_
        rintro last ⟨event, legal⟩
        exact ih (phaseRank rank last) (equal ▸ step_decreases policy rank descent legal) last rfl
  exact accessible _ _ rfl

/-- Natural descent excludes the infinite case of the canonical maximal-run carrier. -/
theorem completeRun_finishes (policy : Policy R A) (rank : R → Nat)
    (descent : EnvironmentDescent policy rank) (residual : R)
    (complete : (system policy).CompleteRun ⟨residual, .offered⟩) : complete.Finishes := by
  cases complete with
  | finite => trivial
  | infinite run =>
      have bounded : ∀ n, n + phaseRank rank (run.state n) ≤ phaseRank rank (run.state 0) := by
        intro n
        induction n with
        | zero => simp only [Nat.zero_add, Nat.le_refl]
        | succ n ih =>
            obtain ⟨event, legal⟩ := run.next n
            have lowered := step_decreases policy rank descent legal
            calc
              n + 1 + phaseRank rank (run.state (n + 1)) =
                  (n + phaseRank rank (run.state (n + 1))) + 1 := by
                    rw [Nat.add_right_comm]
              _ ≤ n + phaseRank rank (run.state n) :=
                Nat.succ_le_of_lt (Nat.add_lt_add_left lowered n)
              _ ≤ phaseRank rank (run.state 0) := ih
      have impossible := bounded (phaseRank rank (run.state 0) + 1)
      exact Nat.not_succ_le_self _ ((Nat.le_add_right _ _).trans impossible)

/-- Current permission requires a legal consumption successor before entry is enabled. -/
theorem offered_terminal_iff (policy : Policy R A) (residual : R) :
    (system policy).Terminal ⟨residual, .offered⟩ ↔
      policy.environment.Terminal residual ∧
        ¬ (Nonempty (policy.Permission residual) ∧ ∃ post, policy.consume residual post) := by
  constructor
  · intro terminal
    refine ⟨?_, ?_⟩
    · intro action last legal
      exact terminal (.environment action) ⟨last, .offered⟩ (.environment action legal)
    · rintro ⟨permission, post, legal⟩
      exact terminal .entry ⟨post, .received⟩ (.entry permission legal)
  · rintro ⟨environmentTerminal, absentEntry⟩ event last legal
    cases legal with
    | environment action legal => exact environmentTerminal action _ legal
    | entry permission legal => exact absentEntry ⟨permission, _, legal⟩

/-- Endpoint facts use the existing configuration, frame and raw reply. -/
def TerminalOutcome (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (last : Configuration R)
    (reply : FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) : Prop :=
  reply.memory.current = last.residual ∧
    reply.memory.receipt = returned.receipt ∧
    dependent_writer.produce input capacity index remaining before =
      ok (.Ok reply.memory.receipt.owner, reply.memory.receipt.back, reply.memory.receipt.after) ∧
    ((last.stage = .offered ∧ reply.edges = [] ∧ policy.environment.Terminal last.residual ∧
        ¬ (Nonempty (policy.Permission last.residual) ∧ ∃ post, policy.consume last.residual post)) ∨
      (last.stage = .received ∧
        reply.edges = [(AcknowledgedHandoff.sendEvent returned.names, .received)])) ∧
    returned.binding.state before last.stage = .pending reply.memory.receipt.owner.packet before ∧
    WriterModel.Enabled (returned.binding.state before last.stage)

private theorem execution_shape (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (rank : R → Nat) (descent : EnvironmentDescent policy rank)
    {first last : Configuration R} (execution : Execution (system policy) first last)
    (offered : first.stage = .offered) :
    let reply := (fragments returned).run execution .offered ⟨first.residual⟩
    (last.stage = .offered ∧ reply = ⟨[], ⟨last.residual⟩⟩ ∧
      execution.word.length + rank last.residual ≤ rank first.residual) ∨
    (last.stage = .received ∧
      reply = ⟨[(AcknowledgedHandoff.sendEvent returned.names, .received)], ⟨last.residual⟩⟩ ∧
      execution.word.length ≤ rank first.residual + 1) := by
  induction execution with
  | nil state =>
      exact Or.inl ⟨offered, rfl, by simp only [Execution.word, List.length_nil, Nat.zero_add, Nat.le_refl]⟩
  | cons event legal rest ih =>
      cases legal with
      | environment action legal =>
          have lowered := descent legal
          rcases ih rfl with ⟨stage, same, bounded⟩ | ⟨stage, same, bounded⟩
          · refine Or.inl ⟨stage, ?_, ?_⟩
            · simpa only [FragmentSelector.run, RecordedEdges.ofExecution, FragmentSelector.runEdges,
                fragments, FragmentReply.append, List.nil_append, RecordedEdges.finish] using same
            · simp only [Execution.word, List.length_cons]
              dsimp only at bounded
              omega
          · refine Or.inr ⟨stage, ?_, ?_⟩
            · simpa only [FragmentSelector.run, RecordedEdges.ofExecution, FragmentSelector.runEdges,
                fragments, FragmentReply.append, List.nil_append, RecordedEdges.finish] using same
            · simp only [Execution.word, List.length_cons]
              dsimp only at bounded
              omega
      | entry permission legal =>
          cases rest with
          | nil => exact Or.inr ⟨rfl, rfl, Nat.le_add_left 1 _⟩
          | cons event legal tail => cases legal

/-- A supplied finite maximal trajectory retains its receipt and still owes writer work. -/
theorem terminal_execution (returned : Return R input capacity index remaining before)
    (policy : Policy R A) (rank : R → Nat) (descent : EnvironmentDescent policy rank)
    {last : Configuration R}
    (execution : Execution (system policy) ⟨returned.returnedResidual, .offered⟩ last)
    (terminal : (system policy).Terminal last) :
    execution.word.length ≤ rank returned.returnedResidual + 1 ∧
      TerminalOutcome returned policy last
        ((fragments returned).run execution .offered ⟨returned.returnedResidual⟩) := by
  rcases execution_shape returned policy rank descent execution rfl with
    ⟨stage, same, bounded⟩ | ⟨stage, same, bounded⟩
  · rw [same]
    dsimp only at bounded
    have blocked := (offered_terminal_iff policy last.residual).mp (stage ▸ terminal)
    have pending : returned.binding.state before last.stage = .pending returned.receipt.owner.packet before := by
      rw [stage]
      rfl
    refine ⟨by omega, rfl, rfl, returned.receipt.returned,
      Or.inl ⟨stage, rfl, blocked⟩, pending, ?_⟩
    rw [pending]
    exact ⟨.write _, .written _, .write _ before⟩
  · rw [same]
    have pending : returned.binding.state before last.stage = .pending returned.receipt.owner.packet before := by
      rw [stage]
      rfl
    refine ⟨bounded, rfl, rfl, returned.receipt.returned,
      Or.inr ⟨stage, rfl⟩, pending, ?_⟩
    rw [pending]
    exact ⟨.write _, .written _, .write _ before⟩

end Minerva.Verification.DependentPayload.WriterEnvironmentMaximal

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.offered_mustComplete' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.offered_mustComplete

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.completeRun_finishes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.completeRun_finishes

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.offered_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.offered_terminal_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.TerminalOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.TerminalOutcome

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.terminal_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximal.terminal_execution
