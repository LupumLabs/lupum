import Minerva.Verification.DependentPayload.WriterEnvironmentMaximal

set_option autoImplicit false

/-! Actual generated receipts accompany delayed entry and genuine blocking. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet)
open dependent_payload.continuation (Completion)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment WriterEnvironmentRecording WriterEnvironmentMaximal

private abbrev Current := Nat × Nat × Bool
private def fresh (budget generation : Nat) : Current := ⟨budget, generation, true⟩
private def revoked (budget generation : Nat) : Current := ⟨budget, generation, false⟩

private inductive Action where
  | tick | revoke

private inductive EnvironmentStep : Current → Action → Current → Prop
  | tick (budget generation : Nat) : EnvironmentStep (fresh (budget + 1) generation) .tick
      (fresh budget (generation + 1))
  | revoke (budget generation : Nat) : EnvironmentStep (fresh (budget + 1) generation) .revoke
      (revoked budget (generation + 1))

private inductive Consume : Current → Current → Prop
  | use (budget generation : Nat) : Consume (fresh budget generation) (revoked budget generation)

private def policy : Policy Current Action where
  environment := ⟨EnvironmentStep⟩
  Permission residual := PLift (residual.2.2 = true)
  consume := Consume

private def budget (residual : Current) : Nat := residual.1

private theorem budgetDescent : EnvironmentDescent policy budget := by
  intro first last action legal
  cases legal <;> exact Nat.lt_succ_self _

private def completion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩
private def packet : Packet := ⟨0#usize, completion⟩
private def names : Handoff.Names := ⟨⟨7⟩, ⟨11⟩, by decide⟩

private theorem producerRun : dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
    ok (.Ok completion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private def receipt : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize 91#u32 where
  owner := WriterCorrespondence.pending packet 91#u32
  back := WriterCorrespondence.productionBack 91#u32
  after := 2#usize
  returned := WriterCorrespondence.produce_exact 91#u32 producerRun

private def returned : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, fresh 2 0⟩

private def suffix : Execution policy.environment (fresh 2 0) (fresh 1 1) :=
  .cons .tick (.tick 1 0) (.nil _)

private def entry : Entry policy where
  pre := fresh 1 1
  post := revoked 1 1
  permission := ⟨rfl⟩
  witnessed := .entry ⟨⟨rfl⟩⟩ (.use 1 1)

private abbrev enteredExecution := suffixEntry policy entry suffix
private abbrev enteredReply := (fragments returned).run enteredExecution .offered ⟨returned.returnedResidual⟩

/-- The changed residual authorizes entry, while the generated packet and callback survive. -/
theorem genuine_delayed_entry :
    (system policy).MustComplete ⟨returned.returnedResidual, .offered⟩ ∧
      enteredExecution.word.length ≤ budget returned.returnedResidual + 1 ∧
      TerminalOutcome returned policy ⟨entry.post, .received⟩ enteredReply ∧
      enteredReply.edges = [(AcknowledgedHandoff.sendEvent names, .received)] ∧
      enteredReply.memory.current = revoked 1 1 ∧
      enteredReply.memory.receipt.owner.packet = packet ∧
      enteredReply.memory.receipt.back = WriterCorrespondence.productionBack 91#u32 := by
  obtain ⟨bounded, outcome⟩ := terminal_execution returned policy budget budgetDescent enteredExecution
    (received_terminal policy entry.post)
  have exactReply := suffix_entry_exact returned policy entry suffix
  exact ⟨offered_mustComplete policy budget budgetDescent returned.returnedResidual,
    bounded, outcome, congrArg FragmentReply.edges exactReply,
    congrArg (fun reply => reply.memory.current) exactReply, rfl, rfl⟩

private def blockedReturn : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, revoked 0 2⟩

private theorem revoked_terminal : (system policy).Terminal ⟨revoked 0 2, .offered⟩ := by
  apply (offered_terminal_iff policy (revoked 0 2)).mpr
  constructor
  · intro action last legal
    cases legal
  · rintro ⟨⟨permission⟩, _, _⟩
    cases permission.down

private def blockedExecution :
    Execution (system policy) ⟨revoked 0 2, .offered⟩ ⟨revoked 0 2, .offered⟩ := .nil _

/-- Rank zero can end with no entry and the actual producer receipt still retained. -/
theorem revoked_zero_budget_blocking :
    (system policy).Terminal ⟨blockedReturn.returnedResidual, .offered⟩ ∧
      blockedExecution.word.length ≤ budget blockedReturn.returnedResidual + 1 ∧
      TerminalOutcome blockedReturn policy ⟨blockedReturn.returnedResidual, .offered⟩
        ((fragments blockedReturn).run blockedExecution .offered
          ⟨blockedReturn.returnedResidual⟩) ∧
      ¬ Nonempty (policy.Permission blockedReturn.returnedResidual) := by
  obtain ⟨bounded, outcome⟩ := terminal_execution blockedReturn policy budget budgetDescent
    blockedExecution revoked_terminal
  refine ⟨revoked_terminal, bounded, outcome, ?_⟩
  rintro ⟨permission⟩
  cases permission.down

private def noConsumePolicy : Policy Current Unit where
  environment := ⟨fun _ _ _ => False⟩
  Permission _ := Unit
  consume _ _ := False

private theorem noConsumeDescent : EnvironmentDescent noConsumePolicy (fun _ => 0) := by
  intro first last action legal
  exact False.elim legal

private theorem noConsumeTerminal :
    (system noConsumePolicy).Terminal ⟨returned.returnedResidual, .offered⟩ := by
  apply (offered_terminal_iff noConsumePolicy returned.returnedResidual).mpr
  exact ⟨fun _ _ legal => False.elim legal, fun ⟨_, _, legal⟩ => False.elim legal⟩

/-- A current permission witness does not create a consumption successor. -/
theorem permission_without_consume_blocks :
    Nonempty (noConsumePolicy.Permission returned.returnedResidual) ∧
      (¬ ∃ post, noConsumePolicy.consume returned.returnedResidual post) ∧
      (system noConsumePolicy).Terminal ⟨returned.returnedResidual, .offered⟩ ∧
      TerminalOutcome returned noConsumePolicy ⟨returned.returnedResidual, .offered⟩
        ((fragments returned).run
          (Execution.nil (⟨returned.returnedResidual, .offered⟩ : Configuration Current)
            (system := system noConsumePolicy)) .offered ⟨returned.returnedResidual⟩) := by
  refine ⟨⟨()⟩, ?_, noConsumeTerminal, ?_⟩
  · rintro ⟨_, legal⟩
    exact False.elim legal
  · exact (terminal_execution returned noConsumePolicy (fun _ => 0) noConsumeDescent
      (Execution.nil _) noConsumeTerminal).2

private def replenishingPolicy : Policy Current Action where
  environment := policy.environment
  Permission := policy.Permission
  consume _ post := post = revoked 8 4

private theorem replenishingDescent : EnvironmentDescent replenishingPolicy budget :=
  budgetDescent

private def replenishingReturn : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, fresh 0 3⟩

private def replenishingEntry : Entry replenishingPolicy where
  pre := fresh 0 3
  post := revoked 8 4
  permission := ⟨rfl⟩
  witnessed := .entry ⟨⟨rfl⟩⟩ rfl

/-- Entry may raise residual rank from zero to eight while consuming just one edge. -/
theorem entry_replenishes_residual_rank :
    budget replenishingReturn.returnedResidual = 0 ∧ budget replenishingEntry.post = 8 ∧
      (system replenishingPolicy).MustComplete ⟨replenishingReturn.returnedResidual, .offered⟩ ∧
      replenishingEntry.execution.word.length = 1 ∧
      replenishingEntry.execution.word.length ≤ budget replenishingReturn.returnedResidual + 1 ∧
      TerminalOutcome replenishingReturn replenishingPolicy ⟨replenishingEntry.post, .received⟩
        ((fragments replenishingReturn).run replenishingEntry.execution .offered
          ⟨replenishingReturn.returnedResidual⟩) := by
  obtain ⟨bounded, outcome⟩ := terminal_execution replenishingReturn replenishingPolicy budget
    replenishingDescent replenishingEntry.execution
    (received_terminal replenishingPolicy replenishingEntry.post)
  exact ⟨rfl, rfl, offered_mustComplete replenishingPolicy budget replenishingDescent
    replenishingReturn.returnedResidual, rfl, bounded, outcome⟩

private def heartbeatPolicy : Policy Current Unit where
  environment := ⟨fun first _ last => last = first⟩
  Permission := policy.Permission
  consume := Consume

private def heartbeatRun : (system heartbeatPolicy).InfiniteRun ⟨returned.returnedResidual, .offered⟩ where
  state _ := ⟨returned.returnedResidual, .offered⟩
  start := rfl
  next _ := ⟨.environment (), .environment () rfl⟩

/-- A repeatable empty environment edge rejects every proposed natural descent rank. -/
theorem heartbeat_incompatible_with_descent :
    Nonempty ((system heartbeatPolicy).InfiniteRun ⟨returned.returnedResidual, .offered⟩) ∧
      ∀ rank : Current → Nat, ¬ EnvironmentDescent heartbeatPolicy rank := by
  refine ⟨⟨heartbeatRun⟩, ?_⟩
  intro rank descent
  exact Nat.lt_irrefl (rank returned.returnedResidual)
    (descent (first := returned.returnedResidual) (action := ()) rfl)

/-- Adapter terminality at received still enables the actual packet's writer work. -/
theorem received_still_enables_writer :
    (system policy).Terminal ⟨entry.post, .received⟩ ∧
      (AcknowledgedHandoff.system names).step .received AcknowledgedHandoff.workEvent .worked ∧
      ¬ (AcknowledgedHandoff.system names).Terminal .received ∧
      WriterModel.Step (returned.binding.state 91#u32 .received) (.write packet) (.written packet) ∧
      ¬ WriterModel.Final (returned.binding.state 91#u32 .received) := by
  refine ⟨received_terminal policy entry.post, .work, ?_, .write packet 91#u32, ?_⟩
  · intro terminal
    exact terminal _ _ .work
  · rintro ⟨_, equal⟩
    cases equal

end Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.genuine_delayed_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.genuine_delayed_entry

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.revoked_zero_budget_blocking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.revoked_zero_budget_blocking

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.permission_without_consume_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.permission_without_consume_blocks

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.entry_replenishes_residual_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.entry_replenishes_residual_rank

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.heartbeat_incompatible_with_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.heartbeat_incompatible_with_descent

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.received_still_enables_writer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentMaximalExamples.received_still_enables_writer
