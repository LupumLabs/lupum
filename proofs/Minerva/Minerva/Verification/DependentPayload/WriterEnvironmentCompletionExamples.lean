import Minerva.Verification.DependentPayload.WriterEnvironmentCompletion

set_option autoImplicit false

/-! Genuine receipts distinguish full completion, current blocking and conditional progress. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet WriteOutcome)
open dependent_payload.continuation (Completion)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment WriterEnvironmentRecording WriterEnvironmentCompletion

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
private def foreignNames : Handoff.Names := ⟨⟨7⟩, ⟨13⟩, by decide⟩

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

private abbrev completedExecution := suffixCompletion policy names entry suffix
private abbrev completedReply :=
  (WriterEnvironmentCompletion.fragments returned).run completedExecution .offered ⟨returned.returnedResidual⟩

private theorem acknowledgedTerminal (candidate : Policy Current Action) (residual : Current) :
    (WriterEnvironmentCompletion.system candidate names).Terminal ⟨residual, .acknowledged⟩ :=
  (terminal_iff candidate names _).mpr (Or.inr rfl)

/-- Permission at the updated generation authorizes one entry and the full ordered completion. -/
theorem delayed_genuine_entry_completes :
    (WriterEnvironmentCompletion.system policy names).MustComplete ⟨returned.returnedResidual, .offered⟩ ∧
      completedExecution.word.length = 4 ∧
      completedExecution.word.length ≤ budget returned.returnedResidual + 3 ∧
      TerminalOutcome returned policy ⟨entry.post, .acknowledged⟩ completedReply ∧
      completedReply.edges = phaseEdges names .acknowledged ∧
      completedReply.memory.current = revoked 1 1 ∧ completedReply.memory.receipt = receipt := by
  obtain ⟨bounded, outcome⟩ := terminal_execution returned policy budget budgetDescent completedExecution
    (acknowledgedTerminal policy entry.post)
  have exactReply := suffix_completion_exact returned policy entry suffix
  exact ⟨offered_mustComplete policy names budget budgetDescent returned.returnedResidual,
    rfl, bounded, outcome, congrArg FragmentReply.edges exactReply,
    congrArg (fun reply => reply.memory.current) exactReply, rfl⟩

private def blockedReturn : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, revoked 0 2⟩

private theorem revokedTerminal :
    (WriterEnvironmentCompletion.system policy names).Terminal ⟨revoked 0 2, .offered⟩ := by
  apply (offered_terminal_iff policy names (revoked 0 2)).mpr
  constructor
  · intro action last legal
    cases legal
  · rintro ⟨⟨permission⟩, _, _⟩
    cases permission.down

private abbrev blockedExecution := Execution.nil
  (⟨blockedReturn.returnedResidual, .offered⟩ : Configuration Current)
  (system := WriterEnvironmentCompletion.system policy names)
private abbrev blockedReply :=
  (WriterEnvironmentCompletion.fragments blockedReturn).run blockedExecution .offered
    ⟨blockedReturn.returnedResidual⟩

/-- Current revocation can finish waiting while the closed send and pending write remain enabled. -/
theorem revoked_offered_blocking :
    (WriterEnvironmentCompletion.system policy names).Terminal ⟨blockedReturn.returnedResidual, .offered⟩ ∧
      TerminalOutcome blockedReturn policy ⟨blockedReturn.returnedResidual, .offered⟩ blockedReply ∧
      blockedReply.edges = [] ∧ blockedReply.memory.receipt = receipt ∧
      ¬ Nonempty (policy.Permission blockedReturn.returnedResidual) ∧
      (AcknowledgedHandoff.cut names .offered).erase.enabled = true ∧
      WriterModel.Enabled (blockedReturn.binding.state 91#u32 .offered) := by
  refine ⟨revokedTerminal,
    (terminal_execution blockedReturn policy budget budgetDescent blockedExecution revokedTerminal).2,
    rfl, rfl, ?_, (AcknowledgedHandoff.enabled_iff names .offered).mpr (by decide),
    ⟨_, _, .write packet 91#u32⟩⟩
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
    (WriterEnvironmentCompletion.system noConsumePolicy names).Terminal ⟨returned.returnedResidual, .offered⟩ :=
  (offered_terminal_iff noConsumePolicy names _).mpr
    ⟨fun _ _ legal => False.elim legal, fun ⟨_, _, legal⟩ => False.elim legal⟩

/-- A present current permission still requires an actual legal consumption successor. -/
theorem permission_without_consume_blocks :
    Nonempty (noConsumePolicy.Permission returned.returnedResidual) ∧
      (¬ ∃ post, noConsumePolicy.consume returned.returnedResidual post) ∧
      (WriterEnvironmentCompletion.system noConsumePolicy names).Terminal ⟨returned.returnedResidual, .offered⟩ ∧
      TerminalOutcome returned noConsumePolicy ⟨returned.returnedResidual, .offered⟩
        ((WriterEnvironmentCompletion.fragments returned).run
          (Execution.nil (⟨returned.returnedResidual, .offered⟩ : Configuration Current)
            (system := WriterEnvironmentCompletion.system noConsumePolicy names))
          .offered ⟨returned.returnedResidual⟩) := by
  refine ⟨⟨()⟩, ?_, noConsumeTerminal, ?_⟩
  · rintro ⟨_, legal⟩
    exact False.elim legal
  · exact (terminal_execution returned noConsumePolicy (fun _ => 0) noConsumeDescent
      (Execution.nil _) noConsumeTerminal).2

/-- The old entry endpoint is terminal only in the pre-entry adapter; full work and release are still due. -/
theorem received_and_worked_owe_completion :
    (WriterEnvironment.system policy).Terminal ⟨entry.post, .received⟩ ∧
      ¬ (WriterEnvironmentCompletion.system policy names).Terminal ⟨entry.post, .received⟩ ∧
      ¬ (WriterEnvironmentCompletion.system policy names).Terminal ⟨entry.post, .worked⟩ ∧
      WriterModel.Step (returned.binding.state 91#u32 .received) (.write packet) (.written packet) ∧
      WriterModel.Step (returned.binding.state 91#u32 .worked) (.release packet) (.released packet) ∧
      (∃ event next, (WriterEnvironmentCompletion.system policy names).step ⟨entry.post, .worked⟩ event next) := by
  refine ⟨WriterEnvironmentRecording.received_terminal policy entry.post, ?_, ?_,
    .write packet 91#u32, .release packet, ?_⟩
  · intro terminal
    exact terminal _ _ (.work entry.post)
  · intro terminal
    exact terminal _ _ (.ack entry.post)
  · exact ((post_entry_enabled_correspondence returned policy entry.post .worked (by decide)).2).mpr
      (WriterModel.written_enabled packet)

private def replenishingPolicy : Policy Current Action where
  environment := policy.environment
  Permission := policy.Permission
  consume _ post := post = revoked 8 4

private def replenishingReturn : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, fresh 0 3⟩

private def replenishingEntry : Entry replenishingPolicy where
  pre := fresh 0 3
  post := revoked 8 4
  permission := ⟨rfl⟩
  witnessed := .entry ⟨⟨rfl⟩⟩ rfl

private abbrev replenishedExecution :=
  suffixCompletion replenishingPolicy names replenishingEntry (Execution.nil replenishingEntry.pre)

/-- Consumption can raise residual rank from zero to eight while the remaining closed tail costs two edges. -/
theorem entry_replenishes_rank_then_completes :
    budget replenishingReturn.returnedResidual = 0 ∧ budget replenishingEntry.post = 8 ∧
      (WriterEnvironmentCompletion.system replenishingPolicy names).MustComplete
        ⟨replenishingReturn.returnedResidual, .offered⟩ ∧
      replenishedExecution.word.length = 3 ∧
      replenishedExecution.word.length ≤ budget replenishingReturn.returnedResidual + 3 ∧
      TerminalOutcome replenishingReturn replenishingPolicy ⟨replenishingEntry.post, .acknowledged⟩
        ((WriterEnvironmentCompletion.fragments replenishingReturn).run replenishedExecution
          .offered ⟨replenishingReturn.returnedResidual⟩) := by
  obtain ⟨bounded, outcome⟩ := terminal_execution replenishingReturn replenishingPolicy budget budgetDescent
    replenishedExecution (acknowledgedTerminal replenishingPolicy replenishingEntry.post)
  exact ⟨rfl, rfl, offered_mustComplete replenishingPolicy names budget budgetDescent
    replenishingReturn.returnedResidual, rfl, bounded, outcome⟩

private theorem workedAckExact {P : Type} {Q : Type} (candidate : Policy P Q) (binding : Handoff.Names)
    (residual : P) {event : WriterEnvironmentCompletion.Event Q} {next : Configuration P}
    (legal : (WriterEnvironmentCompletion.system candidate binding).step ⟨residual, .worked⟩ event next) :
    event = .inr (AcknowledgedHandoff.ackEvent binding) := by
  cases legal with
  | pre legal => cases legal
  | ack => rfl

/-- Neither a foreign owner acknowledgement nor another entry can discharge this occurrence. -/
theorem foreign_ack_and_repeat_entry_refused :
    returned.binding.decode (AcknowledgedHandoff.ackEvent foreignNames) = none ∧
      returned.binding.decode (AcknowledgedHandoff.sendEvent foreignNames) = none ∧
      (¬ ∃ next, (WriterEnvironmentCompletion.system policy names).step ⟨entry.post, .worked⟩
        (.inr (AcknowledgedHandoff.ackEvent foreignNames)) next) ∧
      (¬ ∃ next, (WriterEnvironmentCompletion.system policy names).step ⟨entry.post, .received⟩
        (.inl .entry) next) := by
  refine ⟨returned.binding.decode_foreign_ack foreignNames.owner (by decide),
    returned.binding.decode_foreign_send foreignNames.owner (by decide), ?_, ?_⟩
  · rintro ⟨next, legal⟩
    have required := workedAckExact policy names entry.post legal
    simp [AcknowledgedHandoff.ackEvent, names, foreignNames] at required
  · rintro ⟨next, legal⟩
    cases legal with
    | pre legal => cases legal

private def heartbeatPolicy : Policy Current Unit where
  environment := ⟨fun first _ last => last = first⟩
  Permission := policy.Permission
  consume := Consume

private def heartbeatRun :
    (WriterEnvironmentCompletion.system heartbeatPolicy names).InfiniteRun ⟨returned.returnedResidual, .offered⟩ where
  state _ := ⟨returned.returnedResidual, .offered⟩
  start := rfl
  next _ := ⟨.inl (.environment ()), .pre (.environment () rfl)⟩

private def heartbeatExecution : Execution (WriterEnvironmentCompletion.system heartbeatPolicy names)
    ⟨returned.returnedResidual, .offered⟩ ⟨returned.returnedResidual, .offered⟩ :=
  .cons (.inl (.environment ())) (.pre (.environment () rfl)) (.nil _)

private abbrev heartbeatReply := (WriterEnvironmentCompletion.fragments returned).run heartbeatExecution
  .offered ⟨returned.returnedResidual⟩

/-- Repeatable empty movement preserves receipt safety while refuting every proposed descent rank. -/
theorem heartbeat_retains_prefix_without_descent :
    Nonempty ((WriterEnvironmentCompletion.system heartbeatPolicy names).InfiniteRun
      ⟨returned.returnedResidual, .offered⟩) ∧
      (∀ rank : Current → Nat, ¬ EnvironmentDescent heartbeatPolicy rank) ∧
      RecordedEdges.Valid (AcknowledgedHandoff.system names) .offered heartbeatReply.edges ∧
      heartbeatReply.edges = [] ∧ heartbeatReply.memory.current = returned.returnedResidual ∧
      heartbeatReply.memory.receipt = receipt ∧
      dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
        ok (.Ok heartbeatReply.memory.receipt.owner, heartbeatReply.memory.receipt.back,
          heartbeatReply.memory.receipt.after) := by
  refine ⟨⟨heartbeatRun⟩, ?_,
    (run_retains_actual_return returned heartbeatPolicy heartbeatExecution ⟨rfl, rfl⟩).1,
    rfl, rfl, rfl, receipt.returned⟩
  intro rank descent
  exact Nat.lt_irrefl (rank returned.returnedResidual)
    (descent (first := returned.returnedResidual) (action := ()) rfl)

private theorem actualScalar : WriterModel.numeral packet.completion = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

/-- The actual calls keep the complete packet and restore the child's scalar through the original callback. -/
theorem complete_callbacks_and_packet_store :
    ∃ next writeBack releaseBack,
      dependent_writer.Produced.write receipt.owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released packet, releaseBack) ∧
      next.packet = packet ∧ next.writer.resource = 1#u32 ∧
      receipt.back (.Ok (writeBack (.Written (releaseBack (.Released packet))))) = 1#u32 ∧
      (returned.binding.state 91#u32 .acknowledged).packet = packet ∧
      (returned.binding.state 91#u32 .acknowledged).store = 1#u32 ∧
      completedReply.memory.receipt.owner.packet = packet ∧
      Zipper.system.Terminal (AcknowledgedHandoff.cut names .acknowledged) ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.readiness = .blocked := by
  obtain ⟨next, writeBack, releaseBack, write, release, restore, retained⟩ := generated_completion returned
  have same : next = WriterCorrespondence.written packet :=
    WriteOutcome.Written.inj (congrArg Prod.fst
      (Result.ok.inj (write.symm.trans (WriterCorrespondence.write_exact packet 91#u32))))
  have store : next.writer.resource = 1#u32 := by
    rw [same]
    exact actualScalar
  refine ⟨next, writeBack, releaseBack, write, release, retained, store, restore.trans actualScalar,
    rfl, actualScalar, rfl, ?_, AcknowledgedHandoff.acknowledged_blocked names⟩
  exact ((post_entry_terminal_correspondence returned policy entry.post .acknowledged (by decide)).1).mp
    (acknowledgedTerminal policy entry.post)

end Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.delayed_genuine_entry_completes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.delayed_genuine_entry_completes

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.revoked_offered_blocking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.revoked_offered_blocking

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.permission_without_consume_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.permission_without_consume_blocks

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.received_and_worked_owe_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.received_and_worked_owe_completion

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.entry_replenishes_rank_then_completes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.entry_replenishes_rank_then_completes

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.foreign_ack_and_repeat_entry_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.foreign_ack_and_repeat_entry_refused

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.heartbeat_retains_prefix_without_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.heartbeat_retains_prefix_without_descent

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.complete_callbacks_and_packet_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentCompletionExamples.complete_callbacks_and_packet_store
