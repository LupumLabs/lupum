import Minerva.Verification.DependentPayload.WriterEnvironmentRecording

/-! A generated receipt survives budgeted permission changes and unbounded
heartbeats. Bounded waiting supplies neither entry nor global maximality. -/

namespace Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet)
open dependent_payload.continuation (Completion)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open WriterEnvironment WriterEnvironmentRecording

private inductive Lease where
  | fresh (budget generation : Nat)
  | revoked (budget generation : Nat)

private inductive Certificate : Lease → Type
  | fresh (budget generation : Nat) : Certificate (.fresh budget generation)
  | revoked (budget generation : Nat) : Certificate (.revoked budget generation)

private abbrev Current := Residual Lease Certificate
private def fresh (budget generation : Nat) : Current := ⟨.fresh budget generation, .fresh budget generation⟩
private def revoked (budget generation : Nat) : Current := ⟨.revoked budget generation, .revoked budget generation⟩

private inductive Action where
  | tick | revoke

private inductive EnvironmentStep : Current → Action → Current → Prop
  | tick (budget generation : Nat) : EnvironmentStep (fresh (budget + 1) generation) .tick
      (fresh budget (generation + 1))
  | revoke (budget generation : Nat) : EnvironmentStep (fresh (budget + 1) generation) .revoke
      (revoked budget (generation + 1))

private structure Ticket (generation : Nat) where
  stamp : Nat
  current : stamp = generation

private def permission (residual : Current) : Type := match residual.data with
  | .fresh _ generation => Ticket generation
  | .revoked _ _ => Empty

private inductive Consume : Current → Current → Prop
  | use (budget generation : Nat) : Consume (fresh budget generation) (revoked budget generation)

private def policy : Policy Current Action where
  environment := ⟨EnvironmentStep⟩
  Permission := permission
  consume := Consume

private def budget (residual : Current) : Nat := match residual.data with
  | .fresh amount _ | .revoked amount _ => amount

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
  permission := ⟨1, rfl⟩
  witnessed := .entry ⟨⟨1, rfl⟩⟩ (.use 1 1)

private abbrev entered := (fragments returned).run (suffixEntry policy entry suffix) .offered ⟨fresh 2 0⟩

/-- A budgeted tick changes the permission generation before the exact actual-name entry. -/
theorem budgeted_delayed_entry :
    (fragments returned).run (environmentExecution policy suffix) .offered ⟨fresh 2 0⟩ =
        (⟨[], ⟨fresh 1 1⟩⟩ : FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) ∧
      entered = ⟨[(AcknowledgedHandoff.sendEvent names, .received)], ⟨revoked 1 1⟩⟩ ∧
      entry.permission.stamp = 1 ∧ suffix.word.length + budget entry.pre ≤ budget returned.returnedResidual ∧
      (suffixEntry policy entry suffix).word.length ≤ budget returned.returnedResidual + 1 ∧
      entered.memory.receipt = receipt ∧
      entered.memory.receipt.owner.packet = packet ∧ entered.memory.receipt.owner.packet.index = 0#usize ∧
      WriterModel.Checked .One entered.memory.receipt.owner.packet ∧
      entered.memory.receipt.back (.Ok (WriterCorrespondence.pending packet 17#u32)) = 17#u32 ∧
      dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
        ok (.Ok entered.memory.receipt.owner, entered.memory.receipt.back, entered.memory.receipt.after) := by
  refine ⟨WriterEnvironmentRecording.run_environment returned policy suffix,
    suffix_entry_exact returned policy entry suffix, rfl,
    environment_length_rank policy budget budgetDescent suffix,
    suffix_entry_length_bound policy budget budgetDescent entry suffix,
    rfl, rfl, rfl, (Frame.laws entered.memory).2.2.2.1, rfl, (Frame.laws entered.memory).1⟩

private def blockedReturn : Return Current .One 5#usize 0#usize 8#usize 91#u32 :=
  ⟨receipt, names, revoked 0 2⟩

/-- Zero environmental budget and genuine success permit a nil prefix with no current entry permission. -/
theorem blocked_zero_budget_does_not_force_entry :
    EnvironmentDescent policy budget ∧ budget blockedReturn.returnedResidual = 0 ∧
      (fragments blockedReturn).run
        (Execution.nil (⟨revoked 0 2, .offered⟩ : Configuration Current) : Execution (system policy) _ _)
        .offered ⟨revoked 0 2⟩ =
        (⟨[], ⟨revoked 0 2⟩⟩ : FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame blockedReturn)) ∧
      dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
        ok (.Ok blockedReturn.receipt.owner, blockedReturn.receipt.back, blockedReturn.receipt.after) ∧
      (∀ next : Configuration Current, ¬ (system policy).step ⟨revoked 0 2, .offered⟩ .entry next) := by
  refine ⟨budgetDescent, rfl, rfl, receipt.returned, ?_⟩
  intro next legal
  cases legal with
  | entry permitted _ => obtain ⟨impossible⟩ := permitted; exact Empty.elim impossible

/-- The all-step rank excludes an infinite recording rather than promising an entry event. -/
theorem ranked_waiting_has_no_infinite_recording
    {run : (system policy).InfiniteRun ⟨returned.returnedResidual, .offered⟩}
    (recording : InfiniteRecording.Recording run) : False :=
  no_infinite_recording returned policy budget budgetDescent recording

private def heartbeatPolicy : Policy Current Unit where
  environment := ⟨fun first _ last => last = first⟩
  Permission := permission
  consume := Consume

private def heartbeatRun : (system heartbeatPolicy).InfiniteRun ⟨returned.returnedResidual, .offered⟩ where
  state _ := ⟨returned.returnedResidual, .offered⟩
  start := rfl
  next _ := ⟨.environment (), .environment () rfl⟩

private def heartbeatRecording : InfiniteRecording.Recording heartbeatRun where
  label _ := .environment ()
  step _ := .environment () rfl

private theorem heartbeat_selected (n : Nat) :
    heartbeatRecording.selected (fragments returned) .offered ⟨returned.returnedResidual⟩ n =
      (⟨[], ⟨returned.returnedResidual⟩⟩ : FragmentReply AcknowledgedHandoff.Stage Zipper.Event (Frame returned)) := by
  induction n with
  | zero => exact InfiniteRecording.Recording.selected_zero _ _ _ _
  | succ n ih => rw [InfiniteRecording.Recording.selected_succ, ih]; rfl

/-- Arbitrary legal heartbeat loops keep actual receipts safely but supply neither productivity nor rank. -/
theorem repeatable_heartbeat_retains_receipt_without_productivity :
    (∀ n, let reply := heartbeatRecording.selected (fragments returned) .offered ⟨returned.returnedResidual⟩ n
      RecordedEdges.Valid (AcknowledgedHandoff.system names) .offered reply.edges ∧
        reply.edges = [] ∧ reply.memory.current = returned.returnedResidual ∧
        reply.memory.receipt = receipt ∧
        reply.memory.receipt.owner.packet = packet ∧
        reply.memory.receipt.back (.Ok (WriterCorrespondence.pending packet 17#u32)) = 17#u32) ∧
      ¬ InfiniteLifting.Productive heartbeatRecording (fragments returned) .offered ⟨returned.returnedResidual⟩ ∧
      (∀ rank : Current → Nat, ¬ EnvironmentDescent heartbeatPolicy rank) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rw [heartbeat_selected]
    exact ⟨True.intro, rfl, rfl, rfl, rfl, rfl⟩
  · intro productive
    obtain ⟨n, enough⟩ := productive 1
    rw [heartbeat_selected] at enough
    exact Nat.not_succ_le_zero _ enough
  · intro rank descent
    have impossible : rank returned.returnedResidual < rank returned.returnedResidual :=
      descent (first := returned.returnedResidual) (last := returned.returnedResidual) (action := ()) rfl
    exact Nat.lt_irrefl _ impossible

/-- Concrete entry closes this adapter while the actual abstract handoff still owes writer work. -/
theorem received_terminal_illusion :
    entered.memory.receipt.owner.packet = packet ∧
      (system policy).Terminal ⟨entry.post, .received⟩ ∧
      (AcknowledgedHandoff.system returned.names).step .received AcknowledgedHandoff.workEvent .worked ∧
      ¬ (AcknowledgedHandoff.system returned.names).Terminal .received := by
  refine ⟨rfl, received_terminal policy entry.post, .work, ?_⟩
  intro terminal
  exact terminal _ _ .work

end Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.budgeted_delayed_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.budgeted_delayed_entry

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.blocked_zero_budget_does_not_force_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.blocked_zero_budget_does_not_force_entry

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.ranked_waiting_has_no_infinite_recording' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.ranked_waiting_has_no_infinite_recording

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.repeatable_heartbeat_retains_receipt_without_productivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.repeatable_heartbeat_retains_receipt_without_productivity

/-- info: 'Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.received_terminal_illusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterEnvironmentRecordingExamples.received_terminal_illusion
