import Desc.PreparationFinite
import Desc.DependentExamples
import Desc.SourceCapacity

open Aeneas Aeneas.Std Result
open affectio
open MinervaExtract.ResultModel

namespace Desc.Preparation.Examples

open DependentExamples

def emptySupport (initial : desc.State) (_ : Sigma (Prefix initial)) : Finset Bool := ∅

def emptyPreparation (initial : desc.State) : Finite.Decision (emptySupport initial) :=
  fun _ => .Err ⟨rfl⟩

/-- The stopped decision consumes the actual returned receipt history. -/
def receiptPreparation {initial : desc.State} (packet : Sigma (Prefix initial)) :
    core.result.Result Empty (List desc.Packet) := .Err packet.1.outcome.history.val

theorem receipt_reason {initial : desc.State}
    {r : RunResult.Computation (Sigma (Prefix initial))} {after : desc.Store}
    {packet : Sigma (Prefix initial)} {reason : List desc.Packet}
    (returned : stage receiptPreparation r = ok (.Err (.preparation packet reason), after)) :
    reason = packet.1.outcome.history.val := by
  have checked := stopped_decision receiptPreparation returned
  exact (core.result.Result.Err.inj checked).symm

theorem fault_bypasses_preparation {P : RunResult.Success → Type}
    {Ready Reason : Sigma P → Type}
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    (outcome : desc.Outcome) (after : desc.Store) (fault : outcome.tag = .Fault)
    (witness : ∀ success final,
      RunResult.normalize (ok (.Ok (outcome, none), after)) = ok (.Ok success, final) → P success) :
    stage prepare (DependentResult.certify P (ok (.Ok (outcome, none), after)) witness) =
      ok (.Err (.producer (.protocol outcome none (Or.inr fault))), after) := by
  have stopped := RunResult.normalize_stopped outcome none after (Or.inr fault)
  unfold DependentResult.certify
  generalize normalized : RunResult.normalize (ok (.Ok (outcome, none), after)) = result
    at witness stopped ⊢
  cases stopped
  rfl

/-- A successful generated append followed by empty preparation retains its write and lease. -/
theorem append_then_empty {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (owns : Owns before (origin :: frame)) (bit tag : Bool)
    (room : StoreRunRoom before (JudgmentExamples.appendProgram bit tag) origin.state)
    (success : RunResult.Success)
    (call : desc.Store.run before (JudgmentExamples.appendProgram bit tag) origin.handle
      (Slice.new Bool) = ok (.Ok success.raw, after)) :
    ∃ packet : Sigma (Prefix origin.state), packet.1 = success ∧
      stage (emptyPreparation origin.state)
        (runPrefix owns
          ⟨JudgmentExamples.appendProgram bit tag, Slice.new Bool,
            JudgmentExamples.append_admitted bit tag, rfl⟩ room) =
        ok (.Err (.preparation packet ⟨rfl⟩), after) ∧
      Owns after (packet.1.claim :: frame) ∧
      resourceId packet.1.claim.handle = resourceId origin.handle ∧
      after.trace.val = before.trace.val ++ packet.1.outcome.trace.val ∧
      desc.Store.view after origin.handle = ok (.Err .Stale) ∧
      FaultReplay origin.state packet.1.claim.state packet.1.outcome.trace.val ∧
      packet.1.outcome.trace.val.length = 1 ∧
      packet.2.cursor.val = 1 ∧
      packet.1.claim.state.prefix.val.length = origin.state.prefix.val.length + 1 ∧
      after.trace.val ≠ before.trace.val ∧ packet.1.claim.state ≠ origin.state := by
  let request : Request := ⟨JudgmentExamples.appendProgram bit tag, Slice.new Bool,
    JudgmentExamples.append_admitted bit tag, rfl⟩
  have h := owns.run_judgment request.program request.env (admitted_scoped request.admitted) room
  have normalized : RunResult.normalize
      (desc.Store.run before request.program origin.handle request.env) = ok (.Ok success, after) := by
    rw [call, RunResult.normalize_success]
  let rule := prefixRule request origin.state
  let packet : Sigma (Prefix origin.state) :=
    ⟨success, rule success ((RunResult.success_post h normalized).returned_state success.returned)⟩
  have produced : DependentResult.interpret h rule = ok (.Ok packet, after) :=
    DependentResult.certify_return _ _ _ success after normalized
  have stopped : stage (emptyPreparation origin.state) (DependentResult.interpret h rule) =
      ok (.Err (.preparation packet ⟨rfl⟩), after) := by
    rw [produced]
    exact Finite.stage_empty _ _ _ rfl
  have retained := stopped_owned h rule (emptyPreparation origin.state) stopped
  have post := stopped_post h rule (emptyPreparation origin.state) stopped
  have lengths := Source.successful_lengths post.provenance packet.1.tag packet.1.resource
  have stepCount : request.program.steps.val.length = 1 := rfl
  rw [stepCount] at lengths
  have cursor : packet.2.cursor.val = 1 := by
    have size := congrArg List.length packet.2.terminal
    rw [List.length_append, lengths.2] at size
    have position := packet.2.position
    omega
  have changedTrace : after.trace.val ≠ before.trace.val := by
    intro equal
    have size := congrArg List.length retained.2.2.1
    rw [equal, List.length_append, lengths.1] at size
    omega
  have changedState : packet.1.claim.state ≠ origin.state := by
    intro equal
    rw [equal] at lengths
    omega
  exact ⟨packet, rfl, stopped, retained.1, retained.2.1, retained.2.2.1,
    retained.2.2.2.1, retained.2.2.2.2, lengths.1, cursor, lengths.2, changedTrace, changedState⟩

end Desc.Preparation.Examples

/-- info: 'Desc.Preparation.Examples.emptySupport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Examples.emptySupport

/-- info: 'Desc.Preparation.Examples.emptyPreparation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Examples.emptyPreparation

/-- info: 'Desc.Preparation.Examples.receiptPreparation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.Examples.receiptPreparation

/-- info: 'Desc.Preparation.Examples.receipt_reason' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.Examples.receipt_reason

/-- info: 'Desc.Preparation.Examples.fault_bypasses_preparation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.Examples.fault_bypasses_preparation

/-- info: 'Desc.Preparation.Examples.append_then_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.Examples.append_then_empty
