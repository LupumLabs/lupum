import Desc.Dependent

/-!
# Pure preparation after an actual owned return

Preparation receives Cartesian packet data. The adapter retains the store;
authority follows from the producer judgment, not from the packet's metadata.
-/

open Aeneas Aeneas.Std Result
open affectio
open MinervaExtract.ResultModel

namespace Desc.Preparation

variable {P : RunResult.Success → Type}
variable {Ready Reason : Sigma P → Type}

/-- A preparation stop retains the success on which its evidence depends. -/
inductive Stop (P : RunResult.Success → Type) (Reason : Sigma P → Type) where
  | producer (stop : RunResult.Stop)
  | preparation (packet : Sigma P) (reason : Reason packet)

abbrev Computation (P : RunResult.Success → Type) (Ready Reason : Sigma P → Type) :=
  State.Computation (Sigma Ready) (Stop P Reason) desc.Store

def stage (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet)) :
    RunResult.Computation (Sigma P) → Computation P Ready Reason
  | .ok (.Ok packet, after) =>
    match prepare packet with
    | .Ok value => ok (.Ok ⟨packet, value⟩, after)
    | .Err reason => ok (.Err (.preparation packet reason), after)
  | .ok (.Err stop, after) => ok (.Err (.producer stop), after)
  | .fail error => fail error
  | .div => div

/-- The completed producer observation retained by either preparation branch. -/
def producerResult : Computation P Ready Reason → RunResult.Computation (Sigma P)
  | .ok (.Ok ⟨packet, _⟩, after) => ok (.Ok packet, after)
  | .ok (.Err (.preparation packet _), after) => ok (.Ok packet, after)
  | .ok (.Err (.producer stop), after) => ok (.Err stop, after)
  | .fail error => fail error
  | .div => div

theorem producerResult_stage
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    (r : RunResult.Computation (Sigma P)) : producerResult (stage prepare r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, after⟩
    cases result with
    | Err _ => rfl
    | Ok packet => simp only [stage]; cases prepare packet <;> rfl

theorem stage_ready
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    (packet : Sigma P) (after : desc.Store) (value : Ready packet)
    (checked : prepare packet = .Ok value) :
    stage prepare (ok (.Ok packet, after)) = ok (.Ok ⟨packet, value⟩, after) := by
  simp [stage, checked]

theorem stage_stopped
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    (packet : Sigma P) (after : desc.Store) (reason : Reason packet)
    (checked : prepare packet = .Err reason) :
    stage prepare (ok (.Ok packet, after)) = ok (.Err (.preparation packet reason), after) := by
  simp [stage, checked]

theorem stage_producer_stop
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    (stop : RunResult.Stop) (after : desc.Store) :
    stage prepare (ok (.Err stop, after)) = ok (.Err (.producer stop), after) := rfl

theorem stage_fail
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet)) (error : Error) :
    stage prepare (fail error) = fail error := rfl

theorem stage_div
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet)) :
    stage prepare div = div := rfl

theorem ready_producer
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {r : RunResult.Computation (Sigma P)} {packet : Sigma P} {after : desc.Store}
    {value : Ready packet}
    (returned : stage prepare r = ok (.Ok ⟨packet, value⟩, after)) :
    r = ok (.Ok packet, after) := by
  have same := congrArg producerResult returned
  rwa [producerResult_stage] at same

theorem stopped_producer
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {r : RunResult.Computation (Sigma P)} {packet : Sigma P} {after : desc.Store}
    {reason : Reason packet}
    (returned : stage prepare r = ok (.Err (.preparation packet reason), after)) :
    r = ok (.Ok packet, after) := by
  have same := congrArg producerResult returned
  rwa [producerResult_stage] at same

theorem ready_decision
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {r : RunResult.Computation (Sigma P)} {packet : Sigma P} {after : desc.Store}
    {value : Ready packet}
    (returned : stage prepare r = ok (.Ok ⟨packet, value⟩, after)) :
    prepare packet = .Ok value := by
  rw [ready_producer prepare returned] at returned
  cases checked : prepare packet with
  | Ok actual =>
    simp only [stage, checked] at returned
    cases returned
    rfl
  | Err reason => simp [stage, checked] at returned

theorem stopped_decision
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {r : RunResult.Computation (Sigma P)} {packet : Sigma P} {after : desc.Store}
    {reason : Reason packet}
    (returned : stage prepare r = ok (.Err (.preparation packet reason), after)) :
    prepare packet = .Err reason := by
  rw [stopped_producer prepare returned] at returned
  cases checked : prepare packet with
  | Ok value => simp [stage, checked] at returned
  | Err actual =>
    simp only [stage, checked] at returned
    cases returned
    rfl

theorem interpret_erases {request : Request} {origin : Claim} {frame : List Claim}
    {before : desc.Store} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : DependentResult.Rule request origin.state P)
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet)) :
    RunResult.restore (State.mapValue Sigma.fst
      (producerResult (stage prepare (DependentResult.interpret h rule)))) = r := by
  rw [producerResult_stage, DependentResult.interpret_erases]

theorem ready_post {request : Request} {origin : Claim} {frame : List Claim}
    {before after : desc.Store} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : DependentResult.Rule request origin.state P)
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {packet : Sigma P} {value : Ready packet}
    (returned : stage prepare (DependentResult.interpret h rule) =
      ok (.Ok ⟨packet, value⟩, after)) :
    RunPost request.program request.env origin frame before after packet.1.outcome packet.1.raw.2 :=
  DependentResult.interpret_post h rule (ready_producer prepare returned)

theorem stopped_post {request : Request} {origin : Claim} {frame : List Claim}
    {before after : desc.Store} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : DependentResult.Rule request origin.state P)
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {packet : Sigma P} {reason : Reason packet}
    (returned : stage prepare (DependentResult.interpret h rule) =
      ok (.Err (.preparation packet reason), after)) :
    RunPost request.program request.env origin frame before after packet.1.outcome packet.1.raw.2 :=
  DependentResult.interpret_post h rule (stopped_producer prepare returned)

/-- The stop retains the returned lease, its receipt trace, and the replayed resource state. -/
theorem stopped_owned {request : Request} {origin : Claim} {frame : List Claim}
    {before after : desc.Store} {r : RunComputation}
    (h : RunJudgment request.program request.env origin frame before r)
    (rule : DependentResult.Rule request origin.state P)
    (prepare : ∀ packet, core.result.Result (Ready packet) (Reason packet))
    {packet : Sigma P} {reason : Reason packet}
    (returned : stage prepare (DependentResult.interpret h rule) =
      ok (.Err (.preparation packet reason), after)) :
    Owns after (packet.1.claim :: frame) ∧
    resourceId packet.1.claim.handle = resourceId origin.handle ∧
    after.trace.val = before.trace.val ++ packet.1.outcome.trace.val ∧
    desc.Store.view after origin.handle = ok (.Err .Stale) ∧
    FaultReplay origin.state packet.1.claim.state packet.1.outcome.trace.val := by
  have post := stopped_post h rule prepare returned
  have owned := post.returned_owns packet.1.returned
  exact ⟨owned.1, owned.2, post.trace, post.stale,
    (post.returned_state packet.1.returned).replay⟩

end Desc.Preparation

/-- info: 'Desc.Preparation.Stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.Stop

/-- info: 'Desc.Preparation.Computation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.Computation

/-- info: 'Desc.Preparation.stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stage

/-- info: 'Desc.Preparation.producerResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.producerResult

/-- info: 'Desc.Preparation.producerResult_stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.producerResult_stage

/-- info: 'Desc.Preparation.stage_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stage_ready

/-- info: 'Desc.Preparation.stage_stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stage_stopped

/-- info: 'Desc.Preparation.stage_producer_stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stage_producer_stop

/-- info: 'Desc.Preparation.stage_fail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stage_fail

/-- info: 'Desc.Preparation.stage_div' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stage_div

/-- info: 'Desc.Preparation.ready_producer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.ready_producer

/-- info: 'Desc.Preparation.stopped_producer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stopped_producer

/-- info: 'Desc.Preparation.ready_decision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.ready_decision

/-- info: 'Desc.Preparation.stopped_decision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Preparation.stopped_decision

/-- info: 'Desc.Preparation.interpret_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.interpret_erases

/-- info: 'Desc.Preparation.ready_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.ready_post

/-- info: 'Desc.Preparation.stopped_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.stopped_post

/-- info: 'Desc.Preparation.stopped_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Preparation.stopped_owned
