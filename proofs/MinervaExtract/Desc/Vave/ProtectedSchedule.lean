import Desc.PreparedSchedule
import Desc.Vave.ProtectedFactory

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.Protected.Schedule

open vave.continuation.protected
open Desc.Prepared.Schedule

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

inductive OutcomeHandoff {E : Type} :
    core.result.Result desc.prepared.Materialized (desc.prepared.PrepareError E) →
    core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E) → Prop
  | error (reason) : OutcomeHandoff (.Err reason) (.Err reason)
  | receipt (ready receipt) (outcome : receipt.outcome = ready.outcome) :
      OutcomeHandoff (.Ok ready) (.Ok receipt)

def InvocationProfile {E : Type}
    (result : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E))
    (log : List Attempt) : Prop :=
  ∃ admission constructed, Path admission constructed log ∧ OutcomeHandoff constructed result

theorem InvocationProfile.length_le {E : Type} {result : core.result.Result desc.prepared.Receipt
    (desc.prepared.PrepareError E)} {log} (profile : InvocationProfile result log) : log.length ≤ 6 := by
  obtain ⟨_, _, path, _⟩ := profile
  exact path.length_le

theorem InvocationProfile.receipt_length {E : Type} (receipt : desc.prepared.Receipt) {log}
    (profile : InvocationProfile (E := E) (.Ok receipt) log) :
    log.length = if faulted receipt.outcome.tag then 3 else 6 := by
  obtain ⟨_, _, path, handoff⟩ := profile
  cases handoff with
  | receipt ready receipt outcome =>
    cases path with
    | complete a ready call => simp [accepted, requests_length, outcome]

theorem commit_outcome (prepared written : desc.prepared.Prepared) (receipt : desc.prepared.Receipt)
    (call : desc.prepared.Prepared.commit prepared = ok (receipt, written)) :
    receipt.outcome = prepared.outcome := by
  unfold desc.prepared.Prepared.commit at call
  obtain ⟨⟨_, _⟩, _, call⟩ := (bind_ok _ _ _).mp call
  obtain ⟨⟨_, _⟩, _, call⟩ := (bind_ok _ _ _).mp call
  simp only [uncurry, core.mem.replace] at call
  split at call <;> cases call <;> rfl

/-- The transcript follows the same factory return and commit as the receipt. -/
theorem factory_profile {R E : Type} (reserve : desc.prepared.Reservation R E)
    (log : R → List Attempt) (tracks : Tracks reserve log)
    (store after : desc.Store) (program : desc.Program) (owner : desc.Handle)
    (limits : desc.prepared.Limits) (storage next : R)
    (result : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E))
    (call : (factory reserve).invoke storage store program owner limits = ok (result, next, after)) :
    ∃ added, log next = log storage ++ added ∧ InvocationProfile result added := by
  unfold factory at call
  obtain ⟨⟨constructed, back, provider⟩, construction, call⟩ := (bind_ok _ _ _).mp call
  simp only [uncurry] at call
  cases constructed with
  | Err reason =>
    have actual := (Desc.Prepared.factory_error reserve store program owner (Slice.new Bool)
      limits storage provider reason back construction).1
    obtain ⟨added, calls, path⟩ := materialize_path reserve store program owner
      (Slice.new Bool) limits storage provider (.Err reason) actual
    cases call
    exact ⟨added, calls.trace log tracks, _, _, path, .error reason⟩
  | Ok prepared =>
    obtain ⟨ready, actual, same, _⟩ := Desc.Prepared.factory_success reserve store program owner
      (Slice.new Bool) limits storage provider prepared back construction
    obtain ⟨added, calls, path⟩ := materialize_path reserve store program owner
      (Slice.new Bool) limits storage provider (.Ok ready) actual
    obtain ⟨⟨receipt, written⟩, committed, call⟩ := (bind_ok _ _ _).mp call
    cases call
    refine ⟨added, calls.trace log tracks, _, _, path, .receipt ready receipt ?_⟩
    simpa [same, Desc.Prepared.attach] using commit_outcome prepared written receipt committed

def invocationReceipt : Invocation → desc.prepared.Receipt
  | .Returned endpoint | .Refused endpoint => endpoint.receipt
  | .Faulted receipt => receipt

def tailReceipt {E : Type} : core.result.Result Invocation (desc.prepared.PrepareError E) →
    core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)
  | .Ok invocation => .Ok (invocationReceipt invocation)
  | .Err error => .Err error

def TailTag {E : Type} : core.result.Result Invocation (desc.prepared.PrepareError E) → Prop
  | .Err _ => True
  | .Ok (.Returned endpoint) => endpoint.receipt.outcome.tag = .Ok
  | .Ok (.Refused endpoint) => endpoint.receipt.outcome.tag = .Refusal
  | .Ok (.Faulted receipt) => receipt.outcome.tag = .Fault

/-- The successful producer's request obligations overlap every tail attempt. -/
inductive DispatchProfile {E : Type} : State E → List Attempt → Prop
  | notStarted (error owner log) (profile : InvocationProfile (.Err error) log) :
      DispatchProfile (.NotStarted error owner) log
  | refused (endpoint log) (tag : endpoint.receipt.outcome.tag = .Refusal)
      (profile : InvocationProfile (E := E) (.Ok endpoint.receipt) log) :
      DispatchProfile (.Refused endpoint) log
  | faulted (receipt log) (tag : receipt.outcome.tag = .Fault)
      (profile : InvocationProfile (E := E) (.Ok receipt) log) :
      DispatchProfile (.Faulted receipt) log
  | continued (first tail firstLog tailLog)
      (firstTag : first.receipt.outcome.tag = .Ok) (tailTag : TailTag tail)
      (producer : InvocationProfile (E := E) (.Ok first.receipt) firstLog)
      (consumer : InvocationProfile (tailReceipt tail) tailLog) :
      DispatchProfile (.Continued first tail) (firstLog ++ tailLog)

theorem DispatchProfile.length_le {E : Type} {state : State E} {log}
    (profile : DispatchProfile state log) : log.length ≤ 12 := by
  cases profile with
  | notStarted _ _ _ profile | refused _ _ _ profile | faulted _ _ _ profile =>
    have := profile.length_le
    omega
  | continued _ _ firstLog tailLog _ _ producer consumer =>
    have := producer.length_le
    have := consumer.length_le
    simp only [List.length_append]
    omega

def requestBound {E : Type} : State E → Nat
  | .NotStarted .. | .Refused .. => 6
  | .Faulted .. => 3
  | .Continued _ (.Ok (.Faulted _)) => 9
  | .Continued .. => 12

theorem DispatchProfile.outcome_bound {E : Type} {state : State E} {log}
    (profile : DispatchProfile state log) : log.length ≤ requestBound state := by
  cases profile with
  | notStarted _ _ _ profile | refused _ _ _ profile => exact profile.length_le
  | faulted receipt log tag profile =>
    have length := profile.receipt_length receipt
    simpa [requestBound, tag, Desc.Prepared.Schedule.faulted] using Nat.le_of_eq length
  | continued first tail firstLog tailLog firstTag tailTag producer consumer =>
    have firstLength := producer.receipt_length first.receipt
    have tailLength := consumer.length_le
    simp only [firstTag, Desc.Prepared.Schedule.faulted, Bool.false_eq_true, ↓reduceIte] at firstLength
    cases tail with
    | Err error => simp only [requestBound, List.length_append]; omega
    | Ok invocation =>
      cases invocation with
      | Returned endpoint | Refused endpoint =>
        simp only [requestBound, List.length_append]; omega
      | Faulted receipt =>
        have length := consumer.receipt_length receipt
        simp only [TailTag] at tailTag
        simp only [tailTag, Desc.Prepared.Schedule.faulted, ↓reduceIte] at length
        simp only [requestBound, List.length_append]
        omega

theorem DispatchProfile.continued_requests {E : Type} {first : Endpoint}
    {tail : core.result.Result Invocation (desc.prepared.PrepareError E)} {log}
    (profile : DispatchProfile (.Continued first tail) log) :
    ∃ firstLog tailLog, log = firstLog ++ tailLog ∧ firstLog.length = 6 ∧
      InvocationProfile (E := E) (.Ok first.receipt) firstLog ∧
      InvocationProfile (tailReceipt tail) tailLog ∧
      successfulRequests log = successfulRequests firstLog ++ successfulRequests tailLog := by
  cases profile with
  | continued first tail firstLog tailLog firstTag tailTag producer consumer =>
    refine ⟨firstLog, tailLog, rfl, ?_, producer, consumer, successfulRequests_append _ _⟩
    simpa [firstTag, Desc.Prepared.Schedule.faulted] using producer.receipt_length first.receipt

theorem run_profile {R E : Type} (reserve : desc.prepared.Reservation R E)
    (log : R → List Attempt) (tracks : Tracks reserve log) (prepared : vave.continuation.Prepared)
    (store after : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (execution : Execution E)
    (call : run (factory reserve) prepared store owner limits storage = ok (execution, after, next)) :
    ∃ added, log next = log storage ++ added ∧ DispatchProfile execution.state added := by
  unfold run at call
  obtain ⟨⟨state, afterRun, last⟩, ran, returned⟩ := (bind_ok _ _ _).mp call
  cases returned
  unfold run_state at ran
  obtain ⟨⟨first, provider, middle⟩, firstCall, ran⟩ := (bind_ok _ _ _).mp ran
  obtain ⟨firstLog, firstTrace, firstProfile⟩ :=
    factory_profile reserve log tracks _ _ _ _ _ _ _ first firstCall
  simp only [uncurry] at ran
  cases first with
  | Err error =>
    cases ran
    exact ⟨firstLog, firstTrace, .notStarted error owner firstLog firstProfile⟩
  | Ok receipt =>
    simp only [classify, desc.prepared.Receipt.impl.outcome, bind_tc_ok] at ran
    cases tag : receipt.outcome.tag with
    | Refusal =>
      simp! only [tag, bind_tc_ok] at ran
      cases ran
      exact ⟨firstLog, firstTrace, .refused ⟨receipt⟩ firstLog tag firstProfile⟩
    | Fault =>
      simp! only [tag, bind_tc_ok] at ran
      cases ran
      exact ⟨firstLog, firstTrace, .faulted receipt firstLog tag firstProfile⟩
    | Ok =>
      simp! only [tag, bind_tc_ok] at ran
      obtain ⟨bit, _, ran⟩ := (bind_ok _ _ _).mp ran
      obtain ⟨selected, _, ran⟩ := (bind_ok _ _ _).mp ran
      obtain ⟨program, _, ran⟩ := (bind_ok _ _ _).mp ran
      obtain ⟨handle, _, ran⟩ := (bind_ok _ _ _).mp ran
      obtain ⟨⟨tail, lastProvider, lastStore⟩, tailCall, ran⟩ := (bind_ok _ _ _).mp ran
      obtain ⟨tailLog, tailTrace, tailProfile⟩ :=
        factory_profile reserve log tracks _ _ _ _ _ _ _ tail tailCall
      simp only [uncurry] at ran
      cases tail with
      | Err error =>
        cases ran
        exact ⟨firstLog ++ tailLog, by simpa [firstTrace, List.append_assoc] using tailTrace,
          .continued ⟨receipt⟩ (.Err error) firstLog tailLog tag trivial firstProfile tailProfile⟩
      | Ok lastReceipt =>
        cases lastTag : lastReceipt.outcome.tag <;> simp! only [lastTag, bind_tc_ok] at ran <;> cases ran
        all_goals
          refine ⟨firstLog ++ tailLog, ?_, .continued ⟨receipt⟩ _ firstLog tailLog tag lastTag
            firstProfile tailProfile⟩
          simpa [firstTrace, List.append_assoc] using tailTrace

/-- Source interpretation and request accounting refer to one actual returning execution. -/
theorem prepared_run_contract {R E : Type} (reserve : desc.prepared.Reservation R E)
    (log : R → List Attempt) (tracks : Tracks reserve log)
    (law : Desc.Prepared.ReservationContents reserve) (source : owned.continuation.Captured)
    (checked : Continuation.Checked source) (bit : Bool)
    (before after : desc.Store) (origin : Claim) (frame : List Claim)
    (ready : Continuation.Ready checked bit before origin frame)
    (prepared : vave.continuation.Prepared) (limits : desc.prepared.Limits)
    (initial final : R) (execution : Execution E)
    (constructed : vave.continuation.Prepared.new source = ok prepared)
    (executed : run (factory reserve) prepared before origin.handle limits initial =
      ok (execution, after, final)) :
    ∃ cut added, AtCut origin.handle execution cut ∧
      ContinuationCuts.Reached checked bit before origin frame cut after ∧
      ContinuationCuts.Exports after origin frame (cut.current origin) ∧
      after.trace.val = before.trace.val ++ cut.events ∧
      log final = log initial ++ added ∧ DispatchProfile execution.state added ∧
      added.length ≤ requestBound execution.state := by
  obtain ⟨cut, aligned, reached, exports, trace⟩ := Protected.prepared_run_contract reserve law source
    checked bit before after origin frame ready prepared limits initial final execution constructed executed
  obtain ⟨added, recorded, profile⟩ := run_profile reserve log tracks prepared before after origin.handle
    limits initial final execution executed
  exact ⟨cut, added, aligned, reached, exports, trace, recorded, profile, profile.outcome_bound⟩

end Desc.Vave.Protected.Schedule

/-- info: 'Desc.Vave.Protected.Schedule.OutcomeHandoff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.OutcomeHandoff

/-- info: 'Desc.Vave.Protected.Schedule.InvocationProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.InvocationProfile

/-- info: 'Desc.Vave.Protected.Schedule.InvocationProfile.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.InvocationProfile.length_le

/-- info: 'Desc.Vave.Protected.Schedule.InvocationProfile.receipt_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.InvocationProfile.receipt_length

/-- info: 'Desc.Vave.Protected.Schedule.commit_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.commit_outcome

/-- info: 'Desc.Vave.Protected.Schedule.factory_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.factory_profile

/-- info: 'Desc.Vave.Protected.Schedule.invocationReceipt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.invocationReceipt

/-- info: 'Desc.Vave.Protected.Schedule.tailReceipt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.tailReceipt

/-- info: 'Desc.Vave.Protected.Schedule.TailTag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.TailTag

/-- info: 'Desc.Vave.Protected.Schedule.DispatchProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.DispatchProfile

/-- info: 'Desc.Vave.Protected.Schedule.DispatchProfile.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.DispatchProfile.length_le

/-- info: 'Desc.Vave.Protected.Schedule.requestBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.requestBound

/-- info: 'Desc.Vave.Protected.Schedule.DispatchProfile.outcome_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.DispatchProfile.outcome_bound

/-- info: 'Desc.Vave.Protected.Schedule.DispatchProfile.continued_requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.DispatchProfile.continued_requests

/-- info: 'Desc.Vave.Protected.Schedule.run_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.run_profile

/-- info: 'Desc.Vave.Protected.Schedule.prepared_run_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Schedule.prepared_run_contract
