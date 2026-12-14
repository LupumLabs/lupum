import Minerva.Verification.ReceiptIndexedForecast
import Minerva.Verification.ReceiptRetryHidingExamples

/-! Forecast the context copy at the native cap-five cut, then follow its actual owner and replies. -/

namespace Minerva.Verification.ReceiptIndexedForecast.Examples

open Aeneas Aeneas.Std Result affectio vav_core vave.continuation.sequence
open Vav.TelescopeSubstitution
open Minerva.Verification.ReceiptIndexedResume
open Minerva.Verification.ReceiptIndexedResume.Examples (copyRecipe copyLimits)
open Minerva.Verification.ReceiptRetryHiding.Examples
  (CopyCase oldGrant permits refillWorld denial attemptLimits outer_worker_rows)
open Minerva.Verification.VavTelescopeComposeChargeContract (Substitution outputCost)
open Minerva.Verification.VavTelescopeCommittedPrefixExamples (completed duplicateOp duplicate_composes vector2)
open Minerva.Verification.VavTelescopeSymbolicCost (Observation)
open Minerva.Verification.VavTelescopeSymbolicCostNative (orderedCharges orderedCharges_eq)
open Minerva.Verification.Vave.ReceiptIndexedBind.Examples (invoker large small operand)

variable {bit useLast : Bool}

/-- The recipe duplicates the vector introduced from the actual receipt. -/
def copyPlan (f : CopyCase bit useLast) : CopyPlan f.cut where
  candidate := completed bit (!bit)
  source := by rw [f.map]; rfl
  target := rfl
  composed := by rw [f.map]; exact duplicate_composes bit (!bit)

private theorem plan_charges (f : CopyCase bit useLast) :
    (copyPlan f).operation.charges = [0, 2, 2] := by
  change orderedCharges _ _ (completed bit (!bit)) (copyPlan f).composed = _
  rw [orderedCharges_eq]
  rfl

private def paidCopy (bit : Bool) : Observation VavTelescopeCommittedPrefix.Operation Substitution :=
  ⟨[⟨duplicateOp, completed bit (!bit), 4, 0⟩], .complete (completed bit (!bit)) 0⟩

private abbrev start (f : CopyCase bit useLast) := Custody.initial f.cut (permits f.cut)
private abbrev spent (f : CopyCase bit useLast) := Custody.spent f.cut (permits f.cut)

private theorem initially_eligible (f : CopyCase bit useLast) (grant : Grant f.cut (permits f.cut))
    (generation : grant.generation = 0) (funded : 3 + grant.credit = grant.available.val) :
    Eligible (start f) grant := by
  refine ⟨Ledger.initial _ _, rfl, generation.symm, ?_⟩
  change f.cut.balance.val + grant.credit = _
  rw [f.balance]
  exact funded

private theorem refused_forecast (f : CopyCase bit useLast) :
    forecast (copyPlan f) (start f) (oldGrant f.cut) = some ⟨[], .refused duplicateOp 2 2 1 f.cut.current 3⟩ := by
  have inside : 2 < (copyPlan f).operation.charges.length := by rw [plan_charges]; decide
  have prediction := (forecast_refusal_at_iff (copyPlan f) (start f) (oldGrant f.cut) 2 inside).mpr
  simp only [plan_charges] at prediction
  exact prediction ⟨initially_eligible f _ rfl rfl, by change 2 ≤ 3; decide, by change 3 < 4; decide⟩

private theorem paid_forecast (f : CopyCase bit useLast) {owner : Custody f.cut (permits f.cut)}
    {grant : Grant f.cut (permits f.cut)} (eligible : Eligible owner grant) (balance : grant.available.val = 4) :
    forecast (copyPlan f) owner grant = some (paidCopy bit) := by
  have prediction := (forecast_complete_iff (copyPlan f) owner grant).mpr
  simp only [plan_charges, balance] at prediction
  exact prediction ⟨eligible, by decide⟩

private theorem released_at_one (f : CopyCase bit useLast) :
    attemptLimits 1 f.cut.origin.fields (completed bit (!bit)) = large := by
  rw [f.fields]
  simp [attemptLimits, copyLimits, completed, vector2]

private theorem paid_attempt (f : CopyCase bit useLast)
    {owner : Custody f.cut (permits f.cut)} {grant : Grant f.cut (permits f.cut)}
    {limits : desc.prepared.Limits} {progress : Progress Unit} {after : desc.Store}
    (forecasted : forecast (copyPlan f) owner grant = some (paidCopy bit))
    (selected : attemptLimits grant.generation f.cut.origin.fields (completed bit (!bit)) = limits)
    (resumed : Residual.resume_with invoker f.replay.paused f.replay.middle limits () = ok (progress, after, ())) :
    prepare f.cut attemptLimits owner grant = ok (spent f, .dispatch (completed bit (!bit)) 0#usize limits) ∧
    attempt f.cut attemptLimits owner grant =
      ok (spent f, ok (.native (completed bit (!bit)) 0#usize progress after ())) ∧
    outputCost (completed bit (!bit)) + (0#usize).val = grant.available.val := by
  obtain ⟨_, _, remaining, remainingValue, _, debit, prepared, attempted⟩ :=
    forecast_complete attemptLimits (copyPlan f) owner grant forecasted
      (rfl : (paidCopy bit).outcome = .complete (completed bit (!bit)) 0)
  have zero : remaining = 0#usize := UScalar.eq_of_val_eq remainingValue
  subst remaining
  rw [selected] at prepared attempted
  rw [f.paused, f.middle, resumed] at attempted
  exact ⟨prepared, attempted, debit⟩

/-- Balance three refuses field two with demand two and one entry left in the
preflight. The returned generation accepts the refill and charges four once. -/
theorem cap_five_refusal_and_refill (f : CopyCase bit useLast) :
    let old := oldGrant f.cut
    let refill := (refillWorld f.cut).left .refill
    f.cut.initialBalance = 5#usize ∧ f.cut.origin.fields = [bit, !bit] ∧
    Journal.receipt f.cut.origin.paused.journal 0#usize = ok (some f.cut.origin.first) ∧
    forecast (copyPlan f) (start f) old = some ⟨[], .refused duplicateOp 2 2 1 f.cut.current 3⟩ ∧
    ∃ (renewed : Custody f.cut (permits f.cut)) (ledger : Ledger f.cut (permits f.cut)),
      renewed.current = some ⟨f.cut, rfl, ledger⟩ ∧ ledger.generation = 1 ∧ ledger.balance = 3#usize ∧
      attempt f.cut attemptLimits (start f) old = ok (renewed, ok (.refused f.cut.current denial)) ∧
      forecast (copyPlan f) renewed old = none ∧
      attempt f.cut attemptLimits renewed old = ok (renewed, ok .rejected) ∧
      forecast (copyPlan f) renewed refill = some (paidCopy bit) ∧
      (start f).run attemptLimits [old, old, refill, refill] =
        ok (spent f, [.refused f.cut.current denial, .rejected, .dispatch (completed bit (!bit)) 0#usize large, .rejected]) ∧
      outputCost (completed bit (!bit)) = 4 ∧
      attempt f.cut attemptLimits renewed refill =
        ok (spent f, ok (.native (completed bit (!bit)) 0#usize (.Stopped f.replay.execution) f.replay.after ())) := by
  let old := oldGrant f.cut
  let refill := (refillWorld f.cut).left .refill
  have refused := refused_forecast f
  obtain ⟨_, _, _, _, renewed, ledger, field, demand, fieldBalance, fieldValue, demandValue, balanceValue,
    held, generation, balance, prepared, attempted, staleAttempt⟩ :=
    forecast_refused attemptLimits (copyPlan f) (start f) old refused rfl
  have fieldTwo : field = 2#usize := UScalar.eq_of_val_eq fieldValue
  have demandTwo : demand = 2#usize := UScalar.eq_of_val_eq demandValue
  have fieldOne : fieldBalance = 1#usize := UScalar.eq_of_val_eq balanceValue
  rw [fieldTwo, demandTwo, fieldOne] at prepared attempted
  have stale := stale_grant f.cut attemptLimits renewed ledger held old
    (by rw [generation]; exact Nat.lt_succ_self old.generation)
  have staleForecast := (forecast_rejected_iff attemptLimits (copyPlan f) renewed old).mpr ⟨stale, staleAttempt⟩
  have paid : forecast (copyPlan f) renewed refill = some (paidCopy bit) :=
    paid_forecast f ⟨ledger, held, generation, by rw [balance]; rfl⟩ rfl
  obtain ⟨published, completed, debit⟩ := paid_attempt f paid (released_at_one f) f.replay.resumeRun.emitted
  have scheduled := no_replay_after_dispatch f.cut attemptLimits refill published [refill]
  exact ⟨f.cap, f.fields, (copyPlan f).receipt_contact.2.1, refused, renewed, ledger, held, generation,
    balance, attempted, staleForecast, staleAttempt, paid,
    Custody.cons_return prepared (Custody.cons_return stale scheduled), debit, completed⟩

/-- The residual, store and provider packed by a returning native pause. -/
def returnedPause {I E : Type} {invoke : vave.continuation.protected.Invoker I E}
    {recipe : List Bool → Recipe} {c : Cut invoke recipe} {p : Cut invoke recipe → Nat → Nat → Prop}
    (reply : Result (Custody c p × Result (Reply I E))) : Option (Residual × desc.Store × I) :=
  match reply with
  | .ok (_, .ok (.native _ _ (.Paused _ residual) store provider)) => some (residual, store, provider)
  | _ => none

/-- Generation-sensitive release gives a pause or completion for the same paid
forecast. The pause's returned inputs drive the exact second append. -/
theorem affordable_forecast_and_returned_pause (f : CopyCase bit useLast) :
    let fresh := (refillWorld f.cut).right .refill
    let refill := (refillWorld f.cut).left .refill
    let direct := attempt f.cut attemptLimits (start f) fresh
    let returned := returnedPause direct
    ∃ renewed,
      attempt f.cut attemptLimits (start f) (oldGrant f.cut) = ok (renewed, ok (.refused f.cut.current denial)) ∧
      forecast (copyPlan f) (start f) fresh = some (paidCopy bit) ∧
      forecast (copyPlan f) renewed refill = some (paidCopy bit) ∧
      direct = ok (spent f, ok (.native (completed bit (!bit)) 0#usize
        (.Paused .PrefixLimit f.replay.paused) f.replay.middle ())) ∧
      attempt f.cut attemptLimits renewed refill =
        ok (spent f, ok (.native (completed bit (!bit)) 0#usize (.Stopped f.replay.execution) f.replay.after ())) ∧
      returned.map (fun (r, store, provider) => Residual.resume_with invoker r store large provider) =
        some (ok (.Stopped f.replay.execution, f.replay.after, ())) ∧
      (∃ other, returned.map (fun (r, _, provider) => Residual.resume_with invoker r other large provider) =
        some (ok (.Paused (.Refused .Foreign) f.replay.paused, other, ()))) ∧
      (∀ grant : Grant f.cut (permits f.cut),
        attempt f.cut attemptLimits (spent f) grant = ok (spent f, ok .rejected)) ∧
      f.replay.execution.stop = .Completed ∧
      Journal.receipt f.replay.execution.journal 0#usize = ok (some f.cut.origin.first) ∧
      Journal.receipt f.replay.execution.journal 1#usize = ok (some f.replay.second) ∧
      Execution.record_for_tail f.replay.execution 0#usize = ok (some f.cut.origin.record) ∧
      f.replay.after.trace.val = [.Write 0#usize bit, .Write 0#usize (operand false bit useLast)] := by
  let fresh := (refillWorld f.cut).right .refill
  obtain ⟨_, _, _, _, renewed, _, _, _, _, refused, _, _, paid, _, _, completed⟩ := cap_five_refusal_and_refill f
  have directForecast : forecast (copyPlan f) (start f) fresh = some (paidCopy bit) :=
    paid_forecast f (initially_eligible f fresh rfl rfl) rfl
  obtain ⟨_, paused, _⟩ := paid_attempt f directForecast (rfl : _ = small) f.replay.denied
  have recordEq : f.cut.origin.record = f.replay.value :=
    Option.some.inj (Result.ok.inj ((f.paused ▸ f.cut.origin.read).symm.trans f.replay.read))
  refine ⟨renewed, refused, directForecast, paid, paused, completed, ?_, ?_, fun _ => rfl, f.replay.complete,
    f.first ▸ f.replay.order.1, f.replay.order.2, recordEq ▸ f.replay.readAfter, f.replay.writes.2⟩
  · rw [paused]
    exact congrArg some f.replay.resumeRun.emitted
  · obtain ⟨other, native⟩ : ∃ other, Residual.resume_with invoker f.replay.paused other large () =
      ok (.Paused (.Refused .Foreign) f.replay.paused, other, ()) := ⟨_, f.replay.foreign⟩
    rw [paused]
    exact ⟨other, congrArg some native⟩

/-- The affordable copy can publish before a native error or divergence. Neither
outer result carries a returned pause. -/
theorem outer_worker_returns_no_pause (diverges : Bool) :
    ∃ (i : vave.continuation.protected.Invoker Unit Unit) (c : Cut i copyRecipe)
      (p : Cut i copyRecipe → Nat → Nat → Prop) (s : Custody c p) (grant : Grant c p)
      (plan : CopyPlan c) (seen : Observation VavTelescopeCommittedPrefix.Operation Substitution),
      forecast plan s grant = some seen ∧
      seen.outcome = .complete (completed true false) 0 ∧
      seen.commits = [⟨plan.operation.label, completed true false, 4, 0⟩] ∧
      prepare c copyLimits s grant = ok (Custody.spent c p, .dispatch (completed true false) 0#usize large) ∧
      attempt c copyLimits s grant = ok (Custody.spent c p, if diverges then .div else .fail .panic) ∧
      returnedPause (attempt c copyLimits s grant) = none := by
  obtain ⟨i, c, p, s, grant, row, _, _⟩ := outer_worker_rows diverges
  let pending := (copyRecipe c.origin.fields).duplicate.generator
  obtain ⟨terms, _, _, composed, _, _⟩ :=
    composition_spec pending c.current c.pendingTyped c.currentTyped c.matchingContext grant.available
  let plan : CopyPlan c := ⟨⟨c.current.source, pending.target, terms⟩, rfl, rfl, composed⟩
  have published : prepare c copyLimits s grant =
      ok (Custody.spent c p, .dispatch (completed true false) 0#usize large) := row.published
  cases forecasted : forecast plan s grant with
  | none =>
    have rejected := ((forecast_rejected_iff copyLimits plan s grant).mp forecasted).1
    rw [published] at rejected
    cases rejected
  | some seen =>
    cases outcome : seen.outcome with
    | refused occurrence field demand fieldBalance retained entry =>
      obtain ⟨_, _, _, _, _, _, _, _, _, refusal⟩ :=
        forecast_refused copyLimits plan s grant forecasted outcome
      obtain ⟨_, _, _, _, _, _, refused, _⟩ := refusal
      rw [published] at refused
      cases refused
    | complete output remainder =>
      obtain ⟨_, commits, native, nativeValue, _, debit, prepared, _⟩ :=
        forecast_complete copyLimits plan s grant forecasted outcome
      have same := congrArg Prod.snd (Result.ok.inj (prepared.symm.trans published))
      obtain ⟨rfl, rfl, _⟩ := Publication.dispatch.inj same
      subst remainder
      have charged : grant.available.val = 4 := debit.symm
      rw [charged] at commits
      refine ⟨i, c, p, s, grant, plan, seen, forecasted, outcome, commits, published, row.attempted, ?_⟩
      rw [row.attempted]
      cases diverges <;> rfl

end Minerva.Verification.ReceiptIndexedForecast.Examples

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.Examples.copyPlan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.Examples.copyPlan

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.Examples.cap_five_refusal_and_refill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.Examples.cap_five_refusal_and_refill

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.Examples.returnedPause' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.Examples.returnedPause

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.Examples.affordable_forecast_and_returned_pause' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.Examples.affordable_forecast_and_returned_pause

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.Examples.outer_worker_returns_no_pause' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.Examples.outer_worker_returns_no_pause
