import Minerva.Verification.ReceiptIndexedResume
import Minerva.Verification.VavTelescopeSymbolicCostNative

/-! A pure forecast for the pending Vav copy at an issued native receipt cut.
Its protection claim uses the same host premises as the resume wrapper. The host
registers one custodian per protected occurrence across all cuts and policies,
supplies the authoritative serial state, publishes the successor before native
dispatch, and prevents rollback. The receipt records the historical owner. -/

namespace Minerva.Verification.ReceiptIndexedForecast

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Vav.TelescopeSubstitution
open Vave.ReceiptIndexedBind (Observes)
open VavTelescopeComposeChargeContract (Substitution outputCost)
open VavTelescopeIteration (ContextualError)
open VavTelescopeCommittedPrefix (Operation step step_refusal_iff step_success_iff)
open VavTelescopeSymbolicCost (Observation predict)
open VavTelescopeSymbolicCostNative (MatchesOutcome orderedCharges single_operation_predicts)
open ReceiptIndexedResume
open scoped VavTelescopeComposeChargeContract

variable {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
variable {recipe : List Bool → Recipe}

/-- The candidate composes the current map with the pending recipe selected
by the actual issued record. Its ordered charges are derived from that proof. -/
structure CopyPlan (c : Cut invoker recipe) where
  candidate : Substitution
  source : candidate.source = c.current.source
  target : candidate.target = (recipe c.origin.fields).duplicate.generator.target
  composed : Model.Composes (recipe c.origin.fields).duplicate.generator.terms c.current.terms candidate.terms

variable {c : Cut invoker recipe} {policy : Cut invoker recipe → Nat → Nat → Prop}

def CopyPlan.operation (plan : CopyPlan c) : VavTelescopeSymbolicCost.Operation Operation Substitution :=
  let pending := (recipe c.origin.fields).duplicate
  ⟨pending, plan.candidate, orderedCharges pending.generator c.current plan.candidate plan.composed⟩

/-- The forecast label, observed fields and held program refer to the same cut. -/
theorem CopyPlan.receipt_contact (plan : CopyPlan c) :
    c.origin.first.owner = some c.origin.paused.attempted ∧
      Journal.receipt c.origin.paused.journal 0#usize = ok (some c.origin.first) ∧
      Residual.record_for_tail c.origin.paused 0#usize = ok (some c.origin.record) ∧
      Observes c.origin.record c.origin.first c.origin.fields ∧
      Residual.pending c.origin.paused = ok c.origin.pending ∧
      plan.operation.label = (recipe c.origin.fields).duplicate :=
  ⟨c.origin.owner_and_receipt.1, c.origin.owner_and_receipt.2, c.origin.read, c.origin.observed,
    c.origin.holds, rfl⟩

/-- The held ledger funds this grant at its exact generation. -/
def Eligible (owner : Custody c policy) (grant : Grant c policy) : Prop :=
  ∃ ledger : Ledger c policy, owner.current = some ⟨c, rfl, ledger⟩ ∧
    ledger.generation = grant.generation ∧ ledger.balance.val + grant.credit = grant.available.val

/-- Query only the pending copy at the funded operation-entry balance.
The current map already includes the committed introduction. -/
def forecast (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy) :
    Option (Observation Operation Substitution) :=
  match owner.current with
  | none => none
  | some pending =>
    if pending.ledger.generation = grant.generation ∧
        pending.ledger.balance.val + grant.credit = grant.available.val then
      some (predict [plan.operation] c.current grant.available.val)
    else none

theorem forecast_eq_some_iff (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy)
    (observation : Observation Operation Substitution) :
    forecast plan owner grant = some observation ↔
      Eligible owner grant ∧ observation = predict [plan.operation] c.current grant.available.val := by
  constructor
  · intro accepted
    cases held : owner.current with
    | none => simp [forecast, held] at accepted
    | some packet =>
      obtain ⟨_, rfl, ledger⟩ := packet
      simp only [forecast, held] at accepted
      split at accepted
      · rename_i valid
        exact ⟨⟨ledger, held, valid⟩, (Option.some.inj accepted).symm⟩
      · simp at accepted
  · rintro ⟨⟨ledger, held, valid⟩, rfl⟩
    simp only [forecast, held, if_pos valid]

theorem forecast_eq_none_iff (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy) :
    forecast plan owner grant = none ↔ ¬ Eligible owner grant := by
  constructor
  · intro rejected eligible
    have accepted := (forecast_eq_some_iff plan owner grant _).mpr ⟨eligible, rfl⟩
    simp [rejected] at accepted
  · intro ineligible
    cases observed : forecast plan owner grant with
    | none => rfl
    | some observation =>
      exact False.elim (ineligible ((forecast_eq_some_iff plan owner grant observation).mp observed).1)

/-- A funded grant reaches a refusal precisely in that field's half-open interval. -/
theorem forecast_refusal_at_iff (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy)
    (field : Nat) (inside : field < plan.operation.charges.length) :
    let op := plan.operation
    let cap := grant.available.val
    let spentBefore := (op.charges.take field).sum
    let demand := op.charges[field]
    forecast plan owner grant =
      some ⟨[], .refused op.label field demand (cap - spentBefore) c.current cap⟩ ↔
        Eligible owner grant ∧ spentBefore ≤ cap ∧ cap < spentBefore + demand := by
  dsimp only
  rw [forecast_eq_some_iff]
  apply and_congr_right
  intro _
  rw [eq_comm]
  simpa only [List.nil_append, VavTelescopeSymbolicCost.routeCost, Nat.zero_add, Nat.sub_zero,
    VavTelescopeSymbolicCost.commitTrace, VavTelescopeSymbolicCost.finalMap] using
    VavTelescopeSymbolicCost.predict_refusal_at_iff [] plan.operation [] c.current grant.available.val field inside

/-- The complete forecast starts at the total cost of this pending copy. -/
theorem forecast_complete_iff (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy) :
    let op := plan.operation
    let cap := grant.available.val
    let cost := op.charges.sum
    let remaining := cap - cost
    forecast plan owner grant =
      some ⟨[⟨op.label, op.candidate, cost, remaining⟩], .complete op.candidate remaining⟩ ↔
        Eligible owner grant ∧ cost ≤ cap := by
  dsimp only
  rw [forecast_eq_some_iff]
  apply and_congr_right
  intro _
  rw [eq_comm]
  simpa only [VavTelescopeSymbolicCost.routeCost, Nat.add_zero,
    VavTelescopeSymbolicCost.commitTrace, VavTelescopeSymbolicCost.finalMap] using
    VavTelescopeSymbolicCost.predict_complete_iff [plan.operation] c.current grant.available.val

/-- Exact generated adequacy for the pending copy at its operation entry. -/
theorem CopyPlan.predicts (plan : CopyPlan c) (allowance : Usize) :
    MatchesOutcome (step plan.operation.label ⟨c.current, allowance⟩)
      (predict [plan.operation] c.current allowance.val).outcome :=
  single_operation_predicts plan.operation.label ⟨c.current, allowance⟩ plan.candidate
    c.pendingTyped c.currentTyped c.matchingContext plan.source plan.target plan.composed

variable (release : Nat → List Bool → Substitution → desc.prepared.Limits)

/-- An ineligible grant leaves the owner intact and returns immediate rejection. -/
theorem forecast_rejected_iff (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy) :
    forecast plan owner grant = none ↔
      prepare c release owner grant = ok (owner, .rejected) ∧
      attempt c release owner grant = ok (owner, ok .rejected) := by
  rw [forecast_eq_none_iff]
  constructor
  · intro ineligible
    have prepared := (prepare_rejected_iff c release owner grant).mpr ineligible
    refine ⟨prepared, ?_⟩
    simp only [attempt, prepared, bind_tc_ok]
    rfl
  · intro rejected
    exact (prepare_rejected_iff c release owner grant).mp rejected.1

/-- The first unaffordable field has the same demand, prefix forecast, retained
map and entry balance as the generated refusal. The owner renews the ledger and
rejects replay of the same grant. -/
theorem forecast_refused (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy)
    {observation : Observation Operation Substitution} {occurrence : Operation}
    {field demand fieldBalance : Nat} {retained : Substitution} {entry : Nat}
    (forecasted : forecast plan owner grant = some observation)
    (refused : observation.outcome = .refused occurrence field demand fieldBalance retained entry) :
    occurrence = plan.operation.label ∧ retained = c.current ∧ entry = grant.available.val ∧
      observation.commits = [] ∧
      ∃ (next : Custody c policy) (nextLedger : Ledger c policy) (nativeField nativeDemand nativeForecast : Usize),
        let error : ContextualError := .Composition occurrence.position occurrence.arrow
          (.Entries nativeField nativeDemand nativeForecast)
        nativeField.val = field ∧ nativeDemand.val = demand ∧ nativeForecast.val = fieldBalance ∧
          next.current = some ⟨c, rfl, nextLedger⟩ ∧
          nextLedger.generation = grant.generation + 1 ∧ nextLedger.balance = grant.available ∧
          prepare c release owner grant = ok (next, .refused retained error) ∧
          attempt c release owner grant = ok (next, ok (.refused retained error)) ∧
          attempt c release next grant = ok (next, ok .rejected) := by
  obtain ⟨⟨ledger, held, current, funded⟩, rfl⟩ := (forecast_eq_some_iff plan owner grant _).mp forecasted
  have noCommits : (predict [plan.operation] c.current grant.available.val).commits = [] := by
    rw [VavTelescopeSymbolicCost.predict_eq_scan] at refused ⊢
    cases checked : VavTelescopeSymbolicCost.scanFields plan.operation.charges 0 grant.available.val with
    | paid remaining =>
      simp [VavTelescopeSymbolicCost.scan, checked, Observation.prepend] at refused
    | refused field demand remaining => simp [VavTelescopeSymbolicCost.scan, checked]
  have contact := plan.predicts grant.available
  rw [refused] at contact
  obtain ⟨_, balance, nativeField, nativeDemand, nativeForecast, entryValue,
    fieldValue, demandValue, forecastValue, actual⟩ := contact
  obtain ⟨pending, startBalance, returned⟩ := (step_refusal_iff _ _ _).mp actual
  let error : ContextualError := .Composition occurrence.position occurrence.arrow
    (.Entries nativeField nativeDemand nativeForecast)
  obtain ⟨same, next, nextHeld, prepared, replay⟩ :=
    retry_refused c release owner ledger held grant current funded retained error returned
  have preparedRetained : prepare c release owner grant = ok (next, .refused retained error) := by
    simpa only [same] using prepared
  refine ⟨pending, same, entryValue.symm.trans (congrArg UScalar.val startBalance), noCommits, next, _,
    nativeField, nativeDemand, nativeForecast, fieldValue, demandValue, forecastValue, nextHeld,
    rfl, rfl, preparedRetained, ?_, ?_⟩
  · simp only [attempt, preparedRetained, bind_tc_ok]
    rfl
  · simp only [attempt, replay, bind_tc_ok]
    rfl

/-- A complete forecast predicts the exact candidate and remainder.
Preparation publishes them with spent custody before the generated residual call.
The exact result retains native progress, store and provider, or propagates an
outer error or divergence. -/
theorem forecast_complete (plan : CopyPlan c) (owner : Custody c policy) (grant : Grant c policy)
    {observation : Observation Operation Substitution} {output : Substitution} {remaining : Nat}
    (forecasted : forecast plan owner grant = some observation)
    (completed : observation.outcome = .complete output remaining) :
    output = plan.candidate ∧
      observation.commits = [⟨plan.operation.label, output, grant.available.val - remaining, remaining⟩] ∧
      ∃ nativeBalance : Usize,
        let limits := release grant.generation c.origin.fields output
        nativeBalance.val = remaining ∧ Model.Admitted output ∧
          outputCost output + nativeBalance.val = grant.available.val ∧
          prepare c release owner grant = ok (Custody.spent c policy, .dispatch output nativeBalance limits) ∧
          attempt c release owner grant = ok (Custody.spent c policy,
            match Residual.resume_with invoker c.origin.paused c.origin.middle limits c.origin.provider with
            | .ok (progress, store, provider) => .ok (.native output nativeBalance progress store provider)
            | .fail error => .fail error
            | .div => .div) := by
  obtain ⟨⟨ledger, held, current, funded⟩, rfl⟩ := (forecast_eq_some_iff plan owner grant _).mp forecasted
  have committed :
      output = plan.candidate ∧
        (predict [plan.operation] c.current grant.available.val).commits =
          [⟨plan.operation.label, output, grant.available.val - remaining, remaining⟩] := by
    rw [VavTelescopeSymbolicCost.predict_eq_scan] at completed ⊢
    cases checked : VavTelescopeSymbolicCost.scanFields plan.operation.charges 0 grant.available.val with
    | paid rest =>
      simp only [VavTelescopeSymbolicCost.scan, checked, Observation.prepend,
        VavTelescopeSymbolicCost.Outcome.complete.injEq] at completed
      obtain ⟨rfl, rfl⟩ := completed
      exact ⟨rfl, by simp only [VavTelescopeSymbolicCost.scan, checked, Observation.prepend]⟩
    | refused field demand rest => simp [VavTelescopeSymbolicCost.scan, checked] at completed
  have contact := plan.predicts grant.available
  rw [completed] at contact
  obtain ⟨_, nativeBalance, balanceValue, actual⟩ := contact
  have charged := (step_success_iff _ _ _).mp actual
  obtain ⟨published, _, _, typed, accounted⟩ :=
    prepare_dispatch c release owner ledger held grant current funded output nativeBalance charged
  refine ⟨committed.1, committed.2, nativeBalance, balanceValue, typed, accounted.trans funded, published, ?_⟩
  rw [dispatched_attempt c release published]
  cases Residual.resume_with invoker c.origin.paused c.origin.middle
    (release grant.generation c.origin.fields output) c.origin.provider <;> rfl

end Minerva.Verification.ReceiptIndexedForecast

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.CopyPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.CopyPlan

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.CopyPlan.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.CopyPlan.operation

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.CopyPlan.receipt_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.CopyPlan.receipt_contact

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.Eligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.Eligible

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_eq_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_eq_some_iff

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_eq_none_iff

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_refusal_at_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_refusal_at_iff

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_complete_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_complete_iff

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.CopyPlan.predicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.CopyPlan.predicts

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_rejected_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_rejected_iff

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_refused

/-- info: 'Minerva.Verification.ReceiptIndexedForecast.forecast_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedForecast.forecast_complete
