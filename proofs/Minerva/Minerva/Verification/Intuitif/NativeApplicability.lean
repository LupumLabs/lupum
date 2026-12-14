import Minerva.Verification.Intuitif.Applicability
import Minerva.Verification.Intuitif.NativeApplicabilityChecks

/-!
Correspondence for the concrete opt-in native route. A settled origin comes
from actual preparation, selection and consuming observation equations. The
current query has a constructor contact and historical classification, never
a newly rebound evaluator judgement. Mutable buffer results are kept explicit.
-/

namespace Minerva.Verification.Intuitif.NativeApplicability

open Aeneas Aeneas.Std Result WP intuitif_capture
open Continuation

def observation (answer : continuation.SettlementOutcome) : continuation.ObservationOutcome :=
  match answer with
  | .Observed settled => .Observed settled.retained settled.receipt settled.history
  | .Refused pending reason => .Refused pending reason

def SettlementFacts (pending : continuation.Pending) (output : Slice Bool)
    (answer : continuation.SettlementOutcome) (updated : Slice Bool) : Prop :=
  ObservationFacts pending output (observation answer) updated

theorem settlement_run (pending : continuation.Pending) (output : Slice Bool) :
    ∃ answer updated, pending_observe_settled pending output = ok (answer, updated) ∧
      SettlementFacts pending output answer updated := by
  obtain ⟨answer, updated, actual, checked⟩ := observe_run pending output
  unfold pending_observe_settled continuation.Pending.observe_settled
  rw [show continuation.Pending.observe pending output = ok (answer, updated) from actual]
  simp only [bind_tc_ok, uncurry]
  cases answer <;> exact ⟨_, _, rfl, checked⟩

theorem settlement_checked (pending : continuation.Pending) (output updated : Slice Bool)
    (answer : continuation.SettlementOutcome)
    (actual : pending_observe_settled pending output = ok (answer, updated)) :
    SettlementFacts pending output answer updated := by
  obtain ⟨returned, after, run, checked⟩ := settlement_run pending output
  cases Result.ok.inj (run.symm.trans actual)
  exact checked

theorem settlement_observation (pending : continuation.Pending) (output updated : Slice Bool)
    (settled : continuation.Settled)
    (actual : pending_observe_settled pending output = ok (.Observed settled, updated)) :
    pending_observe pending output =
      ok (.Observed settled.retained settled.receipt settled.history, updated) := by
  obtain ⟨answer, after, run, checked⟩ := observe_run pending output
  unfold pending_observe_settled continuation.Pending.observe_settled at actual
  rw [show continuation.Pending.observe pending output = ok (answer, after) from run] at actual
  cases answer <;> simp only [bind_tc_ok, uncurry] at actual
  · cases Result.ok.inj actual
    exact run
  · cases Result.ok.inj actual

/-- Finite concrete caller history composed solely from actual consuming roots.
This adds no runtime driver and makes every intermediate scratch result explicit. -/
inductive SelectedTrace : continuation.Prepared → continuation.Pending → Type where
  | selected {prepared scratch pending updated}
      (actual : prepared_step prepared scratch = ok (.Selected pending, updated)) :
      SelectedTrace prepared pending
  | continued {prepared scratch next after pending}
      (actual : prepared_step prepared scratch = ok (.Continue next, after))
      (tail : SelectedTrace next pending) :
      SelectedTrace prepared pending

def TraceFrames {prepared pending} (trace : SelectedTrace prepared pending) : Prop :=
  match trace with
  | .selected (scratch := scratch) (updated := updated) _ =>
      Intuit.Preserves scratch updated 0 prepared.search.catalog.subject.query.formula.nodes.val.length
  | .continued (scratch := scratch) (after := after) _ tail =>
      Intuit.Preserves scratch after 0 prepared.search.catalog.subject.query.formula.nodes.val.length ∧
        TraceFrames tail

theorem selected_trace_checked (prepared : continuation.Prepared) (valid : PreparedValid prepared)
    (pending : continuation.Pending) (trace : SelectedTrace prepared pending) :
    PendingValid pending ∧ pending.retained = prepared.retained ∧
      pending.snapshot = prepared.snapshot ∧ pending.judgement = prepared.judgement ∧
      pending.usage = prepared.usage ∧
      TraceFrames trace := by
  induction trace with
  | selected actual =>
    have checked := probe_checked _ valid _ _ _ actual
    rcases checked with ⟨frame, retained, snapshot, judgement, usage, pendingValid, action, selected, contract⟩
    exact ⟨pendingValid, retained, snapshot, judgement, usage, frame⟩
  | @continued prepared scratch next after pending actual tail induction =>
    have checked := probe_checked _ valid _ _ _ actual
    rcases checked with ⟨frame, retained, snapshot, judgement, usage, first, nextValid, step, charged, decrease⟩
    obtain ⟨pendingValid, pendingOwner, pendingSnapshot, pendingJudgement, pendingUsage, restFrame⟩ :=
      induction nextValid
    exact ⟨pendingValid, pendingOwner.trans retained, pendingSnapshot.trans snapshot,
      pendingJudgement.trans judgement, pendingUsage.trans usage, frame, restFrame⟩

/-- Actual old preparation, all legal selection continuations, and observation.
Raw generated records cannot substitute for this source contact. -/
def SettledValid (settled : continuation.Settled) : Prop :=
  ∃ (value : continuation.Continuation) (snapshot : continuation.Snapshot)
    (closure scratch afterClosure afterScratch : Slice Bool)
    (limits : continuation.RoundLimits) (prepared : continuation.Prepared)
    (pending : continuation.Pending) (output updated : Slice Bool),
    SnapshotValid snapshot ∧
    continuation_prepare value snapshot closure scratch limits =
      ok (.Ready prepared, afterClosure, afterScratch) ∧
    ∃ _trace : SelectedTrace prepared pending,
      pending_observe_settled pending output = ok (.Observed settled, updated)

theorem settled_origin (settled : continuation.Settled) (valid : SettledValid settled) :
    ∃ (pending : continuation.Pending) (closure before after : Slice Bool)
      (limits : intuit.error.Limits) (output updated : Slice Bool),
      PendingValid pending ∧
      EvaluationContact pending.snapshot closure before after limits pending.judgement ∧
      pending_observe pending output =
        ok (.Observed settled.retained settled.receipt settled.history, updated) ∧
      ObservationFacts pending output
        (.Observed settled.retained settled.receipt settled.history) updated ∧
      settled.history.snapshot = pending.snapshot ∧
      settled.history.judgement = pending.judgement ∧
      settled.history.usage = pending.usage ∧
      settled.history.selection = pending.selection ∧
      settled.history.action = pending.action ∧
      settled.history.after = settled.retained.owner.state := by
  obtain ⟨value, snapshot, closure, scratch, afterClosure, afterScratch,
    limits, prepared, pending, output, updated, snapValid, prepare, probe, observed⟩ := valid
  have preparation := prepare_checked value snapshot snapValid closure scratch
    afterClosure afterScratch limits (.Ready prepared) prepare
  have selected := selected_trace_checked prepared preparation.2.2.2.2.1
    pending probe
  have actual := settlement_observation pending output updated settled observed
  have checked := observe_checked pending output updated _ actual
  have history := checked.2.2.2.2.2.2
  refine ⟨pending, afterClosure, scratch, afterScratch, limits.evaluation, output, updated,
    selected.1, ?_, actual, checked, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [selected.2.2.2.1, selected.2.2.1, preparation.2.2.2.1] using
      preparation.2.2.2.2.2.1
  all_goals rw [history]

theorem settled_snapshot (settled : continuation.Settled) :
    ∃ snapshot, intuitif_capture.settled_snapshot settled = ok snapshot ∧ SnapshotValid snapshot ∧
      snapshot.state = settled.retained.owner.state := by
  simpa only [intuitif_capture.settled_snapshot, continuation.Settled.snapshot,
    continuation_snapshot] using
    snapshot_constructed settled.retained

theorem recovery (settled : continuation.Settled)
    (prepared : continuation.ApplicablePrepared) (pending : continuation.ApplicablePending) :
    settled_into_continuation settled =
      ok (settled.retained, settled.history, settled.receipt) ∧
    applicable_prepared_into_settled prepared =
      ok (prepared.settled, prepared.usage, prepared.transport, prepared.search.usage) ∧
    applicable_pending_into_settled pending =
      ok (pending.settled, pending.usage, pending.transport, pending.selection) :=
  ⟨rfl, rfl, rfl⟩

structure ApplicablePreparedValid (prepared : continuation.ApplicablePrepared) : Prop where
  origin : SettledValid prepared.settled
  snapshot : SnapshotValid prepared.snapshot
  state : prepared.snapshot.state = prepared.settled.retained.owner.state
  bound : QueryBinding prepared.snapshot prepared.search.catalog.subject
  query : prepared.current_query = prepared.search.catalog.subject.query
  applicable : Applicability.Applicable prepared.settled.history.judgement prepared.current_query
  constructed : ∃ before after limits,
    Applicability.ConstructionContact prepared.snapshot before after limits prepared.search.catalog.subject
  search : Selection.State prepared.search
  probes : prepared.search.catalog.probes.val = [⟨0#usize, 2#usize⟩]
  profiles : prepared.search.catalog.profiles = Array.to_slice prepared.snapshot.profiles
  replica : prepared.settled.retained.owner.state.replica = none
  evaluation : prepared.usage.evaluation_work = none

structure ApplicablePendingValid (pending : continuation.ApplicablePending) : Prop where
  origin : SettledValid pending.settled
  snapshot : SnapshotValid pending.snapshot
  state : pending.snapshot.state = pending.settled.retained.owner.state
  bound : QueryBinding pending.snapshot pending.selection.catalog.subject
  query : pending.current_query = pending.selection.catalog.subject.query
  applicable : Applicability.Applicable pending.settled.history.judgement pending.current_query
  constructed : ∃ before after limits,
    Applicability.ConstructionContact pending.snapshot before after limits pending.selection.catalog.subject
  eligible : Eligible pending.settled.retained.owner.state .Replica
  index : pending.selection.index = 0#usize
  probe : intuitif_capture.selection_probe pending.selection = ok ⟨0#usize, 2#usize⟩
  subject : pending.selection.witness.subject = pending.selection.catalog.subject
  source : pending.selection.witness.source = 0#usize
  profile : pending.selection.witness.values.val = [false, true]
  candidate : Selection.CandidateAt pending.selection.catalog 0
  evaluation : pending.usage.evaluation_work = none
  selected : ∃ (search : intuitif.select.Search) (state : Selection.State search) (scratch updated : Slice Bool),
    intuitif_capture.step search scratch = ok (.Ok (.Selected pending.selection), updated) ∧
      Contract.Selected search state scratch updated pending.selection

private theorem selected_pending (prepared : continuation.ApplicablePrepared)
    (valid : ApplicablePreparedValid prepared) (scratch updated : Slice Bool)
    (selected : intuitif.select.Selection)
    (actual : intuitif_capture.step prepared.search scratch = ok (.Ok (.Selected selected), updated)) :
    ApplicablePendingValid ⟨prepared.settled, prepared.snapshot, prepared.current_query,
      prepared.usage, prepared.transport, selected⟩ := by
  have checked := Contract.selected_contract prepared.search valid.search scratch updated selected actual
  have probes : selected.catalog.probes.val = [⟨0#usize, 2#usize⟩] := by
    simpa only [checked.catalog] using valid.probes
  have zero : selected.index = 0#usize := by
    have inside := checked.inside
    rw [probes] at inside
    simp only [List.length_cons, List.length_nil] at inside
    scalar_tac
  have entry : Selection.entry selected.catalog selected.index.val = ⟨0#usize, 2#usize⟩ := by
    simp [Selection.entry, probes, zero]
  refine ⟨valid.origin, valid.snapshot, valid.state, ?_, ?_, valid.applicable, ?_, ?_, zero,
    ?_, checked.subject, ?_, ?_, ?_, valid.evaluation, ?_⟩
  · simpa only [checked.catalog] using valid.bound
  · simpa only [checked.catalog] using valid.query
  · simpa only [checked.catalog] using valid.constructed
  · simpa [Eligible, Runtime.recorded] using valid.replica
  · simpa only [entry] using checked.probe
  · simpa only [entry] using checked.source
  · have profile := checked.profile
    unfold Selection.ProfileAt at profile
    rw [entry, checked.catalog] at profile
    simp only [valid.profiles, valid.bound.atoms,
      valid.snapshot.profiles, Array.to_slice, continuation.PROFILES, Array.make, List.slice,
      UScalar.ofNatCore_val_eq] at profile
    exact profile
  · simpa only [zero, UScalar.ofNatCore_val_eq] using checked.candidate
  · exact ⟨prepared.search, valid.search, scratch, updated, actual, checked⟩

def ProbeFacts (prepared : continuation.ApplicablePrepared) (valid : ApplicablePreparedValid prepared)
    (scratch : Slice Bool) (answer : continuation.ApplicableProbeOutcome) (updated : Slice Bool) : Prop :=
  Intuit.Preserves scratch updated 0 prepared.search.catalog.subject.query.formula.nodes.val.length ∧
    match answer with
    | .Continue next =>
        next.settled = prepared.settled ∧ next.snapshot = prepared.snapshot ∧
        next.current_query = prepared.current_query ∧ next.usage = prepared.usage ∧
        next.transport = prepared.transport ∧ ApplicablePreparedValid next ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.Continue next.search), updated) ∧
        Selection.Charged prepared.search next.search.usage ∧
        Selection.remaining next.search + 1 = Selection.remaining prepared.search
    | .Selected pending =>
        pending.settled = prepared.settled ∧ pending.snapshot = prepared.snapshot ∧
        pending.current_query = prepared.current_query ∧ pending.usage = prepared.usage ∧
        pending.transport = prepared.transport ∧ ApplicablePendingValid pending ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.Selected pending.selection), updated) ∧
        Contract.Selected prepared.search valid.search scratch updated pending.selection
    | .NoMatch returned query preparation transport usage =>
        returned = prepared.settled ∧ query = prepared.current_query ∧ preparation = prepared.usage ∧
        transport = prepared.transport ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.NoMatch usage), updated) ∧
        Selection.Outcome prepared.search scratch (.Ok (.NoMatch usage), updated)
    | .Failed returned query preparation transport error =>
        returned = prepared.settled ∧ query = prepared.current_query ∧ preparation = prepared.usage ∧
        transport = prepared.transport ∧
        intuitif_capture.step prepared.search scratch = ok (.Err error, updated) ∧
        Selection.Outcome prepared.search scratch (.Err error, updated)

theorem probe_run (prepared : continuation.ApplicablePrepared) (valid : ApplicablePreparedValid prepared)
    (scratch : Slice Bool) :
    ∃ answer updated, applicable_prepared_step prepared scratch = ok (answer, updated) ∧
      ProbeFacts prepared valid scratch answer updated := by
  obtain ⟨⟨answer, updated⟩, actual, checked⟩ := Selection.step_run prepared.search valid.search scratch
  unfold applicable_prepared_step continuation.ApplicablePrepared.step
  rw [show intuitif.select.Search.step prepared.search scratch = ok (answer, updated) from actual]
  simp only [bind_tc_ok, uncurry]
  cases answer with
  | Err error => exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, actual, checked⟩
  | Ok result =>
    cases result with
    | NoMatch usage => exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, actual, checked⟩
    | Selected selected =>
      exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, rfl,
        selected_pending prepared valid scratch updated selected actual, actual,
        Contract.selected_contract prepared.search valid.search scratch updated selected actual⟩
    | Continue next =>
      obtain ⟨nextState, catalog, limits, work, charged, _, decrease, frame⟩ :=
        Selection.continued prepared.search next valid.search scratch updated actual
      refine ⟨_, _, rfl, frame, rfl, rfl, rfl, rfl, rfl, ?_, actual, charged, decrease⟩
      exact ⟨valid.origin, valid.snapshot, valid.state, by simpa only [catalog] using valid.bound,
        by simpa only [catalog] using valid.query, valid.applicable,
        by simpa only [catalog] using valid.constructed, nextState,
        by simpa only [catalog] using valid.probes, by simpa only [catalog] using valid.profiles,
        valid.replica, valid.evaluation⟩

theorem probe_checked (prepared : continuation.ApplicablePrepared) (valid : ApplicablePreparedValid prepared)
    (scratch updated : Slice Bool) (answer : continuation.ApplicableProbeOutcome)
    (actual : applicable_prepared_step prepared scratch = ok (answer, updated)) :
    ProbeFacts prepared valid scratch answer updated := by
  obtain ⟨returned, after, run, checked⟩ := probe_run prepared valid scratch
  cases Result.ok.inj (run.symm.trans actual)
  exact checked

def ObservationFacts (pending : continuation.ApplicablePending) (output : Slice Bool)
    (answer : continuation.ApplicableObservationOutcome) (updated : Slice Bool) : Prop :=
  Intuit.Preserves output updated 0 1 ∧
    match answer with
    | .Refused returned (.Storage required available) =>
        returned = pending ∧ required = 1#usize ∧ available = Slice.len output ∧
          output.val.length < 1 ∧ updated = output ∧
          runtime_observe pending.settled.retained.owner .Replica output =
            ok (.Refused pending.settled.retained.owner (.Storage required available), updated)
    | .Observed returned receipt history =>
        returned.owner.primary = pending.settled.retained.owner.primary ∧
        returned.owner.replica = pending.settled.retained.owner.replica ∧
        returned.owner.state = updateState pending.settled.retained.owner.state .Replica receipt.value ∧
        receipt.observation = .Replica ∧ runtime_validate receipt returned.owner.state = ok true ∧
        history = ⟨pending.settled.history, pending.settled.receipt, pending.snapshot,
          pending.current_query, pending.usage, pending.transport, pending.selection, returned.owner.state⟩ ∧
        runtime_observe pending.settled.retained.owner .Replica output =
          ok (.Observed returned.owner receipt, updated) ∧
        receipt.value = pending.settled.retained.owner.replica ∧
        updated = output.setAtNat 0 pending.settled.retained.owner.replica

theorem observe_run (pending : continuation.ApplicablePending) (output : Slice Bool) :
    ∃ answer updated, applicable_pending_observe pending output = ok (answer, updated) ∧
      ObservationFacts pending output answer updated := by
  unfold applicable_pending_observe continuation.ApplicablePending.observe
  by_cases short : output.val.length < 1
  · rw [show runtime.Owner.observe pending.settled.retained.owner .Replica output =
        ok (.Refused pending.settled.retained.owner (.Storage 1#usize (Slice.len output)), output)
      from Runtime.refusal _ _ _ (by simpa [Runtime.required] using short)]
    simp only [bind_tc_ok, continuation.Continuation.new]
    exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _, by cases pending; rfl, rfl, rfl, short,
      rfl, Runtime.refusal _ _ _ (by simpa [Runtime.required] using short)⟩
  · have capacity : 1 ≤ output.val.length := Nat.le_of_not_gt short
    rw [show runtime.Owner.observe pending.settled.retained.owner .Replica output = _
      from Runtime.replica _ _ capacity]
    simp only [bind_tc_ok, runtime.Owner.impl.state, continuation.Continuation.new]
    obtain ⟨_, _, actual, frame, checked⟩ := Runtime.run pending.settled.retained.owner .Replica output
    rw [Runtime.replica _ _ capacity] at actual
    cases Result.ok.inj actual
    exact ⟨_, _, rfl, by simpa only [Runtime.required, UScalar.ofNatCore_val_eq] using frame, rfl, rfl,
      by simp [updateState], rfl, checked.2.2.2, rfl, Runtime.replica _ _ capacity, rfl, rfl⟩

theorem observe_checked (pending : continuation.ApplicablePending) (output updated : Slice Bool)
    (answer : continuation.ApplicableObservationOutcome)
    (actual : applicable_pending_observe pending output = ok (answer, updated)) :
    ObservationFacts pending output answer updated := by
  obtain ⟨returned, after, run, checked⟩ := observe_run pending output
  cases Result.ok.inj (run.symm.trans actual)
  exact checked

theorem observed_decrease (pending : continuation.ApplicablePending) (valid : ApplicablePendingValid pending)
    (output updated : Slice Bool) (returned : continuation.Continuation)
    (receipt : runtime.Receipt) (history : continuation.ApplicableHistory)
    (actual : applicable_pending_observe pending output = ok (.Observed returned receipt history, updated)) :
    remaining returned.owner.state + 1 = remaining pending.settled.retained.owner.state := by
  have checked := observe_checked pending output updated _ actual
  rw [checked.2.2.2.1]
  exact eligible_decrease _ _ _ valid.eligible


theorem settled_accessors (settled : continuation.Settled) :
    settled_state settled = ok settled.retained.owner.state ∧
    settled_history settled = ok settled.history ∧ settled_receipt settled = ok settled.receipt :=
  ⟨rfl, rfl, rfl⟩

theorem transport_accessors (usage : continuation.TransportUsage) :
    transport_allowance usage = ok usage.allowance ∧ transport_checks usage = ok usage.checks :=
  ⟨rfl, rfl⟩

theorem prepared_accessors (prepared : continuation.ApplicablePrepared) :
    applicable_prepared_snapshot prepared = ok prepared.snapshot ∧
    applicable_prepared_origin_judgement prepared = ok prepared.settled.history.judgement ∧
    applicable_prepared_current_query prepared = ok prepared.current_query ∧
    applicable_prepared_truth prepared = ok prepared.settled.history.judgement.truth ∧
    applicable_prepared_preparation_usage prepared = ok prepared.usage ∧
    applicable_prepared_transport_usage prepared = ok prepared.transport ∧
    applicable_prepared_search_usage prepared = ok prepared.search.usage :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pending_accessors (pending : continuation.ApplicablePending) :
    applicable_pending_snapshot pending = ok pending.snapshot ∧
    applicable_pending_origin_judgement pending = ok pending.settled.history.judgement ∧
    applicable_pending_current_query pending = ok pending.current_query ∧
    applicable_pending_truth pending = ok pending.settled.history.judgement.truth ∧
    applicable_pending_preparation_usage pending = ok pending.usage ∧
    applicable_pending_transport_usage pending = ok pending.transport ∧
    applicable_pending_action pending = ok .Replica ∧
    applicable_pending_selection pending = ok pending.selection :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem history_accessors (history : continuation.ApplicableHistory) :
    applicable_history_origin history = ok history.origin ∧
    applicable_history_origin_receipt history = ok history.origin_receipt ∧
    applicable_history_snapshot history = ok history.snapshot ∧
    applicable_history_current_query history = ok history.current_query ∧
    applicable_history_truth history = ok history.origin.judgement.truth ∧
    applicable_history_preparation_usage history = ok history.usage ∧
    applicable_history_transport_usage history = ok history.transport ∧
    applicable_history_selection history = ok history.selection ∧
    applicable_history_returned_state history = ok history.after :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prepared_classifies (prepared : continuation.ApplicablePrepared)
    (valid : ApplicablePreparedValid prepared) :
    Applicability.Classifies prepared.current_query prepared.settled.history.judgement.truth :=
  valid.applicable.2

theorem pending_classifies (pending : continuation.ApplicablePending)
    (valid : ApplicablePendingValid pending) :
    Applicability.Classifies pending.current_query pending.settled.history.judgement.truth :=
  valid.applicable.2

end Minerva.Verification.Intuitif.NativeApplicability

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.observation

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.SettlementFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.SettlementFacts

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.settlement_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.settlement_run

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.settlement_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.settlement_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.settlement_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.settlement_observation

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.SelectedTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.SelectedTrace

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.TraceFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.TraceFrames

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.selected_trace_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.selected_trace_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.SettledValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.SettledValid

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.settled_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.settled_origin

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.settled_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.settled_snapshot

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.recovery

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.ApplicablePreparedValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.ApplicablePreparedValid

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.ApplicablePendingValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.ApplicablePendingValid

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.ProbeFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.ProbeFacts

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.probe_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.probe_run

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.probe_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.probe_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.ObservationFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.ObservationFacts

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.observe_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.observe_run

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.observe_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.observe_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.observed_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.observed_decrease

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.settled_accessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.settled_accessors

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.transport_accessors' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.transport_accessors

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.prepared_accessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.prepared_accessors

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.pending_accessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.pending_accessors

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.history_accessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.history_accessors

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.prepared_classifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.prepared_classifies

/-- info: 'Minerva.Verification.Intuitif.NativeApplicability.pending_classifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicability.pending_classifies
