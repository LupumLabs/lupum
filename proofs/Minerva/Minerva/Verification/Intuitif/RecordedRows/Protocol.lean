import Intuitif.Funs
import Minerva.Verification.Intuitif.RecordedRows.Runtime
import Minerva.Verification.Intuitif.RecordedRows.Presentation
import Minerva.Verification.Intuitif.Contract
import Intuit.Evaluation
import Intuit.Reachability

/-! Actual consuming phase equations. Root-row agreement is established by the
executed complete coordinate check, independently of a cached reachability mask. -/

namespace Minerva.Verification.Intuitif.RecordedRows.Protocol

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture recorded_rows

def coordinate (access : Slice Bool) (index : Nat) : Bool := access.val.getD index false

def positive (snapshot : Snapshot) (access : Slice Bool) (index : Nat) : Prop :=
  coordinate access index = true ∧ snapshot.values.val.getD index false = true

def agreesThrough (snapshot : Snapshot) (access : Slice Bool) (stop : Nat) : Prop :=
  ∀ index, index < stop → coordinate access index = snapshot.reachable.val.getD index false

def FirstPositive (snapshot : Snapshot) (access : Slice Bool) (stop : Nat) : Option Std.Usize → Prop
  | none => ∀ index, index < stop → ¬positive snapshot access index
  | some target => target.val < stop ∧ positive snapshot access target.val ∧
      ∀ index, index < target.val → ¬positive snapshot access index

def PositiveOutcome (snapshot : Snapshot) (access : Slice Bool) :
    core.result.Result (Option Std.Usize) PreparationError → Prop
  | .Err error => error = .Projection ∧
      ∃ index, index < 3 ∧ coordinate access index ≠ snapshot.reachable.val.getD index false
  | .Ok target => agreesThrough snapshot access 3 ∧ FirstPositive snapshot access 3 target

private theorem array_index {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (fallback : α) (inside : index.val < n.val) :
    Array.index_usize array index = ok (array.val.getD index.val fallback) := by
  obtain ⟨entry, run, content⟩ := spec_imp_exists
    (Array.index_usize_spec array index (by simpa using inside))
  rw [run, content]
  rw [List.getD, List.getElem?_eq_getElem (by simpa using inside)]
  rfl

private theorem slice_index (access : Slice Bool) (index : Std.Usize)
    (inside : index.val < access.val.length) :
    Slice.index_usize access index = ok (coordinate access index.val) := by
  obtain ⟨entry, run, content⟩ := spec_imp_exists (Slice.index_usize_spec access index inside)
  rw [run, content]
  rw [coordinate, List.getD, List.getElem?_eq_getElem inside]
  rfl

private theorem agreement_extend (snapshot : Snapshot) (access : Slice Bool) (stop : Nat)
    (prior : agreesThrough snapshot access stop)
    (current : coordinate access stop = snapshot.reachable.val.getD stop false) :
    agreesThrough snapshot access (stop + 1) := by
  intro index bound
  by_cases old : index < stop
  · exact prior index old
  · have same : index = stop := by omega
    exact same ▸ current

private theorem first_extend (snapshot : Snapshot) (access : Slice Bool) (stop next : Std.Usize)
    (increment : next.val = stop.val + 1) (first : Option Std.Usize)
    (prior : FirstPositive snapshot access stop.val first) :
    FirstPositive snapshot access next.val
      (if first.isNone && coordinate access stop.val && snapshot.values.val.getD stop.val false
        then some stop else first) := by
  cases first with
  | some target =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
    have earlier := prior.1
    exact ⟨by omega, prior.2⟩
  | none =>
    simp only [Option.isNone_none, Bool.true_and]
    by_cases hit : positive snapshot access stop.val
    · have selected : (coordinate access stop.val && snapshot.values.val.getD stop.val false) = true := by
        simp only [Bool.and_eq_true]; exact hit
      simp only [selected, ite_true]
      exact ⟨by omega, hit, prior⟩
    · have missed : (coordinate access stop.val && snapshot.values.val.getD stop.val false) = false := by
        cases accessValue : coordinate access stop.val <;>
          cases atomValue : snapshot.values.val.getD stop.val false <;>
          simp_all [positive]
      simp only [missed, Bool.false_eq_true, ite_false]
      intro index bound
      by_cases old : index < stop.val
      · exact prior index old
      · have same : index = stop.val := by omega
        exact same ▸ hit

theorem positive_target_run (snapshot : Snapshot) (access : Slice Bool)
    (capacity : 3 ≤ access.val.length) :
    ∃ answer, recorded_rows.positive_target snapshot access = ok answer ∧
      PositiveOutcome snapshot access answer := by
  unfold recorded_rows.positive_target recorded_rows.positive_target_loop
  let inv := fun state : Option Std.Usize × Std.Usize => state.2.val ≤ 3 ∧
    agreesThrough snapshot access state.2.val ∧ FirstPositive snapshot access state.2.val state.1
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => 3 - state.2.val)
  · rintro ⟨first, target⟩ ⟨bound, priorAgreement, priorFirst⟩
    dsimp only at bound priorAgreement priorFirst ⊢
    rw [recorded_rows.positive_target_loop.body]
    simp only [recorded_rows_runtime.WORLDS]
    by_cases active : target.val < 3
    · have test : target < 3#usize := active
      rw [if_pos test, slice_index access target (by omega), array_index snapshot.reachable target false active]
      simp only [bind_tc_ok]
      by_cases same : coordinate access target.val = snapshot.reachable.val.getD target.val false
      · have matched : (coordinate access target.val != snapshot.reachable.val.getD target.val false) = false := by simp [same]
        simp only [matched, Bool.false_eq_true, ite_false]
        obtain ⟨next, run, content⟩ := spec_imp_exists
          (Usize.add_spec (x := target) (y := 1#usize) (by scalar_tac))
        have increment : next.val = target.val + 1 := by simpa using content
        have updated := first_extend snapshot access target next increment first priorFirst
        have agreement := agreement_extend snapshot access target.val priorAgreement same
        cases first <;> cases value : coordinate access target.val <;>
          simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
            bind_tc_ok, ite_true, Bool.false_eq_true,
            ite_false, run, spec_ok]
        all_goals try rw [array_index snapshot.values target false active]
        all_goals try simp only [bind_tc_ok]
        all_goals try split
        all_goals simp_all [inv, FirstPositive, coordinate]
        all_goals omega
      · have mismatch : (coordinate access target.val != snapshot.reachable.val.getD target.val false) = true := by
          simpa using same
        simp only [mismatch, ite_true, spec_ok]
        exact ⟨rfl, target.val, active, same⟩
    · have test : ¬target < 3#usize := active
      have last : target.val = 3 := by omega
      simp only [if_neg test, spec_ok]
      exact ⟨last ▸ priorAgreement, last ▸ priorFirst⟩
  · exact ⟨by simp, by simp [agreesThrough], by simp [FirstPositive]⟩


theorem positive_target_checked (snapshot : Snapshot) (access : Slice Bool)
    (capacity : 3 ≤ access.val.length)
    (answer : core.result.Result (Option Std.Usize) PreparationError)
    (executed : recorded_rows.positive_target snapshot access = ok answer) :
    PositiveOutcome snapshot access answer := by
  obtain ⟨actual, run, checked⟩ := positive_target_run snapshot access capacity
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

def ObservationFacts (pending : Pending) (output : Slice recorded_rows_runtime.Observation)
    (work : Std.Usize) (answer : ObservationOutcome)
    (updated : Slice recorded_rows_runtime.Observation) : Prop :=
  match answer with
  | .Failed returned error => returned = pending ∧ updated = output ∧
      Runtime.Failure pending.retained.owner pending.action output work error ∧
      rows_owner_inspect pending.retained.owner pending.action output work =
        ok (.Failed pending.retained.owner error, updated)
  | .Observed returned receipt history =>
      rows_owner_inspect pending.retained.owner pending.action output work =
        ok (.Observed returned.owner receipt, updated) ∧
      Runtime.InspectionOutcome pending.retained.owner pending.action output work
        (.Observed returned.owner receipt, updated) ∧
      Runtime.OwnerValid returned.owner ∧ Runtime.ReceiptValid receipt ∧
      Runtime.rank returned.owner + 1 = Runtime.rank pending.retained.owner ∧
      updated.val.length = output.val.length ∧ updated.val.getD 0 .End = receipt.observation ∧
      (∀ index, index ≠ 0 → ∀ fallback,
        updated.val.getD index fallback = output.val.getD index fallback) ∧
      history = ⟨pending.snapshot, pending.judgement, pending.usage, pending.selection, receipt⟩

theorem observe_run (pending : Pending) (valid : Runtime.OwnerValid pending.retained.owner)
    (output : Slice recorded_rows_runtime.Observation) (work : Std.Usize) :
    ∃ answer updated, rows_observe pending output work = ok (answer, updated) ∧
      ObservationFacts pending output work answer updated := by
  obtain ⟨⟨transition, updated⟩, actual, checked⟩ :=
    Runtime.inspect_run pending.retained.owner valid pending.action output work
  unfold rows_observe recorded_rows.Pending.observe
  rw [show recorded_rows_runtime.Owner.inspect pending.retained.owner pending.action output work =
      ok (transition, updated) from actual]
  simp only [bind_tc_ok, uncurry]
  cases transition with
  | Failed owner error =>
    obtain ⟨same, buffer, failure⟩ := checked
    subst owner
    subst updated
    simp only [recorded_rows.Continuation.new, bind_tc_ok]
    refine ⟨_, _, rfl, ?_, rfl, failure, actual⟩
    cases pending
    rfl
  | Observed owner receipt =>
    simp only [recorded_rows.Continuation.new, bind_tc_ok]
    have validity := Runtime.observed_valid pending.retained.owner valid pending.action
      output updated work owner receipt actual
    have receiptValid := Runtime.observed_receipt pending.retained.owner valid pending.action
      output updated work owner receipt actual
    have buffer := Runtime.observed_buffer pending.retained.owner valid pending.action
      output updated work owner receipt actual
    exact ⟨_, _, rfl, actual, checked, validity.1, receiptValid, validity.2.2,
      buffer.1, buffer.2.1, buffer.2.2, rfl⟩

theorem observe_checked (pending : Pending) (valid : Runtime.OwnerValid pending.retained.owner)
    (output updated : Slice recorded_rows_runtime.Observation) (work : Std.Usize)
    (answer : ObservationOutcome)
    (executed : rows_observe pending output work = ok (answer, updated)) :
    ObservationFacts pending output work answer updated := by
  obtain ⟨actual, after, run, checked⟩ := observe_run pending valid output work
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

theorem observed_history (pending : Pending) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt)
    (origin : Runtime.History pending.retained.owner count receipts)
    (output updated : Slice recorded_rows_runtime.Observation) (work : Std.Usize)
    (returned : Continuation) (receipt : recorded_rows_runtime.Receipt) (history : History)
    (executed : rows_observe pending output work = ok (.Observed returned receipt history, updated)) :
    Runtime.History returned.owner (count + 1) (receipt :: receipts) ∧
      history.snapshot = pending.snapshot ∧ history.judgement = pending.judgement ∧
      history.usage = pending.usage ∧ history.selection = pending.selection ∧
      history.receipt = receipt := by
  have checked := observe_checked pending (Runtime.history_valid _ _ _ origin)
    output updated work _ executed
  exact ⟨Runtime.History.observed origin checked.1,
    by rw [checked.2.2.2.2.2.2.2.2], by rw [checked.2.2.2.2.2.2.2.2],
    by rw [checked.2.2.2.2.2.2.2.2], by rw [checked.2.2.2.2.2.2.2.2],
    by rw [checked.2.2.2.2.2.2.2.2]⟩

theorem recoveries (prepared : Prepared) (pending : Pending) (reached : Reached)
    (absent : CompleteAbsent) (continuation : Continuation) :
    rows_prepared_recover prepared = ok (prepared.retained, prepared.usage, prepared.search.usage) ∧
      rows_pending_recover pending = ok (pending.retained, pending.usage, pending.selection) ∧
      rows_reached_recover reached = ok (reached.retained, reached.usage) ∧
      rows_absent_recover absent = ok (absent.retained, absent.usage) ∧
      rows_continuation_into_owner continuation = ok continuation.owner :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

structure PreparedValid (prepared : Prepared) : Prop where
  snapshot : Presentation.SnapshotValid prepared.retained.owner prepared.snapshot
  search : Selection.State prepared.search
  query : prepared.judgement.query = prepared.search.catalog.subject.query
  binding : Presentation.QueryBinding prepared.retained.owner prepared.snapshot prepared.search.catalog.subject
  probes : prepared.search.catalog.probes =
    Presentation.prefixSlice prepared.snapshot.probes prepared.snapshot.offer_count
  profiles : prepared.search.catalog.profiles =
    Presentation.prefixSlice prepared.snapshot.profiles prepared.snapshot.offer_count
  reach : agreesThrough prepared.snapshot prepared.search.catalog.subject.query.model.frame.access 3

structure PendingValid (pending : Pending) : Prop where
  snapshot : Presentation.SnapshotValid pending.retained.owner pending.snapshot
  query : pending.judgement.query = pending.selection.catalog.subject.query
  binding : Presentation.QueryBinding pending.retained.owner pending.snapshot pending.selection.catalog.subject
  probes : pending.selection.catalog.probes =
    Presentation.prefixSlice pending.snapshot.probes pending.snapshot.offer_count
  profiles : pending.selection.catalog.profiles =
    Presentation.prefixSlice pending.snapshot.profiles pending.snapshot.offer_count
  reach : agreesThrough pending.snapshot pending.selection.catalog.subject.query.model.frame.access 3
  inside : pending.selection.index.val < pending.snapshot.offer_count.val
  action : pending.action = pending.snapshot.actions.val.getD pending.selection.index.val ⟨0#usize, 0#usize⟩
  eligible : Runtime.Eligible pending.retained.owner pending.action
  enabled : pending.snapshot.plan.enabled.val.getD pending.action.source.val false = true
  reachable : coordinate pending.selection.catalog.subject.query.model.frame.access pending.action.source.val = true
  source : pending.selection.witness.source = pending.action.source
  subject : pending.selection.witness.subject = pending.selection.catalog.subject
  profile : Selection.ProfileAt pending.selection.catalog pending.selection.index.val pending.selection.witness.values
  candidate : Selection.CandidateAt pending.selection.catalog pending.selection.index.val

private theorem prefix_length {α : Type} {size : Std.Usize} (array : Array α size)
    (count : Std.Usize) (bounded : count.val ≤ size.val) :
    (Presentation.prefixSlice array count).val.length = count.val := by
  simp only [Presentation.prefixSlice, List.length_take]
  have length : array.val.length = size.val := array.property
  omega

private theorem selected_pending (prepared : Prepared) (valid : PreparedValid prepared)
    (scratch updated : Slice Bool) (selected : intuitif.select.Selection)
    (executed : intuitif_capture.step prepared.search scratch = ok (.Ok (.Selected selected), updated)) :
    PendingValid ⟨prepared.retained, prepared.snapshot, prepared.judgement, prepared.usage,
      selected, prepared.snapshot.actions.val.getD selected.index.val ⟨0#usize, 0#usize⟩⟩ := by
  have checked := Contract.selected_contract prepared.search valid.search scratch updated selected executed
  have capacity := (Presentation.snapshot_counts _ _ valid.snapshot).2
  have length : selected.catalog.probes.val.length = prepared.snapshot.offer_count.val := by
    rw [checked.catalog, valid.probes]
    exact prefix_length prepared.snapshot.probes prepared.snapshot.offer_count capacity
  have inside : selected.index.val < prepared.snapshot.offer_count.val := by
    simpa only [length] using checked.inside
  obtain ⟨eligible, probe, offset, enabled, reached, profile⟩ :=
    Presentation.offer_eligible _ _ valid.snapshot selected.index.val inside
  have source : (Selection.entry selected.catalog selected.index.val).source =
      (prepared.snapshot.actions.val.getD selected.index.val ⟨0#usize, 0#usize⟩).source := by
    rw [Selection.entry, checked.catalog, valid.probes]
    simpa [Presentation.prefixSlice, List.getD, List.getElem?_take, inside] using probe
  refine ⟨valid.snapshot, ?_, ?_, ?_, ?_, ?_, inside, rfl, eligible, enabled, ?_,
    checked.source.trans source, checked.subject, checked.profile, checked.candidate⟩
  · simpa only [checked.catalog] using valid.query
  · simpa only [checked.catalog] using valid.binding
  · simpa only [checked.catalog] using valid.probes
  · simpa only [checked.catalog] using valid.profiles
  · simpa only [checked.catalog] using valid.reach
  · rw [checked.catalog, valid.reach _ eligible.1]
    exact reached

def ProbeFacts (prepared : Prepared) (valid : PreparedValid prepared) (scratch : Slice Bool)
    (answer : ProbeOutcome) (updated : Slice Bool) : Prop :=
  Intuit.Preserves scratch updated 0 prepared.search.catalog.subject.query.formula.nodes.val.length ∧
    match answer with
    | .Continue next => next.retained = prepared.retained ∧ next.snapshot = prepared.snapshot ∧
        next.judgement = prepared.judgement ∧ next.usage = prepared.usage ∧ PreparedValid next ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.Continue next.search), updated) ∧
        Selection.Charged prepared.search next.search.usage ∧
        Selection.remaining next.search + 1 = Selection.remaining prepared.search
    | .Selected pending => pending.retained = prepared.retained ∧ pending.snapshot = prepared.snapshot ∧
        pending.judgement = prepared.judgement ∧ pending.usage = prepared.usage ∧ PendingValid pending ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.Selected pending.selection), updated) ∧
        Contract.Selected prepared.search valid.search scratch updated pending.selection
    | .NoMatch returned snapshot judgement usage searchUsage => returned = prepared.retained ∧
        snapshot = prepared.snapshot ∧ judgement = prepared.judgement ∧ usage = prepared.usage ∧
        intuitif_capture.step prepared.search scratch = ok (.Ok (.NoMatch searchUsage), updated) ∧
        Selection.Outcome prepared.search scratch (.Ok (.NoMatch searchUsage), updated)
    | .Failed returned snapshot judgement usage error => returned = prepared.retained ∧
        snapshot = prepared.snapshot ∧ judgement = prepared.judgement ∧ usage = prepared.usage ∧
        intuitif_capture.step prepared.search scratch = ok (.Err error, updated) ∧
        Selection.Outcome prepared.search scratch (.Err error, updated)

theorem probe_run (prepared : Prepared) (valid : PreparedValid prepared) (scratch : Slice Bool) :
    ∃ answer updated, rows_step prepared scratch = ok (answer, updated) ∧
      ProbeFacts prepared valid scratch answer updated := by
  obtain ⟨⟨answer, updated⟩, actual, checked⟩ := Selection.step_run prepared.search valid.search scratch
  unfold rows_step recorded_rows.Prepared.step
  rw [show intuitif.select.Search.step prepared.search scratch = ok (answer, updated) from actual]
  simp only [bind_tc_ok, uncurry]
  cases answer with
  | Err error => exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, actual, checked⟩
  | Ok result =>
    cases result with
    | NoMatch usage => exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, actual, checked⟩
    | Continue next =>
      obtain ⟨nextState, catalog, limits, work, charged, _, decrease, frame⟩ :=
        Selection.continued prepared.search next valid.search scratch updated actual
      refine ⟨_, _, rfl, frame, rfl, rfl, rfl, rfl, ?_, actual, charged, decrease⟩
      exact ⟨valid.snapshot, nextState, by simpa only [catalog] using valid.query,
        by simpa only [catalog] using valid.binding,
        by simpa only [catalog] using valid.probes, by simpa only [catalog] using valid.profiles,
        by simpa only [catalog] using valid.reach⟩
    | Selected selected =>
      have selectedChecked := Contract.selected_contract prepared.search valid.search scratch updated selected actual
      have pendingValid := selected_pending prepared valid scratch updated selected actual
      have capacity := (Presentation.snapshot_counts _ _ valid.snapshot).2
      have inside : selected.index.val < 3 := lt_of_lt_of_le pendingValid.inside capacity
      simp only [intuitif.select.Selection.impl.index, bind_tc_ok]
      rw [array_index prepared.snapshot.actions selected.index ⟨0#usize, 0#usize⟩ inside]
      simp only [bind_tc_ok]
      exact ⟨_, _, rfl, checked.1, rfl, rfl, rfl, rfl, pendingValid, actual, selectedChecked⟩

theorem probe_checked (prepared : Prepared) (valid : PreparedValid prepared)
    (scratch updated : Slice Bool) (answer : ProbeOutcome)
    (executed : rows_step prepared scratch = ok (answer, updated)) :
    ProbeFacts prepared valid scratch answer updated := by
  obtain ⟨actual, after, run, checked⟩ := probe_run prepared valid scratch
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

def preparationUsage (limits : RoundLimits) (calls evaluations : Std.Usize)
    (closure admission : Bool) : PreparationUsage :=
  ⟨calls, limits.construction.work, evaluations, limits.evaluation.work,
    if closure then some limits.closure.work else none,
    if admission then some limits.admission.work else none⟩

def FailureUsage (limits : RoundLimits) : PreparationError → PreparationUsage → Prop
  | .StaleSnapshot, usage => usage = preparationUsage limits 0#usize 0#usize false false
  | .Rows _, usage => usage = preparationUsage limits 1#usize 0#usize false false
  | .Reachability _, usage => usage = preparationUsage limits 2#usize 0#usize false false
  | .Valuation _, usage => usage = preparationUsage limits 3#usize 0#usize false false
  | .Formula _, usage => usage = preparationUsage limits 4#usize 0#usize false false
  | .Query _, usage => usage = preparationUsage limits 4#usize 0#usize false false
  | .Evaluation _, usage => usage = preparationUsage limits 4#usize 1#usize false false
  | .Closure _, usage => usage = preparationUsage limits 4#usize 1#usize true false
  | .Admission _, usage => usage = preparationUsage limits 4#usize 1#usize true true
  | .Projection, usage => usage = preparationUsage limits 4#usize 0#usize false false ∨
      usage = preparationUsage limits 4#usize 1#usize false false ∨
      usage = preparationUsage limits 4#usize 1#usize true false

def EvaluationContact (owner : recorded_rows_runtime.Owner) (snapshot : Snapshot)
    (closure before after : Slice Bool) (limits : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) : Prop :=
  ∃ subject, ∃ binding : Presentation.QueryBinding owner snapshot subject,
    agreesThrough snapshot subject.query.model.frame.access 3 ∧
    judgement.query = subject.query ∧
    subject.query.model.frame.access.val = closure.val.take 9 ∧
    intuit.evaluate.Query.evaluate subject.query before limits = ok (.Ok judgement, after) ∧
    Intuit.Evaluation.Outcome subject.query
      (binding.checked.model.symm ▸ binding.checked.observation.model) binding.checked.query
      before limits (.Ok judgement, after)

def TargetContact (owner : recorded_rows_runtime.Owner) (snapshot : Snapshot)
    (closure before after : Slice Bool) (limits : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) : Prop :=
  ∃ subject, ∃ binding : Presentation.QueryBinding owner snapshot subject,
    ∃ target query, ∃ queryMatch : Intuit.Query.Matches subject.query.model subject.query.formula target query,
    ∃ checked : Intuit.Query.Valid query,
      recorded_rows.positive_target snapshot subject.query.model.frame.access = ok (.Ok (some target)) ∧
      subject.query.model.frame.access.val = closure.val.take 9 ∧
      intuit.query.Model.query subject.query.model subject.query.formula target = ok (.Ok query) ∧
      judgement.query = query ∧
      intuit.evaluate.Query.evaluate query before limits = ok (.Ok judgement, after) ∧
      Intuit.Evaluation.Outcome query
        (queryMatch.1.symm ▸ (binding.checked.model.symm ▸ binding.checked.observation.model)) checked
        before limits (.Ok judgement, after)

def AbsenceContact (owner : recorded_rows_runtime.Owner) (snapshot : Snapshot)
    (closure before after : Slice Bool) (evaluation closureLimits : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) (cone : intuit.reachability.ClosedCone) : Prop :=
  ∃ subject, ∃ binding : Presentation.QueryBinding owner snapshot subject,
    agreesThrough snapshot subject.query.model.frame.access 3 ∧
    judgement.query = subject.query ∧
    subject.query.model.frame.access.val = closure.val.take 9 ∧
    intuit.evaluate.Query.evaluate subject.query before evaluation = ok (.Ok judgement, after) ∧
    Intuit.Evaluation.Outcome subject.query
      (binding.checked.model.symm ▸ binding.checked.observation.model) binding.checked.query
      before evaluation (.Ok judgement, after) ∧
    intuit.reachability.Reachability.closed_cone subject.observation.reachability 0#usize closureLimits =
      ok (.Ok (some cone))

def PreparationFacts (value : Continuation) (snapshot : Snapshot) (closure scratch : Slice Bool)
    (limits : RoundLimits) (answer : PrepareOutcome) (afterClosure afterScratch : Slice Bool) : Prop :=
  Intuit.Preserves closure afterClosure 0 9 ∧ Intuit.Preserves scratch afterScratch 0 3 ∧
    match answer with
    | .Failed returned error usage => returned = value ∧ FailureUsage limits error usage
    | .Reached result => result.retained = value ∧ result.snapshot = snapshot ∧
        Presentation.SnapshotValid value.owner snapshot ∧
        TargetContact value.owner snapshot afterClosure scratch afterScratch limits.evaluation result.target_judgement ∧
        result.target_judgement.truth = .Forced ∧
        result.usage = preparationUsage limits 4#usize 1#usize false false
    | .CompleteAbsent result => result.retained = value ∧ result.snapshot = snapshot ∧
        Presentation.SnapshotValid value.owner snapshot ∧
        AbsenceContact value.owner snapshot afterClosure scratch afterScratch limits.evaluation limits.closure
          result.judgement result.cone ∧
        result.judgement.truth = .NegationForced ∧
        result.cone.world = 0#usize ∧
        result.cone.reachability.rows = Presentation.rowsData snapshot ∧
        result.cone.reachability.frame = result.judgement.query.model.frame ∧
        Intuit.Reachability.Closed result.cone.reachability 0 ∧
        result.usage = preparationUsage limits 4#usize 1#usize true false
    | .NoOffers returned current judgement usage => returned = value ∧ current = snapshot ∧
        Presentation.SnapshotValid value.owner snapshot ∧
        EvaluationContact value.owner snapshot afterClosure scratch afterScratch limits.evaluation judgement ∧
        snapshot.offer_count = 0#usize ∧ usage = preparationUsage limits 4#usize 1#usize true false
    | .Ready prepared => prepared.retained = value ∧ prepared.snapshot = snapshot ∧ PreparedValid prepared ∧
        EvaluationContact value.owner snapshot afterClosure scratch afterScratch limits.evaluation prepared.judgement ∧
        prepared.usage = preparationUsage limits 4#usize 1#usize true true ∧
        prepared.search.check_limits = limits.checker ∧ prepared.search.work = limits.search_work ∧
        prepared.search.usage = ⟨0#usize, 0#usize⟩

set_option maxHeartbeats 1800000 in
theorem prepare_run (value : Continuation) (currentValid : Runtime.OwnerValid value.owner)
    (previous : recorded_rows_runtime.Owner) (snapshot : Snapshot)
    (snapshotValid : Presentation.SnapshotValid previous snapshot)
    (closure scratch : Slice Bool) (limits : RoundLimits) :
    ∃ answer afterClosure afterScratch,
      rows_prepare value snapshot closure scratch limits = ok (answer, afterClosure, afterScratch) ∧
      PreparationFacts value snapshot closure scratch limits answer afterClosure afterScratch := by
  obtain ⟨matching, matchRun, matched⟩ :=
    Presentation.matches_total previous value.owner snapshot snapshotValid currentValid
  unfold rows_prepare recorded_rows.Continuation.prepare
  rw [matchRun]
  simp only [bind_tc_ok]
  cases matching with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨_, _, _, rfl, Intuit.preserves_refl _ _ _, Intuit.preserves_refl _ _ _, rfl, rfl⟩
  | true =>
    simp only [ite_true, lift, bind_tc_ok]
    have valid := matched rfl
    rw [show recorded_rows.Snapshot.impl.entries snapshot = ok (Presentation.rowsData snapshot).entries
      from Presentation.snapshot_entries _ _ valid]
    simp only [bind_tc_ok]
    obtain ⟨rowsAnswer, rowsRun, rowsChecked⟩ := Intuit.Rows.construct
      (Array.to_slice snapshot.prefixes) (Presentation.rowsData snapshot).entries limits.construction
    rw [rowsRun]
    simp only [bind_tc_ok]
    cases rowsAnswer with
    | Err error =>
      exact ⟨_, _, _, rfl, Intuit.preserves_refl _ _ _, Intuit.preserves_refl _ _ _, rfl, rfl⟩
    | Ok rows =>
      try simp only []
      have rowsValid : Intuit.Rows.Valid rows := rowsChecked.1 ▸ rowsChecked.2.2.2.1
      have rowsLength : rows.prefixes.val.length = 3 := by
        rw [rowsChecked.1]
        simpa only [Presentation.rowsData] using (Presentation.rows_shape _ _ valid).1
      obtain ⟨⟨reachAnswer, afterClosure⟩, reachRun, closureFrame, _, reachChecked⟩ :=
        Intuit.Reachability.Construction.construct rows rowsValid closure limits.construction
      rw [reachRun]
      simp only [bind_tc_ok, uncurry]
      have frameClosure : Intuit.Preserves closure afterClosure 0 9 := by
        simpa only [rowsLength, Nat.reduceMul] using closureFrame
      cases reachAnswer with
      | Err error =>
        exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
      | Ok reachability =>
        try simp only []
        have built := reachChecked.2
        obtain ⟨reachRowsValid, selfBuilt⟩ := Intuit.Presentation.built_self built
        obtain ⟨valuationAnswer, valuationRun, valuationChecked⟩ := Intuit.Presentation.construct
          reachability reachRowsValid selfBuilt 1#usize (Array.to_slice snapshot.values) limits.construction
        rw [valuationRun]
        simp only [bind_tc_ok]
        cases valuationAnswer with
        | Err error =>
          exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
        | Ok observation =>
          try simp only []
          obtain ⟨formulaAnswer, formulaRun, formulaChecked⟩ := Intuit.Formula.construct
            1#usize (Array.to_slice snapshot.nodes) limits.construction
          rw [formulaRun]
          simp only [bind_tc_ok]
          cases formulaAnswer with
          | Err error =>
            exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
          | Ok formula =>
            try simp only []
            have nodesValid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
              simpa only [formulaChecked.1] using formulaChecked.2.2.2.2.1
            have nonempty : formula.nodes.val.length ≠ 0 := by
              simpa only [formulaChecked.1] using formulaChecked.2.2.2.1
            obtain ⟨queryAnswer, queryRun, queryChecked⟩ := Intuit.Frontier.Query.construct
              observation valuationChecked.2.1 formula nodesValid nonempty 0#usize
            rw [queryRun]
            simp only [bind_tc_ok]
            cases queryAnswer with
            | Err error =>
              exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
            | Ok subject =>
              try simp only []
              obtain ⟨binding, storage⟩ := Presentation.query_binding_of_calls value.owner snapshot valid
                limits.construction closure afterClosure rows reachability observation formula subject
                rowsRun reachRun valuationRun formulaRun queryRun
              have capacity : 3 ≤ subject.query.model.frame.access.val.length := by
                rw [Presentation.query_access_shape _ _ _ binding]
                omega
              simp only [intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
                intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility, bind_tc_ok]
              obtain ⟨positiveAnswer, positiveRun, positiveChecked⟩ :=
                positive_target_run snapshot subject.query.model.frame.access capacity
              rw [positiveRun]
              simp only [bind_tc_ok]
              cases positiveAnswer with
              | Err error =>
                rcases positiveChecked with ⟨rfl, _⟩
                exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, Or.inl rfl⟩
              | Ok target =>
                try simp only []
                cases target with
                | some target =>
                  try simp only []
                  try simp only [intuit.query.Query.impl.model, bind_tc_ok]
                  obtain ⟨targetAnswer, targetRun, targetChecked⟩ := Intuit.Query.construct
                    subject.query.model formula target
                  rw [targetRun]
                  simp only [bind_tc_ok]
                  cases targetAnswer with
                  | Err error =>
                    exact ⟨_, _, _, rfl, frameClosure, Intuit.preserves_refl _ _ _, rfl, rfl⟩
                  | Ok query =>
                    try simp only []
                    have checked := Intuit.Query.valid_of_query subject.query.model formula target
                      nodesValid nonempty query targetRun
                    have modelValid : Intuit.Model.Valid query.model :=
                      targetChecked.1.1.symm ▸ (binding.checked.model.symm ▸ binding.checked.observation.model)
                    obtain ⟨⟨evaluationAnswer, afterScratch⟩, evaluationRun, evaluationChecked⟩ :=
                      Intuit.Evaluation.evaluate query modelValid checked scratch limits.evaluation
                    rw [evaluationRun]
                    simp only [bind_tc_ok, uncurry]
                    have cells : query.cells.val = 3 := by
                      rw [targetChecked.1.2.2.2, ← queryChecked.2.1.2.1, binding.nodes, binding.worlds]
                      simp [Array.to_slice]
                    have frameScratch : Intuit.Preserves scratch afterScratch 0 3 := by
                      simpa only [cells] using evaluationChecked.1
                    cases evaluationAnswer with
                    | Err error =>
                      exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                    | Ok judgement =>
                      try simp only []
                      have contact : TargetContact value.owner snapshot afterClosure scratch afterScratch
                          limits.evaluation judgement := by
                        refine ⟨subject, binding, target, query, ?_, checked, positiveRun, storage, ?_,
                          evaluationChecked.2.2.2.1, evaluationRun, evaluationChecked.2.2⟩
                        · simpa only [queryChecked.2.1.2.1] using targetChecked.1
                        · simpa only [queryChecked.2.1.2.1] using targetRun
                      by_cases forced : judgement.truth = .Forced
                      · rw [show intuit.evaluate.Judgement.is_forced judgement = ok true by
                          simp [intuit.evaluate.Judgement.is_forced, forced]]
                        simp only [bind_tc_ok, ite_true]
                        exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, valid, contact, forced, rfl⟩
                      · have notForced : intuit.evaluate.Judgement.is_forced judgement = ok false := by
                          cases truth : judgement.truth <;> simp_all [intuit.evaluate.Judgement.is_forced]
                        rw [notForced]
                        simp only [bind_tc_ok, Bool.false_eq_true, ite_false]
                        exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, Or.inr (Or.inl rfl)⟩
                | none =>
                  try simp only []
                  obtain ⟨⟨evaluationAnswer, afterScratch⟩, evaluationRun, evaluationChecked⟩ :=
                    Intuit.Evaluation.evaluate subject.query
                      (binding.checked.model.symm ▸ binding.checked.observation.model) binding.checked.query
                      scratch limits.evaluation
                  rw [evaluationRun]
                  simp only [bind_tc_ok, uncurry]
                  have frameScratch : Intuit.Preserves scratch afterScratch 0 3 := by
                    simpa only [binding.cells, UScalar.ofNatCore_val_eq] using evaluationChecked.1
                  cases evaluationAnswer with
                  | Err error =>
                    exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                  | Ok judgement =>
                    try simp only []
                    have querySame := evaluationChecked.2.2.2.1
                    have contact : EvaluationContact value.owner snapshot afterClosure scratch afterScratch
                        limits.evaluation judgement :=
                      ⟨subject, binding, positiveChecked.1, querySame, storage, evaluationRun, evaluationChecked.2.2⟩
                    have frameSame : subject.observation.reachability.frame = subject.query.model.frame := by
                      rw [binding.checked.model]
                    have shape : Intuit.Reachability.Shape subject.observation.reachability := by
                      constructor
                      · rw [binding.rows, frameSame, binding.worlds]
                        simpa only [UScalar.ofNatCore_val_eq] using (Presentation.rows_shape _ _ valid).1
                      · rw [frameSame, Presentation.query_access_shape _ _ _ binding, binding.worlds]
                        rfl
                    simp only [intuit.frontier.FrontierQuery.impl.observation,
                      intuit.presentation.Presentation.impl.reachability, bind_tc_ok]
                    obtain ⟨coneAnswer, coneRun, coneChecked⟩ := Intuit.Reachability.closed_cone
                      subject.observation.reachability shape 0#usize limits.closure
                    rw [coneRun]
                    simp only [bind_tc_ok]
                    cases coneAnswer with
                    | Err error =>
                      exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                    | Ok cone =>
                      try simp only []
                      cases cone with
                      | some cone =>
                        simp only [intuit.evaluate.Judgement.impl.truth, bind_tc_ok]
                        cases truth : judgement.truth with
                        | Forced =>
                          simp only [bind_tc_ok, Bool.false_eq_true, ite_false]
                          exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, Or.inr (Or.inr rfl)⟩
                        | Neither =>
                          simp only [bind_tc_ok, Bool.false_eq_true, ite_false]
                          exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, Or.inr (Or.inr rfl)⟩
                        | NegationForced =>
                          simp only [bind_tc_ok, ite_true]
                          have absence : AbsenceContact value.owner snapshot afterClosure scratch afterScratch
                              limits.evaluation limits.closure judgement cone :=
                            ⟨subject, binding, positiveChecked.1, querySame, storage, evaluationRun,
                              evaluationChecked.2.2, coneRun⟩
                          refine ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, valid, absence, truth,
                            coneChecked.2.2.1, ?_, ?_, ?_, rfl⟩
                          · rw [coneChecked.2.1, binding.rows]
                          · rw [coneChecked.2.1, querySame, frameSame]
                          · rw [coneChecked.2.1]
                            simpa only [UScalar.ofNatCore_val_eq] using coneChecked.2.2.2
                      | none =>
                        by_cases noOffers : snapshot.offer_count = 0#usize
                        · simp only [noOffers, ite_true]
                          exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, valid, contact, noOffers, rfl⟩
                        · simp only [noOffers, ite_false]
                          rw [show recorded_rows.Snapshot.impl.probes snapshot =
                              ok (Presentation.prefixSlice snapshot.probes snapshot.offer_count)
                            from Presentation.snapshot_probes _ _ valid]
                          rw [show recorded_rows.Snapshot.impl.profiles snapshot =
                              ok (Presentation.prefixSlice snapshot.profiles snapshot.offer_count)
                            from Presentation.snapshot_profiles _ _ valid]
                          simp only [bind_tc_ok]
                          obtain ⟨catalogAnswer, catalogRun, catalogChecked⟩ := Admission.run subject
                            (Presentation.prefixSlice snapshot.probes snapshot.offer_count)
                            (Presentation.prefixSlice snapshot.profiles snapshot.offer_count) limits.admission
                          rw [show intuitif.catalog.Catalog.new subject
                              (Presentation.prefixSlice snapshot.probes snapshot.offer_count)
                              (Presentation.prefixSlice snapshot.profiles snapshot.offer_count) limits.admission = _
                            from catalogRun]
                          simp only [bind_tc_ok]
                          cases catalogAnswer with
                          | Err error =>
                            exact ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl⟩
                          | Ok catalog =>
                            try simp only []
                            obtain ⟨search, searchRun, searchValid, catalogSame, limitsSame, workSame, usageSame⟩ :=
                              Selection.start catalog catalogChecked.2.2
                                (by simpa only [catalogChecked.1] using binding.checked) limits.checker limits.search_work
                            rw [show intuitif.select.Catalog.search catalog limits.checker limits.search_work = _ from searchRun]
                            simp only [bind_tc_ok]
                            refine ⟨_, _, _, rfl, frameClosure, frameScratch, rfl, rfl, ?_, contact, rfl,
                              limitsSame, workSame, usageSame⟩
                            refine ⟨valid, searchValid, ?_, ?_, ?_, ?_, ?_⟩
                            · simpa only [catalogSame, catalogChecked.1] using querySame
                            · simpa only [catalogSame, catalogChecked.1] using binding
                            · simp only [catalogSame, catalogChecked.1]
                            · simp only [catalogSame, catalogChecked.1]
                            · simpa only [catalogSame, catalogChecked.1] using positiveChecked.1

theorem prepare_checked (value : Continuation) (currentValid : Runtime.OwnerValid value.owner)
    (previous : recorded_rows_runtime.Owner) (snapshot : Snapshot)
    (snapshotValid : Presentation.SnapshotValid previous snapshot)
    (closure scratch afterClosure afterScratch : Slice Bool) (limits : RoundLimits) (answer : PrepareOutcome)
    (executed : rows_prepare value snapshot closure scratch limits = ok (answer, afterClosure, afterScratch)) :
    PreparationFacts value snapshot closure scratch limits answer afterClosure afterScratch := by
  obtain ⟨actual, afterC, afterS, run, checked⟩ := prepare_run value currentValid previous snapshot snapshotValid closure scratch limits
  cases Result.ok.inj (run.symm.trans executed)
  exact checked

/-- A constructor-origin snapshot may belong to an earlier owner and be stale. -/
theorem prepare_from_snapshot_history (value : Continuation) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt) (origin : Runtime.History value.owner count receipts)
    (previous : Continuation) (previousCount : Nat) (previousReceipts : List recorded_rows_runtime.Receipt)
    (previousOrigin : Runtime.History previous.owner previousCount previousReceipts)
    (policy : Plan) (snapshot : Snapshot) (snapshotCall : rows_snapshot previous policy = ok snapshot)
    (closure scratch : Slice Bool) (limits : RoundLimits) :
    ∃ answer afterClosure afterScratch,
      rows_prepare value snapshot closure scratch limits = ok (answer, afterClosure, afterScratch) ∧
      PreparationFacts value snapshot closure scratch limits answer afterClosure afterScratch := by
  exact prepare_run value (Runtime.history_valid _ _ _ origin) previous.owner snapshot
    (Presentation.snapshot_history _ _ _ previousOrigin policy snapshot snapshotCall).1 closure scratch limits

theorem prepare_from_history (value : Continuation) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt) (origin : Runtime.History value.owner count receipts)
    (policy : Plan) (closure scratch : Slice Bool) (limits : RoundLimits) :
    ∃ snapshot answer afterClosure afterScratch,
      rows_snapshot value policy = ok snapshot ∧ Presentation.SnapshotValid value.owner snapshot ∧
      rows_prepare value snapshot closure scratch limits = ok (answer, afterClosure, afterScratch) ∧
      PreparationFacts value snapshot closure scratch limits answer afterClosure afterScratch := by
  have valid := Runtime.history_valid _ _ _ origin
  obtain ⟨snapshot, constructed, snapshotValid, _⟩ := Presentation.snapshot_new value.owner valid policy
  obtain ⟨answer, afterC, afterS, run, checked⟩ :=
    prepare_run value valid value.owner snapshot snapshotValid closure scratch limits
  exact ⟨snapshot, answer, afterC, afterS, constructed, snapshotValid, run, checked⟩

theorem prepared_from_history (value : Continuation) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt) (origin : Runtime.History value.owner count receipts)
    (policy : Plan) (snapshot : Snapshot) (snapshotCall : rows_snapshot value policy = ok snapshot)
    (closure scratch afterClosure afterScratch : Slice Bool) (limits : RoundLimits) (prepared : Prepared)
    (executed : rows_prepare value snapshot closure scratch limits = ok (.Ready prepared, afterClosure, afterScratch)) :
    PreparedValid prepared ∧ Runtime.History prepared.retained.owner count receipts := by
  have snapshotValid := (Presentation.snapshot_history _ _ _ origin policy snapshot snapshotCall).1
  have checked := prepare_checked value (Runtime.history_valid _ _ _ origin) value.owner snapshot
    snapshotValid closure scratch afterClosure afterScratch limits _ executed
  obtain ⟨_, _, same, _, valid, _⟩ := checked
  exact ⟨valid, same ▸ origin⟩

theorem reached_from_history (value : Continuation) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt) (origin : Runtime.History value.owner count receipts)
    (policy : Plan) (snapshot : Snapshot) (snapshotCall : rows_snapshot value policy = ok snapshot)
    (closure scratch afterClosure afterScratch : Slice Bool) (limits : RoundLimits) (result : Reached)
    (executed : rows_prepare value snapshot closure scratch limits = ok (.Reached result, afterClosure, afterScratch)) :
    result.retained = value ∧ result.snapshot = snapshot ∧ result.target_judgement.truth = .Forced ∧
      ∃ subject, ∃ binding : Presentation.QueryBinding value.owner snapshot subject,
      ∃ target : Fin subject.query.model.frame.worlds.val,
        target.val = result.target_judgement.query.world.val ∧
        (Presentation.sourceSystem value.owner.source subject.query.model.frame.worlds.val).Reach
          ⟨0, by simp only [binding.worlds, UScalar.ofNatCore_val_eq]; omega⟩ target ∧
        (Presentation.sourceCompletion count receipts origin binding).model.Forces
          ⟨target⟩ (.atom (Presentation.atomZero binding)) := by
  have snapshotValid := (Presentation.snapshot_history _ _ _ origin policy snapshot snapshotCall).1
  have facts := prepare_checked value (Runtime.history_valid _ _ _ origin) value.owner snapshot
    snapshotValid closure scratch afterClosure afterScratch limits _ executed
  obtain ⟨_, _, retained, snapshotSame, _, contact, forced, _⟩ := facts
  obtain ⟨subject, binding, target, query, queryMatch, queryValid, positiveRun, _, _, querySame, _, _⟩ := contact
  have capacity : 3 ≤ subject.query.model.frame.access.val.length := by
    rw [Presentation.query_access_shape _ _ _ binding]
    omega
  have positive := positive_target_checked snapshot subject.query.model.frame.access capacity _ positiveRun
  have inside : target.val < subject.query.model.frame.worlds.val := by
    rw [binding.worlds]
    exact positive.2.1
  let endpoint : Fin subject.query.model.frame.worlds.val := ⟨target.val, inside⟩
  have sourceMeaning := Presentation.reached_source count receipts origin binding endpoint
    positive.2.2.1.1 positive.2.2.1.2
  refine ⟨retained, snapshotSame, forced, subject, binding, endpoint, ?_, sourceMeaning⟩
  simp only [endpoint, querySame, queryMatch.2.2.1]

theorem complete_absent_from_history (value : Continuation) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt) (origin : Runtime.History value.owner count receipts)
    (policy : Plan) (snapshot : Snapshot) (snapshotCall : rows_snapshot value policy = ok snapshot)
    (closure scratch afterClosure afterScratch : Slice Bool) (limits : RoundLimits) (result : CompleteAbsent)
    (executed : rows_prepare value snapshot closure scratch limits = ok (.CompleteAbsent result, afterClosure, afterScratch)) :
    result.retained = value ∧ result.snapshot = snapshot ∧ result.judgement.truth = .NegationForced ∧
      ∃ subject, ∃ binding : Presentation.QueryBinding value.owner snapshot subject,
        result.judgement.query = subject.query ∧
        intuit.reachability.Reachability.closed_cone subject.observation.reachability 0#usize limits.closure =
          ok (.Ok (some result.cone)) ∧
        (Presentation.sourceCompletion count receipts origin binding).model.Forces
          ⟨⟨subject.query.world.val, binding.checked.query.subject.world⟩⟩
          (MinervaOrder.Intuitionistic.Formula.atom (Presentation.atomZero binding)).neg ∧
        ∀ target : Fin subject.query.model.frame.worlds.val,
          (Presentation.sourceSystem value.owner.source subject.query.model.frame.worlds.val).Reach
            ⟨subject.query.world.val, binding.checked.query.subject.world⟩ target →
          Runtime.value value.owner.source target.val = false ∧
          ∃ receipt ∈ receipts, receipt.source = value.owner.source ∧ receipt.action.source.val = target.val ∧
            receipt.action.next_slot.val = Runtime.length value.owner.source target.val ∧
            receipt.observation = .End := by
  have snapshotValid := (Presentation.snapshot_history _ _ _ origin policy snapshot snapshotCall).1
  have facts := prepare_checked value (Runtime.history_valid _ _ _ origin) value.owner snapshot
    snapshotValid closure scratch afterClosure afterScratch limits _ executed
  obtain ⟨_, _, retained, snapshotSame, _, contact, negative, _⟩ := facts
  obtain ⟨subject, binding, _, querySame, _, evaluationRun, _, coneRun⟩ := contact
  have meaning := Presentation.complete_absent_source count receipts origin binding
    limits.closure limits.evaluation result.cone scratch afterScratch result.judgement coneRun evaluationRun negative
  have closed := Presentation.closed_cone_of_call binding limits.closure result.cone coneRun
  refine ⟨retained, snapshotSame, negative, subject, binding, querySame, coneRun, meaning.1, ?_⟩
  intro target reachable
  exact ⟨meaning.2 target reachable,
    (Presentation.closed_cone_transfer count receipts origin binding closed target reachable).2⟩

theorem observed_fresh_preparation (pending : Pending) (count : Nat)
    (receipts : List recorded_rows_runtime.Receipt) (origin : Runtime.History pending.retained.owner count receipts)
    (output updated : Slice recorded_rows_runtime.Observation) (work : Std.Usize)
    (returned : Continuation) (receipt : recorded_rows_runtime.Receipt) (history : History)
    (observed : rows_observe pending output work = ok (.Observed returned receipt history, updated))
    (policy : Plan) (closure scratch : Slice Bool) (limits : RoundLimits) :
    ∃ snapshot answer afterClosure afterScratch,
      rows_snapshot returned policy = ok snapshot ∧ Presentation.SnapshotValid returned.owner snapshot ∧
      rows_prepare returned snapshot closure scratch limits = ok (answer, afterClosure, afterScratch) ∧
      PreparationFacts returned snapshot closure scratch limits answer afterClosure afterScratch ∧
      Runtime.History returned.owner (count + 1) (receipt :: receipts) ∧
      Runtime.rank returned.owner + 1 = Runtime.rank pending.retained.owner ∧
      history.snapshot = pending.snapshot ∧ history.judgement = pending.judgement := by
  have continued := (observed_history pending count receipts origin output updated work returned receipt history observed).1
  obtain ⟨snapshot, answer, afterC, afterS, snapRun, snapValid, run, facts⟩ :=
    prepare_from_history returned (count + 1) (receipt :: receipts) continued policy closure scratch limits
  have actual := observe_checked pending (Runtime.history_valid _ _ _ origin) output updated work _ observed
  have old := (observed_history pending count receipts origin output updated work returned receipt history observed).2
  exact ⟨snapshot, answer, afterC, afterS, snapRun, snapValid, run, facts, continued,
    actual.2.2.2.2.1, old.1, old.2.1⟩

end Minerva.Verification.Intuitif.RecordedRows.Protocol

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.coordinate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.coordinate

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.positive

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.agreesThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.agreesThrough

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.FirstPositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.FirstPositive

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.PositiveOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.PositiveOutcome

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.positive_target_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.positive_target_run

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.positive_target_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.positive_target_checked

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.ObservationFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.ObservationFacts

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.observe_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.observe_run

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.observe_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.observe_checked

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.observed_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.observed_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.recoveries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.recoveries

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.PreparedValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.PreparedValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.PendingValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.PendingValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.ProbeFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.ProbeFacts

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.probe_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.probe_run

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.probe_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.probe_checked

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.preparationUsage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.preparationUsage

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.FailureUsage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.FailureUsage

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.EvaluationContact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.EvaluationContact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.TargetContact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.TargetContact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.AbsenceContact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.AbsenceContact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.PreparationFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.PreparationFacts

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_run

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_checked

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_from_snapshot_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_from_snapshot_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_from_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.prepare_from_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.prepared_from_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.prepared_from_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.reached_from_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.reached_from_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.complete_absent_from_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.complete_absent_from_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Protocol.observed_fresh_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Protocol.observed_fresh_preparation
