import Minerva.Verification.Intuitif.RecordedRows.Protocol
import Minerva.Verification.Intuit.ClassificationTransport.Contract

/-! Historical classification transport through the actual captured consumer call. -/

namespace Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport

open Aeneas Aeneas.Std Result intuitif_capture recorded_rows recorded_rows_runtime
open Minerva.Verification.Intuit.ClassificationTransport (Classifies Success)

theorem checker_call (history : recorded_rows.History) (target : intuit.model.Model)
    (world : Std.Usize) (mapping : Slice Std.Usize) (limits : intuit.error.Limits) :
    rows_transport history target world mapping limits =
      intuit.transport.Judgement.check_transport history.judgement target world mapping limits := by
  calc
    rows_transport history target world mapping limits =
        recorded_rows.History.check_transport history target world mapping limits := rfl
    _ = intuit.transport.Judgement.check_transport history.judgement target world mapping limits := rfl

theorem evaluation_classifies (owner : Owner) (snapshot : Snapshot)
    (closure before after : Slice Bool) (limits : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement)
    (contact : Protocol.EvaluationContact owner snapshot closure before after limits judgement) :
    Classifies judgement.query judgement.truth := by
  obtain ⟨subject, binding, _, query, _, _, evaluated⟩ := contact
  have classified : Classifies subject.query judgement.truth :=
    ⟨binding.checked.model.symm ▸ binding.checked.observation.model,
      binding.checked.query, evaluated.2.2.2.2⟩
  simpa only [query] using classified

theorem historical_call (historicalOwner : Owner) (history : recorded_rows.History)
    (closure before after : Slice Bool) (evaluationLimits : intuit.error.Limits)
    (contact : Protocol.EvaluationContact historicalOwner history.snapshot closure before after
      evaluationLimits history.judgement)
    (target : intuit.model.Model) (targetValid : Intuit.Model.Valid target)
    (world : Std.Usize) (mapping : Slice Std.Usize) (limits : intuit.error.Limits)
    (result : intuit.transport.TransportedClassification)
    (called : rows_transport history target world mapping limits = ok (.Ok result)) :
    Success history.judgement target world mapping limits result ∧
      Classifies result.target history.judgement.truth ∧
      result.origin.query = history.judgement.query ∧
      result.origin.work = history.judgement.work ∧
      result.target.model = target ∧ result.target.world = world ∧
      result.target.formula = history.judgement.query.formula := by
  have historical := evaluation_classifies historicalOwner history.snapshot closure before after evaluationLimits
    history.judgement contact
  obtain ⟨subject, binding, _, query, _, _, _⟩ := contact
  have sourceValid : Intuit.Model.Valid history.judgement.query.model := by
    simpa only [query] using (binding.checked.model.symm ▸ binding.checked.observation.model)
  have sourceChecked : Intuit.Query.Valid history.judgement.query := by
    simpa only [query] using binding.checked.query
  have checker : intuit.transport.Judgement.check_transport history.judgement target world mapping limits =
      ok (.Ok result) := by
    rw [← checker_call]
    exact called
  have success := Minerva.Verification.Intuit.ClassificationTransport.accepted_call
    history.judgement target world mapping limits result sourceValid sourceChecked targetValid checker
  have classified := Minerva.Verification.Intuit.ClassificationTransport.classifies
    history.judgement target world mapping limits result targetValid checker historical
  have queryFacts := (Intuit.Query.new_eq_ok_iff target history.judgement.query.formula world result.target).mp
    success.query
  exact ⟨success, classified, congrArg intuit.evaluate.Judgement.query success.origin,
    congrArg intuit.evaluate.Judgement.work success.origin, queryFacts.1.1,
    queryFacts.1.2.2.1, queryFacts.1.2.1⟩

theorem observed_transport (pending : Pending) (count : Nat) (receipts : List Receipt)
    (origin : Runtime.History pending.retained.owner count receipts)
    (closure before after : Slice Bool) (evaluationLimits : intuit.error.Limits)
    (contact : Protocol.EvaluationContact pending.retained.owner pending.snapshot closure before after
      evaluationLimits pending.judgement)
    (output updated : Slice Observation) (observationWork : Std.Usize)
    (returned : Continuation) (receipt : Receipt) (history : recorded_rows.History)
    (observed : rows_observe pending output observationWork =
      ok (.Observed returned receipt history, updated))
    (target : intuit.model.Model) (targetValid : Intuit.Model.Valid target)
    (world : Std.Usize) (mapping : Slice Std.Usize) (limits : intuit.error.Limits)
    (result : intuit.transport.TransportedClassification)
    (transported : rows_transport history target world mapping limits = ok (.Ok result)) :
    Runtime.History returned.owner (count + 1) (receipt :: receipts) ∧
      history.snapshot = pending.snapshot ∧ history.judgement = pending.judgement ∧
      history.receipt = receipt ∧
      Success pending.judgement target world mapping limits result ∧
      Classifies result.target pending.judgement.truth ∧
      result.origin.work = pending.judgement.work := by
  have retained := Protocol.observed_history pending count receipts origin output updated observationWork
    returned receipt history observed
  have historicalContact : Protocol.EvaluationContact pending.retained.owner history.snapshot
      closure before after evaluationLimits history.judgement := by
    simpa only [retained.2.1, retained.2.2.1] using contact
  have checked := historical_call pending.retained.owner history closure before after evaluationLimits
    historicalContact target targetValid world mapping limits result transported
  refine ⟨retained.1, retained.2.1, retained.2.2.1, retained.2.2.2.2.2, ?_⟩
  simpa only [retained.2.2.1] using
    (show Success history.judgement target world mapping limits result ∧
      Classifies result.target history.judgement.truth ∧ result.origin.work = history.judgement.work from
      ⟨checked.1, checked.2.1, checked.2.2.2.1⟩)

theorem stale_snapshot_refused (current : Continuation) (saved : Snapshot)
    (closure scratch : Slice Bool) (limits : RoundLimits)
    (stale : Snapshot.matches saved current.owner = ok false) :
    rows_prepare current saved closure scratch limits =
      ok (.Failed current .StaleSnapshot (Protocol.preparationUsage limits 0#usize 0#usize false false),
        closure, scratch) := by
  simp only [rows_prepare, Continuation.prepare, stale, bind_tc_ok, Bool.false_eq_true, ite_false]
  rfl

end Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.checker_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.checker_call
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.evaluation_classifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.evaluation_classifies
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.historical_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.historical_call
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.observed_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.observed_transport
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.stale_snapshot_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport.stale_snapshot_refused
