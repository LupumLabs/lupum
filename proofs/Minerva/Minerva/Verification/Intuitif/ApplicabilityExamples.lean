import Minerva.Verification.Intuitif.Applicability
import Minerva.Verification.Intuitif.ContinuationExamples

/-!
Actual generated contacts exercise applicability independently of fresh current
admission and selection. Countercases distinguish record, query and occurrence
identity. These examples supply no native reuse operation or open-world closure.
-/

namespace Minerva.Verification.Intuitif.ApplicabilityExamples

open Aeneas Aeneas.Std Result WP intuitif_capture
open Continuation Applicability ContinuationExamples

private theorem checked_contact (availability freshness replica : Bool) (state : runtime.State)
    (before : Slice Bool) (checked : CheckedRound availability freshness replica state before) :
    EvaluationContact checked.pending.snapshot checked.preparedClosure before checked.preparedScratch
      round.evaluation checked.pending.judgement := by
  have snapshotValid := (snapshot_checked _ _ checked.snapshot_run).1
  have facts := prepare_checked _ _ snapshotValid closure before checked.preparedClosure
    checked.preparedScratch round _ checked.prepare_run
  obtain ⟨_, _, _, snapshotSame, _, contact, _, _, _, _⟩ := facts
  rw [checked.snapshot_same, checked.judgement_same]
  simpa only [snapshotSame] using contact

/-- Current construction needs no evaluation; the current Replica proposal is separately freshly checked. -/
theorem false_primary_current_replica (availability freshness : Bool)
    (negative : (availability && freshness) = false) :
    ∃ first : PrimaryRun availability freshness true,
      ∃ current after,
        ConstructionContact (snapshot ⟨some false, none⟩) closure after limits current ∧
        Applicable first.checked.pending.judgement current.query ∧
        EvaluationContact first.checked.pending.snapshot first.checked.preparedClosure scratch
          first.checked.preparedScratch round.evaluation first.checked.pending.judgement ∧
        pending_observe first.checked.pending output =
          ok (.Observed (value availability freshness true ⟨some false, none⟩)
            ⟨.Primary, false⟩ first.history, first.observedOutput) ∧
        ∃ second : ReplicaRun availability freshness true first.checked.selectedScratch,
          prepared_step second.checked.prepared second.checked.preparedScratch =
            ok (.Selected second.checked.pending, second.checked.selectedScratch) ∧
          second.checked.pending.retained = value availability freshness true ⟨some false, none⟩ ∧
          second.checked.pending.action = .Replica ∧ second.checked.pending.selection.index = 0#usize ∧
          second.checked.pending.selection.catalog.probes.val = [⟨0#usize, 2#usize⟩] ∧
          second.checked.pending.selection.witness.values.val = [false, true] ∧
          second.checked.pending.selection.usage = ⟨1#usize, 9#usize⟩ ∧
          current.query = second.checked.pending.selection.witness.subject.query ∧
          first.history.selection.catalog.probes.val ≠ second.checked.pending.selection.catalog.probes.val := by
  obtain ⟨first⟩ := primary_run availability freshness true
  obtain ⟨current, after, constructed⟩ := construction_run (⟨some false, none⟩ : runtime.State)
  have origin := checked_contact availability freshness true _ scratch first.checked
  have observed := first.observe_run
  rw [negative] at observed
  have currentSnap : continuation_snapshot (value availability freshness true ⟨some false, none⟩) =
      ok (snapshot ⟨some false, none⟩) := by
    simp only [continuation_snapshot, continuation.Continuation.snapshot, value, owner,
      runtime.Owner.impl.state, bind_tc_ok]
    rw [show runtime.State.valuation (⟨some false, none⟩ : runtime.State) =
      ok (valuation ⟨some false, none⟩) from valuation_exact _]
    rfl
  have transported := observed_false_applicable first.checked.pending first.checked.valid
    first.checked.preparedClosure scratch first.checked.preparedScratch round.evaluation origin
    output first.observedOutput _ ⟨.Primary, false⟩ first.history observed rfl
    (snapshot ⟨some false, none⟩) currentSnap closure after limits current constructed
  have capacity : 3 ≤ first.checked.selectedScratch.val.length := by rw [first.checked.frame.1]; decide
  obtain ⟨second⟩ := replica_run availability freshness true first.checked.selectedScratch capacity
  have currentValid := (snapshot_checked _ _ currentSnap).1
  have equal := query_equal (snapshot ⟨some false, none⟩) second.checked.pending.snapshot
    currentValid second.checked.valid.snapshot current second.checked.pending.selection.catalog.subject
    transported.2.1 second.checked.valid.bound (by rw [second.checked.snapshot_same])
  have profiles : second.checked.pending.selection.catalog.probes.val = [⟨0#usize, 2#usize⟩] := by
    rw [second.checked.valid.offers, second.checked.retained]
    rfl
  have historical : first.history.selection.catalog.probes.val = [⟨0#usize, 0#usize⟩, ⟨0#usize, 2#usize⟩] := by
    rw [first.history_selection, first.checked.valid.offers, first.checked.retained]
    rfl
  refine ⟨first, current, after, constructed, transported.1, origin, observed, second,
    second.checked.probe_run, second.checked.retained, second.checked.action, second.checked.index,
    profiles, ?_, second.checked.charged, ?_, ?_⟩
  · simpa only [Option.isNone_some, Bool.false_eq_true, ite_false] using second.checked.profile
  · rw [second.checked.valid.subject]
    exact equal
  · rw [historical, profiles]
    intro same
    have counts := congrArg List.length same
    simp at counts

/-- Recording false preserves valuation but consumes policy eligibility. -/
theorem false_primary_policy_boundary :
    valuation (⟨none, none⟩ : runtime.State) = valuation ⟨some false, none⟩ ∧
      offeredProbes (⟨none, none⟩ : runtime.State) ≠ offeredProbes ⟨some false, none⟩ ∧
      ¬Eligible ⟨some false, none⟩ .Primary ∧ Eligible ⟨some false, none⟩ .Replica := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro same
    have counts := congrArg List.length same
    change 2 = 1 at counts
    omega
  · simp [Eligible, Runtime.recorded]
  · rfl

theorem ineligible_true_overwrite :
    ¬Eligible (⟨some true, none⟩ : runtime.State) .Primary ∧
      valuation (updateState ⟨some true, none⟩ .Primary false) ≠ valuation ⟨some true, none⟩ := by
  refine ⟨by simp [Eligible, Runtime.recorded], ?_⟩
  intro same
  have values := congrArg (fun values => values.val.getD 0 false) same
  change false = true at values
  cases values

/-- Equal values alone cannot license changed evaluator inputs. -/
theorem changed_input_rejected (origin : intuit.evaluate.Judgement) (current : intuit.query.Query)
    (different : origin.query.model.frame ≠ current.model.frame ∨
      origin.query.model.atoms ≠ current.model.atoms ∨
      origin.query.model.values ≠ current.model.values ∨
      origin.query.formula ≠ current.formula ∨
      origin.query.world ≠ current.world ∨ origin.query.cells ≠ current.cells) :
    ¬Applicable origin current := by
  intro applicable
  have same := applicable.query
  rw [same] at different
  simp at different

private def changedProgram (query : intuit.query.Query) : intuit.query.Query :=
  { query with formula := { query.formula with nodes := ⟨[.Atom 0#usize], by scalar_tac⟩ }, cells := 1#usize }

theorem same_values_changed_program (origin : intuit.evaluate.Judgement)
    (snapshot : continuation.Snapshot) (subject : intuit.frontier.FrontierQuery)
    (bound : QueryBinding snapshot subject) (query : origin.query = subject.query) :
    origin.query.model.values = (changedProgram origin.query).model.values ∧
      ¬Applicable origin (changedProgram origin.query) := by
  refine ⟨rfl, ?_⟩
  intro applicable
  have cells := congrArg (fun query => query.cells.val) applicable.query
  change origin.query.cells.val = 1 at cells
  have original : origin.query.cells.val = 3 := by rw [query]; exact bound.cells
  omega

/-- An old selected occurrence remains historical even when its query stays applicable. -/
theorem historical_action_ineligible (pending : continuation.Pending) (output updated : Slice Bool)
    (returned : continuation.Continuation) (receipt : runtime.Receipt) (history : continuation.History)
    (observed : pending_observe pending output = ok (.Observed returned receipt history, updated)) :
    history.selection = pending.selection ∧ history.action = pending.action ∧
      ¬Eligible returned.owner.state history.action := by
  have facts := observe_checked pending output updated _ observed
  have state := facts.2.2.2.1
  have same := facts.2.2.2.2.2.2
  rw [same]
  refine ⟨rfl, rfl, ?_⟩
  rw [state]
  cases pending.action <;> simp [Eligible, Runtime.recorded, updateState]

/-- A refusal creates no observation endpoint and retains the actual origin contact. -/
theorem refusal_retains_contact (pending : continuation.Pending) (snapshotClosure before after : Slice Bool)
    (limits : intuit.error.Limits)
    (contact : EvaluationContact pending.snapshot snapshotClosure before after limits pending.judgement)
    (output updated : Slice Bool) (returned : continuation.Pending) (required available : Std.Usize)
    (refused : pending_observe pending output = ok (.Refused returned (.Storage required available), updated)) :
    returned = pending ∧ updated = output ∧
      EvaluationContact returned.snapshot snapshotClosure before after limits returned.judgement ∧
      returned.usage = pending.usage ∧ returned.selection = pending.selection ∧
      ¬∃ next receipt history, pending_observe pending output = ok (.Observed next receipt history, updated) := by
  have facts := observe_checked pending output updated _ refused
  obtain ⟨_, same, _, _, _, unchanged⟩ := facts
  refine ⟨same, unchanged, ?_, by rw [same], by rw [same], ?_⟩
  · simpa only [same] using contact
  · rintro ⟨next, receipt, history, observed⟩
    have impossible := Result.ok.inj (refused.symm.trans observed)
    cases impossible

private def short : Slice Bool := ⟨[true], by scalar_tac⟩

/-- Actual capacity refusal and retry use the same paid pending occurrence. -/
theorem capacity_refusal_retry :
    ∃ first : PrimaryRun false true true,
      EvaluationContact first.checked.pending.snapshot first.checked.preparedClosure scratch
        first.checked.preparedScratch round.evaluation first.checked.pending.judgement ∧
      pending_observe first.checked.pending short =
        ok (.Refused first.checked.pending (.Storage 2#usize 1#usize), short) ∧
      pending_observe first.checked.pending output =
        ok (.Observed (value false true true ⟨some false, none⟩) ⟨.Primary, false⟩ first.history,
          first.observedOutput) := by
  obtain ⟨first⟩ := primary_run false true true
  have action : first.checked.pending.action = .Primary := first.checked.action
  have refused : pending_observe first.checked.pending short =
      ok (.Refused first.checked.pending (.Storage 2#usize 1#usize), short) := by
    have generic : pending_observe first.checked.pending short =
        ok (.Refused first.checked.pending
          (.Storage (Runtime.required first.checked.pending.action) (Slice.len short)), short) := by
      unfold pending_observe continuation.Pending.observe
      rw [show runtime.Owner.observe first.checked.pending.retained.owner first.checked.pending.action short =
        ok (.Refused first.checked.pending.retained.owner
          (.Storage (Runtime.required first.checked.pending.action) (Slice.len short)), short)
        from Runtime.refusal first.checked.pending.retained.owner first.checked.pending.action short
          (by simp [action, Runtime.required, short])]
      simp only [bind_tc_ok, continuation.Continuation.new]
      cases first.checked.pending
      rfl
    simpa only [action, Runtime.required, show Slice.len short = 1#usize from rfl] using generic
  exact ⟨first, checked_contact false true true _ scratch first.checked, refused, first.observe_run⟩

/-- Two false observations consume the offers, while the finite classification and open row persist. -/
theorem both_false_applicable_local_stop :
    ∃ first : PrimaryRun false true false,
      ∃ second : ReplicaRun false true false first.checked.selectedScratch,
        ∃ judgement afterClosure afterScratch current constructedClosure,
          ConstructionContact (snapshot ⟨some false, some false⟩) closure constructedClosure limits current ∧
          Applicable first.checked.pending.judgement current.query ∧
          pending_observe second.checked.pending output =
            ok (.Observed (value false true false ⟨some false, some false⟩) ⟨.Replica, false⟩
              second.history, second.observedOutput) ∧
          continuation_prepare (value false true false ⟨some false, some false⟩)
            (snapshot ⟨some false, some false⟩) closure second.checked.selectedScratch round =
            ok (.NoOffers (value false true false ⟨some false, some false⟩) judgement
              ⟨4#usize, 64#usize, some 64#usize, none⟩, afterClosure, afterScratch) ∧
          judgement.truth = .NegationForced ∧ offeredProbes (⟨some false, some false⟩ : runtime.State) = [] ∧
          (snapshot ⟨some false, some false⟩).prefixes.val = [⟨0#usize, false⟩] := by
  obtain ⟨first, second, judgement, afterClosure, afterScratch, observed, linked, snap, prepared,
    negative, worlds, access, values, openRow, exhausted⟩ := both_false_nooffers false true rfl
  obtain ⟨current, constructedClosure, constructed⟩ := construction_run (⟨some false, some false⟩ : runtime.State)
  have currentValid := (snapshot_checked _ _ snap).1
  have bound := (construction_binding _ currentValid _ _ _ _ constructed).1
  have equal := query_equal first.checked.pending.snapshot (snapshot ⟨some false, some false⟩)
    first.checked.valid.snapshot currentValid first.checked.pending.selection.catalog.subject current
    first.checked.valid.bound bound (by rw [first.checked.snapshot_same]; rfl)
  have origin := checked_contact false true false _ scratch first.checked
  have applicable := applicable_of_equal _ _ _ _ _ _ current.query origin (first.checked.valid.query.trans equal)
  exact ⟨first, second, judgement, afterClosure, afterScratch, current, constructedClosure,
    constructed, applicable, second.observe_run, prepared, negative, exhausted, openRow⟩

end Minerva.Verification.Intuitif.ApplicabilityExamples

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.false_primary_current_replica' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.false_primary_current_replica

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.false_primary_policy_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.false_primary_policy_boundary

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.ineligible_true_overwrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.ineligible_true_overwrite

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.changed_input_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.changed_input_rejected

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.same_values_changed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.same_values_changed_program

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.historical_action_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.historical_action_ineligible

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.refusal_retains_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.refusal_retains_contact

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.capacity_refusal_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.capacity_refusal_retry

/-- info: 'Minerva.Verification.Intuitif.ApplicabilityExamples.both_false_applicable_local_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.ApplicabilityExamples.both_false_applicable_local_stop
