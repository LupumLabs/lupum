import Minerva.Verification.Intuitif.NativeApplicability
import Minerva.Verification.Intuitif.NativeApplicabilityChecks

/-!
Total correspondence for the actual settled applicability preparation root.
Contacts record equations for the reached constructor, comparison, admission
and search phases and the actual returned closure. Current classification comes from the actual
historical evaluator and false observation. These contracts concern extracted
values and effects, not compiler, borrow-checker or external-state adequacy.
-/

noncomputable section

namespace Minerva.Verification.Intuitif.NativeApplicabilityPreparation

open Aeneas Aeneas.Std Result WP intuitif_capture
open Continuation NativeApplicability

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def Licensed (settled : continuation.Settled) : Prop :=
  (settled.history.snapshot.state.primary = none ∧ settled.history.snapshot.state.replica = none) ∧
    settled.history.action = .Primary ∧
    (settled.retained.owner.state.primary = some false ∧ settled.retained.owner.state.replica = none) ∧
    Runtime.recorded settled.retained.owner.state settled.receipt.observation = some settled.receipt.value ∧
    settled.history.judgement.truth ≠ .Forced

def nativeUsage (limits : continuation.RoundLimits) (calls : Std.Usize)
    (admitted : Bool) : continuation.PreparationUsage :=
  preparationUsage limits calls false admitted

/-- Comparison equations are recorded only for groups already charged. -/
def ChecksThrough (groups : Nat) (origin current : intuit.query.Query)
    (oldSnapshot currentSnapshot : continuation.Snapshot) : Prop :=
  (3 ≤ groups → continuation.query_metadata_matches origin current = ok true) ∧
    (4 ≤ groups → continuation.query_access_matches origin current = ok true) ∧
    (5 ≤ groups → continuation.query_values_match origin current = ok true) ∧
    (6 ≤ groups → continuation.query_program_matches origin current = ok true) ∧
    (7 ≤ groups → continuation.snapshot_rows_match oldSnapshot currentSnapshot = ok true)

/-- Four constructor allowances precede an additional query-binding call.
Refusals record preceding success equations and the failed call's exact result. -/
inductive ConstructionRefusal (snapshot : continuation.Snapshot) (before : Slice Bool)
    (limits : intuit.error.Limits) : continuation.PreparationError → Std.Usize → Slice Bool → Prop where
  | rows {error}
      (actual : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
        (Array.to_slice snapshot.entries) limits = ok (.Err error)) :
      ConstructionRefusal snapshot before limits (.Rows error) 1#usize before
  | reachability {rows error after}
      (rowCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
        (Array.to_slice snapshot.entries) limits = ok (.Ok rows))
      (actual : intuit.reachability.Rows.reachability rows before limits = ok (.Err error, after)) :
      ConstructionRefusal snapshot before limits (.Reachability error) 2#usize after
  | valuation {rows reachability error after}
      (rowCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
        (Array.to_slice snapshot.entries) limits = ok (.Ok rows))
      (reachCall : intuit.reachability.Rows.reachability rows before limits = ok (.Ok reachability, after))
      (actual : intuit.presentation.Reachability.with_valuation reachability 2#usize
        (Array.to_slice snapshot.values) limits = ok (.Err error)) :
      ConstructionRefusal snapshot before limits (.Valuation error) 3#usize after
  | formula {rows reachability presentation error after}
      (rowCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
        (Array.to_slice snapshot.entries) limits = ok (.Ok rows))
      (reachCall : intuit.reachability.Rows.reachability rows before limits = ok (.Ok reachability, after))
      (valueCall : intuit.presentation.Reachability.with_valuation reachability 2#usize
        (Array.to_slice snapshot.values) limits = ok (.Ok presentation))
      (actual : intuit.formula.Formula.new 2#usize (Array.to_slice snapshot.nodes) limits = ok (.Err error)) :
      ConstructionRefusal snapshot before limits (.Formula error) 4#usize after
  | query {rows reachability presentation formula error after}
      (rowCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
        (Array.to_slice snapshot.entries) limits = ok (.Ok rows))
      (reachCall : intuit.reachability.Rows.reachability rows before limits = ok (.Ok reachability, after))
      (valueCall : intuit.presentation.Reachability.with_valuation reachability 2#usize
        (Array.to_slice snapshot.values) limits = ok (.Ok presentation))
      (formulaCall : intuit.formula.Formula.new 2#usize (Array.to_slice snapshot.nodes) limits = ok (.Ok formula))
      (actual : intuit.frontier.Presentation.frontier_query presentation formula 0#usize = ok (.Err error)) :
      ConstructionRefusal snapshot before limits (.Query error) 4#usize after

/-- Exhaustive phase contracts for returned values and reached call equations. -/
inductive PreparationContact (settled : continuation.Settled) (snapshot : continuation.Snapshot)
    (before : Slice Bool) (limits : continuation.RoundLimits) (allowance : Std.Usize) :
    continuation.ApplicablePrepareOutcome → Slice Bool → Prop where
  | transport_initial (empty : allowance.val = 0) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled .Transport (nativeUsage limits 0#usize false) ⟨allowance, 0#usize⟩) before
  | unlicensed (enough : 0 < allowance.val) (refused : ¬ Licensed settled) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled .NotLicensed (nativeUsage limits 0#usize false) ⟨allowance, 1#usize⟩) before
  | transport_freshness (licensed : Licensed settled) (empty : allowance.val = 1) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled .Transport (nativeUsage limits 0#usize false) ⟨allowance, 1#usize⟩) before
  | stale (licensed : Licensed settled) (enough : 2 ≤ allowance.val)
      (different : snapshot.state ≠ settled.retained.owner.state) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled (.Preparation .StaleSnapshot) (nativeUsage limits 0#usize false)
          ⟨allowance, 2#usize⟩) before
  | construction {error calls after} (licensed : Licensed settled)
      (enough : 2 ≤ allowance.val) (same : snapshot.state = settled.retained.owner.state)
      (actual : ConstructionRefusal snapshot before limits.construction error calls after) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled (.Preparation error) (nativeUsage limits calls false) ⟨allowance, 2#usize⟩) after
  | transport_query {groups subject after} (licensed : Licensed settled)
      (same : snapshot.state = settled.retained.owner.state) (lower : 2 ≤ groups.val) (upper : groups.val < 7)
      (empty : allowance = groups)
      (constructed : Applicability.ConstructionContact snapshot before after limits.construction subject)
      (checked : ChecksThrough groups.val settled.history.judgement.query subject.query
        settled.history.snapshot snapshot) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled .Transport (nativeUsage limits 4#usize false) ⟨allowance, groups⟩) after
  | admission {subject probes error after} (licensed : Licensed settled)
      (same : snapshot.state = settled.retained.owner.state) (enough : 7 ≤ allowance.val)
      (constructed : Applicability.ConstructionContact snapshot before after limits.construction subject)
      (checked : ChecksThrough 7 settled.history.judgement.query subject.query settled.history.snapshot snapshot)
      (probeCall : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe)) snapshot.probes
        ⟨1#usize, 2#usize⟩ = ok probes)
      (probesExact : probes.val = [⟨0#usize, 2#usize⟩])
      (actual : intuitif.catalog.Catalog.new subject probes (Array.to_slice snapshot.profiles)
        limits.admission = ok (.Err error)) :
      PreparationContact settled snapshot before limits allowance
        (.Failed settled (.Preparation (.Admission error)) (nativeUsage limits 4#usize true)
          ⟨allowance, 7#usize⟩) after
  | ready {subject probes catalog search after} (licensed : Licensed settled)
      (same : snapshot.state = settled.retained.owner.state) (enough : 7 ≤ allowance.val)
      (constructed : Applicability.ConstructionContact snapshot before after limits.construction subject)
      (checked : ChecksThrough 7 settled.history.judgement.query subject.query settled.history.snapshot snapshot)
      (probeCall : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe)) snapshot.probes
        ⟨1#usize, 2#usize⟩ = ok probes)
      (probesExact : probes.val = [⟨0#usize, 2#usize⟩])
      (admitted : intuitif.catalog.Catalog.new subject probes (Array.to_slice snapshot.profiles)
        limits.admission = ok (.Ok catalog))
      (searchCall : intuitif.select.Catalog.search catalog limits.checker limits.search_work = ok search)
      (valid : ApplicablePreparedValid
        ⟨settled, snapshot, subject.query, nativeUsage limits 4#usize true, ⟨allowance, 7#usize⟩, search⟩)
      (configuration : search.check_limits = limits.checker ∧ search.work = limits.search_work ∧
        search.usage = ⟨0#usize, 0#usize⟩) :
      PreparationContact settled snapshot before limits allowance
        (.Ready ⟨settled, snapshot, subject.query, nativeUsage limits 4#usize true,
          ⟨allowance, 7#usize⟩, search⟩) after

structure PreparationFacts (settled : continuation.Settled) (snapshot : continuation.Snapshot)
    (before : Slice Bool) (limits : continuation.RoundLimits) (allowance : Std.Usize)
    (answer : continuation.ApplicablePrepareOutcome) (after : Slice Bool) : Prop where
  closure : Intuit.Preserves before after 0 1
  contact : PreparationContact settled snapshot before limits allowance answer after

private theorem add_exact (left right result : Std.Usize)
    (amount : result.val = left.val + right.val) : left + right = ok result := by
  obtain ⟨returned, actual, added⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have same : returned = result := by scalar_tac
  simpa only [same] using actual

private theorem spend_step (allowance count next : Std.Usize)
    (successor : next.val = count.val + 1) :
    continuation.TransportUsage.spend ⟨allowance, count⟩ =
      if count < allowance then ok (true, ⟨allowance, next⟩) else ok (false, ⟨allowance, count⟩) := by
  have increment : count + 1#usize = ok next := add_exact _ _ _ (by simpa using successor)
  unfold continuation.TransportUsage.spend
  by_cases less : count < allowance
  · have notGe : ¬ count ≥ allowance := by scalar_tac
    simp only [less, notGe, ite_false, ite_true, increment, bind_tc_ok]
  · have ge : count ≥ allowance := by scalar_tac
    simp only [less, ge, ite_false, ite_true]

private theorem initial_exact (state : runtime.State) :
    continuation.initial_record state = ok (decide (state.primary = none ∧ state.replica = none)) := by
  cases primary : state.primary <;> cases replica : state.replica <;>
    simp [continuation.initial_record, primary, replica]

private theorem false_primary_exact (state : runtime.State) :
    continuation.false_primary_record state = ok (decide (state.primary = some false ∧ state.replica = none)) := by
  cases primary : state.primary with
  | none => simp [continuation.false_primary_record, primary]
  | some value =>
    cases value <;> cases replica : state.replica <;>
      simp [continuation.false_primary_record, primary, replica]

private theorem primary_exact (action : runtime.Observation) :
    continuation.primary_action action = ok (decide (action = .Primary)) := by
  cases action <;> simp [continuation.primary_action]

private theorem validate_exact (receipt : runtime.Receipt) (state : runtime.State) :
    runtime.Receipt.validate receipt state =
      ok (decide (Runtime.recorded state receipt.observation = some receipt.value)) := by
  cases receipt with
  | mk observation value =>
    cases observation <;> cases primary : state.primary <;> cases replica : state.replica <;>
      simp [runtime.Receipt.validate, Runtime.recorded, primary, replica]

private theorem forced_exact (judgement : intuit.evaluate.Judgement) :
    intuit.evaluate.Judgement.is_forced judgement = ok (decide (judgement.truth = .Forced)) := by
  cases truth : judgement.truth <;> simp [intuit.evaluate.Judgement.is_forced, truth]

private theorem license_gate {α : Type} (settled : continuation.Settled) (yes no : Result α) :
    (if settled.history.snapshot.state.primary = none ∧ settled.history.snapshot.state.replica = none then
      if settled.history.action = .Primary then
        if settled.retained.owner.state.primary = some false ∧ settled.retained.owner.state.replica = none then
          if Runtime.recorded settled.retained.owner.state settled.receipt.observation = some settled.receipt.value then
            if settled.history.judgement.truth = .Forced then no else yes
          else no
        else no
      else no
    else no) = if Licensed settled then yes else no := by
  unfold Licensed
  by_cases first : settled.history.snapshot.state.primary = none ∧ settled.history.snapshot.state.replica = none
  · by_cases action : settled.history.action = .Primary
    · by_cases after : settled.retained.owner.state.primary = some false ∧ settled.retained.owner.state.replica = none
      · by_cases receipt : Runtime.recorded settled.retained.owner.state settled.receipt.observation = some settled.receipt.value
        · by_cases truth : settled.history.judgement.truth = .Forced <;> simp [first, action, after, receipt, truth]
        · simp [first, action, after, receipt]
      · simp [first, action, after]
    · simp [first, action]
  · simp [first]

private theorem through_of_all (groups : Nat) (origin current : intuit.query.Query)
    (oldSnapshot snapshot : continuation.Snapshot)
    (all : continuation.query_metadata_matches origin current = ok true ∧
      continuation.query_access_matches origin current = ok true ∧
      continuation.query_values_match origin current = ok true ∧
      continuation.query_program_matches origin current = ok true ∧
      continuation.snapshot_rows_match oldSnapshot snapshot = ok true) :
    ChecksThrough groups origin current oldSnapshot snapshot :=
  ⟨fun _ => all.1, fun _ => all.2.1, fun _ => all.2.2.1, fun _ => all.2.2.2.1, fun _ => all.2.2.2.2⟩

/-- Actual false Primary preserves valuation; complete checks transport old classification. -/
theorem licensed_current (settled : continuation.Settled) (origin : SettledValid settled)
    (licensed : Licensed settled) (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot)
    (same : snapshot.state = settled.retained.owner.state) (before after : Slice Bool)
    (limits : intuit.error.Limits) (subject : intuit.frontier.FrontierQuery)
    (constructed : Applicability.ConstructionContact snapshot before after limits subject) :
    QueryBinding snapshot subject ∧
    (continuation.query_metadata_matches settled.history.judgement.query subject.query = ok true ∧
      continuation.query_access_matches settled.history.judgement.query subject.query = ok true ∧
      continuation.query_values_match settled.history.judgement.query subject.query = ok true ∧
      continuation.query_program_matches settled.history.judgement.query subject.query = ok true ∧
      continuation.snapshot_rows_match settled.history.snapshot snapshot = ok true) ∧
    Applicability.Applicable settled.history.judgement subject.query := by
  obtain ⟨pending, oldClosure, oldBefore, oldAfter, oldLimits, output, updated,
    pendingValid, evaluated, observed, observation, historySnapshot, historyJudgement,
    historyUsage, historySelection, historyAction, historyAfter⟩ := settled_origin settled origin
  have currentBound := (Applicability.construction_binding snapshot valid before after limits subject constructed).1
  have action : pending.action = .Primary := historyAction.symm.trans licensed.2.1
  have state := observation.2.2.2.1
  have negative : settled.receipt.value = false := by
    have primary := congrArg runtime.State.primary state
    rw [action] at primary
    simp only [updateState] at primary
    exact Option.some.inj (primary.symm.trans licensed.2.2.1.1)
  have values : pending.snapshot.values = snapshot.values := by
    rw [pendingValid.snapshot.values, valid.values, pendingValid.state, same, state, negative]
    exact (Applicability.eligible_false_valuation _ _ pendingValid.eligible).symm
  obtain ⟨oldSubject, oldBound, oldQuery, oldRun, oldOutcome, oldStorage⟩ := evaluated
  have checked := NativeApplicabilityChecks.canonical_checks pending.snapshot snapshot
    pendingValid.snapshot valid oldSubject subject oldBound currentBound values
  have checks : continuation.query_metadata_matches settled.history.judgement.query subject.query = ok true ∧
      continuation.query_access_matches settled.history.judgement.query subject.query = ok true ∧
      continuation.query_values_match settled.history.judgement.query subject.query = ok true ∧
      continuation.query_program_matches settled.history.judgement.query subject.query = ok true ∧
      continuation.snapshot_rows_match settled.history.snapshot snapshot = ok true := by
    simpa only [historySnapshot, historyJudgement, oldQuery] using checked
  have equal := NativeApplicabilityChecks.query_equal_of_checks _ _ checks.1 checks.2.1
    checks.2.2.1 checks.2.2.2.1
  refine ⟨currentBound, checks, ?_⟩
  rw [historyJudgement] at equal ⊢
  exact Applicability.applicable_of_equal pending.snapshot oldClosure oldBefore oldAfter oldLimits
    pending.judgement subject.query ⟨oldSubject, oldBound, oldQuery, oldRun, oldOutcome, oldStorage⟩ equal

private theorem replica_range (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) :
    ∃ probes, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice intuitif.catalog.Probe)) snapshot.probes
      ⟨1#usize, 2#usize⟩ = ok probes ∧ probes.val = [⟨0#usize, 2#usize⟩] := by
  rw [Array.index_SliceIndexRangeUsizeSlice]
  obtain ⟨probes, actual, contents, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (s := Array.to_slice snapshot.probes) ⟨1#usize, 2#usize⟩ (by decide) (by simp))
  refine ⟨probes, actual, ?_⟩
  simpa [valid.probes, Array.to_slice, continuation.PROBES, Array.make, List.slice] using contents

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem prepare_run (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot)
    (closure : Slice Bool) (limits : continuation.RoundLimits) (allowance : Std.Usize) :
    ∃ answer after, settled_prepare_applicable settled snapshot closure limits allowance = ok (answer, after) ∧
      PreparationFacts settled snapshot closure limits allowance answer after := by
  unfold settled_prepare_applicable continuation.Settled.prepare_applicable
  rw [spend_step allowance 0#usize 1#usize (by decide)]
  by_cases first : 0#usize < allowance
  · simp only [first, ite_true, bind_tc_ok, uncurry, continuation.Continuation.state,
      runtime.Owner.impl.state, initial_exact, primary_exact, false_primary_exact, validate_exact,
      forced_exact, decide_eq_true_eq]
    rw [license_gate]
    by_cases licensed : Licensed settled
    · simp only [licensed, ite_true]
      rw [spend_step allowance 1#usize 2#usize (by decide)]
      by_cases second : 1#usize < allowance
      · simp only [second, ite_true, bind_tc_ok, uncurry]
        have enough : 2 ≤ allowance.val := by scalar_tac
        by_cases same : snapshot.state = settled.retained.owner.state
        · have matching := (matches_exact snapshot settled.retained.owner.state).mpr same
          simp only [matching, bind_tc_ok, ite_true, lift]
          obtain ⟨rowsAnswer, rowCall, rowChecked⟩ := Intuit.Rows.construct
            (Array.to_slice snapshot.prefixes) (Array.to_slice snapshot.entries) limits.construction
          rw [rowCall]
          simp only [bind_tc_ok]
          cases rowsAnswer with
          | Err error =>
            exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _,
              PreparationContact.construction licensed enough same (ConstructionRefusal.rows rowCall)⟩
          | Ok rows =>
            try simp only []
            have rowsValid : Intuit.Rows.Valid rows := rowChecked.1 ▸ rowChecked.2.2.2.1
            have rowsLength : rows.prefixes.val.length = 1 := by
              rw [rowChecked.1, valid.prefixes]
              simp [Array.to_slice, continuation.PREFIXES, Array.make]
            obtain ⟨⟨reachAnswer, afterClosure⟩, reachCall, closureFrame, _, reachChecked⟩ :=
              Intuit.Reachability.Construction.construct rows rowsValid closure limits.construction
            rw [reachCall]
            simp only [bind_tc_ok, uncurry]
            have frame : Intuit.Preserves closure afterClosure 0 1 := by
              simpa only [rowsLength] using closureFrame
            cases reachAnswer with
            | Err error =>
              exact ⟨_, _, rfl, frame, PreparationContact.construction licensed enough same
                (ConstructionRefusal.reachability rowCall reachCall)⟩
            | Ok reachability =>
              try simp only []
              have built := reachChecked.2
              obtain ⟨reachRowsValid, selfBuilt⟩ := Intuit.Presentation.built_self built
              obtain ⟨valueAnswer, valueCall, valueChecked⟩ := Intuit.Presentation.construct
                reachability reachRowsValid selfBuilt 2#usize (Array.to_slice snapshot.values) limits.construction
              rw [valueCall]
              simp only [bind_tc_ok]
              cases valueAnswer with
              | Err error =>
                exact ⟨_, _, rfl, frame, PreparationContact.construction licensed enough same
                  (ConstructionRefusal.valuation rowCall reachCall valueCall)⟩
              | Ok presentation =>
                try simp only []
                obtain ⟨formulaAnswer, formulaCall, formulaChecked⟩ := Intuit.Formula.construct
                  2#usize (Array.to_slice snapshot.nodes) limits.construction
                rw [formulaCall]
                simp only [bind_tc_ok]
                cases formulaAnswer with
                | Err error =>
                  exact ⟨_, _, rfl, frame, PreparationContact.construction licensed enough same
                    (ConstructionRefusal.formula rowCall reachCall valueCall formulaCall)⟩
                | Ok formula =>
                  try simp only []
                  have nodesValid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
                    simpa only [formulaChecked.1] using formulaChecked.2.2.2.2.1
                  have nonempty : formula.nodes.val.length ≠ 0 := by
                    simpa only [formulaChecked.1] using formulaChecked.2.2.2.1
                  obtain ⟨queryAnswer, queryCall, queryChecked⟩ := Intuit.Frontier.Query.construct
                    presentation valueChecked.2.1 formula nodesValid nonempty 0#usize
                  rw [queryCall]
                  simp only [bind_tc_ok]
                  cases queryAnswer with
                  | Err error =>
                    exact ⟨_, _, rfl, frame, PreparationContact.construction licensed enough same
                      (ConstructionRefusal.query rowCall reachCall valueCall formulaCall queryCall)⟩
                  | Ok subject =>
                    try simp only []
                    have constructed : Applicability.ConstructionContact snapshot closure afterClosure
                        limits.construction subject :=
                      ⟨rows, reachability, presentation, formula, rowCall, reachCall, valueCall, formulaCall, queryCall⟩
                    obtain ⟨bound, checks, applicable⟩ := licensed_current settled origin licensed
                      snapshot valid same closure afterClosure limits.construction subject constructed
                    simp only [intuit.evaluate.Judgement.impl.query, intuit.frontier.FrontierQuery.impl.query,
                      bind_tc_ok]
                    rw [spend_step allowance 2#usize 3#usize (by decide)]
                    by_cases third : 2#usize < allowance
                    · simp only [third, ite_true, bind_tc_ok, uncurry, checks.1]
                      rw [spend_step allowance 3#usize 4#usize (by decide)]
                      by_cases fourth : 3#usize < allowance
                      · simp only [fourth, ite_true, bind_tc_ok, uncurry, checks.2.1]
                        rw [spend_step allowance 4#usize 5#usize (by decide)]
                        by_cases fifth : 4#usize < allowance
                        · simp only [fifth, ite_true, bind_tc_ok, uncurry, checks.2.2.1]
                          rw [spend_step allowance 5#usize 6#usize (by decide)]
                          by_cases sixth : 5#usize < allowance
                          · simp only [sixth, ite_true, bind_tc_ok, uncurry, checks.2.2.2.1]
                            rw [spend_step allowance 6#usize 7#usize (by decide)]
                            by_cases seventh : 6#usize < allowance
                            · simp only [seventh, ite_true, bind_tc_ok, uncurry, checks.2.2.2.2]
                              have allEnough : 7 ≤ allowance.val := by scalar_tac
                              obtain ⟨probes, probeCall, probesExact⟩ := replica_range snapshot valid
                              rw [probeCall]
                              simp only [bind_tc_ok]
                              obtain ⟨catalogAnswer, catalogCall, catalogChecked⟩ := Admission.run subject probes
                                (Array.to_slice snapshot.profiles) limits.admission
                              change intuitif.catalog.Catalog.new subject probes (Array.to_slice snapshot.profiles)
                                limits.admission = _ at catalogCall
                              rw [catalogCall]
                              simp only [bind_tc_ok]
                              cases catalogAnswer with
                              | Err error =>
                                exact ⟨_, _, rfl, frame, PreparationContact.admission licensed same allEnough
                                  constructed (through_of_all 7 _ _ _ _ checks) probeCall probesExact catalogCall⟩
                              | Ok catalog =>
                                try simp only []
                                obtain ⟨search, searchCall, searchValid, catalogSame, limitsSame, workSame, usageSame⟩ :=
                                  Selection.start catalog catalogChecked.2.2
                                    (by simpa only [catalogChecked.1] using bound.valid) limits.checker limits.search_work
                                change intuitif.select.Catalog.search catalog limits.checker limits.search_work = _ at searchCall
                                rw [searchCall]
                                simp only [bind_tc_ok]
                                have preparedValid : ApplicablePreparedValid
                                    ⟨settled, snapshot, subject.query, nativeUsage limits 4#usize true,
                                      ⟨allowance, 7#usize⟩, search⟩ := by
                                  refine ⟨origin, valid, same, ?_, ?_, applicable, ?_, searchValid, ?_, ?_,
                                    licensed.2.2.1.2, rfl⟩
                                  · simpa only [catalogSame, catalogChecked.1] using bound
                                  · simp only [catalogSame, catalogChecked.1]
                                  · refine ⟨closure, afterClosure, limits.construction, ?_⟩
                                    simpa only [catalogSame, catalogChecked.1] using constructed
                                  · simp only [catalogSame, catalogChecked.1, probesExact]
                                  · simp only [catalogSame, catalogChecked.1]
                                exact ⟨_, _, rfl, frame, PreparationContact.ready licensed same allEnough constructed
                                  (through_of_all 7 _ _ _ _ checks) probeCall probesExact catalogCall searchCall preparedValid
                                  ⟨limitsSame, workSame, usageSame⟩⟩
                            · simp only [seventh, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
                              exact ⟨_, _, rfl, frame, PreparationContact.transport_query licensed same (by decide)
                                (by decide) (by scalar_tac) constructed (through_of_all 6 _ _ _ _ checks)⟩
                          · simp only [sixth, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
                            exact ⟨_, _, rfl, frame, PreparationContact.transport_query licensed same (by decide)
                              (by decide) (by scalar_tac) constructed (through_of_all 5 _ _ _ _ checks)⟩
                        · simp only [fifth, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
                          exact ⟨_, _, rfl, frame, PreparationContact.transport_query licensed same (by decide)
                            (by decide) (by scalar_tac) constructed (through_of_all 4 _ _ _ _ checks)⟩
                      · simp only [fourth, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
                        exact ⟨_, _, rfl, frame, PreparationContact.transport_query licensed same (by decide)
                          (by decide) (by scalar_tac) constructed (through_of_all 3 _ _ _ _ checks)⟩
                    · simp only [third, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
                      exact ⟨_, _, rfl, frame, PreparationContact.transport_query licensed same (by decide)
                        (by decide) (by scalar_tac) constructed (through_of_all 2 _ _ _ _ checks)⟩
        · have mismatch := matches_false snapshot settled.retained.owner.state same
          simp only [mismatch, bind_tc_ok, Bool.false_eq_true, ite_false]
          exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _, PreparationContact.stale licensed enough same⟩
      · simp only [second, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
        exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _,
          PreparationContact.transport_freshness licensed (by scalar_tac)⟩
    · simp only [licensed, ite_false]
      exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _, PreparationContact.unlicensed (by scalar_tac) licensed⟩
  · simp only [first, ite_false, bind_tc_ok, uncurry, Bool.false_eq_true]
    exact ⟨_, _, rfl, Intuit.preserves_refl _ _ _, PreparationContact.transport_initial (by scalar_tac)⟩

theorem prepare_checked (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) (before after : Slice Bool)
    (limits : continuation.RoundLimits) (allowance : Std.Usize) (answer : continuation.ApplicablePrepareOutcome)
    (actual : settled_prepare_applicable settled snapshot before limits allowance = ok (answer, after)) :
    PreparationFacts settled snapshot before limits allowance answer after := by
  obtain ⟨returned, updated, run, checked⟩ := prepare_run settled origin snapshot valid before limits allowance
  cases Result.ok.inj (run.symm.trans actual)
  exact checked

theorem ready_checked (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) (before after : Slice Bool)
    (limits : continuation.RoundLimits) (allowance : Std.Usize) (prepared : continuation.ApplicablePrepared)
    (actual : settled_prepare_applicable settled snapshot before limits allowance = ok (.Ready prepared, after)) :
    ApplicablePreparedValid prepared := by
  have contact := (prepare_checked settled origin snapshot valid before after limits allowance _ actual).contact
  cases contact with
  | ready _ _ _ _ _ _ _ _ _ preparedValid _ => exact preparedValid

/-- Rejected licensing returns the complete settled carrier before current construction. -/
theorem not_licensed_refusal (settled : continuation.Settled) (snapshot : continuation.Snapshot)
    (closure : Slice Bool) (limits : continuation.RoundLimits) (allowance : Std.Usize)
    (enough : 0 < allowance.val) (refused : ¬ Licensed settled) :
    settled_prepare_applicable settled snapshot closure limits allowance =
      ok (.Failed settled .NotLicensed (nativeUsage limits 0#usize false) ⟨allowance, 1#usize⟩, closure) := by
  have first : 0#usize < allowance := by scalar_tac
  unfold settled_prepare_applicable continuation.Settled.prepare_applicable
  rw [spend_step allowance 0#usize 1#usize (by decide)]
  simp only [first, ite_true, bind_tc_ok, uncurry, continuation.Continuation.state,
    runtime.Owner.impl.state, initial_exact, primary_exact, false_primary_exact, validate_exact,
    forced_exact, decide_eq_true_eq]
  rw [license_gate]
  simp only [refused, ite_false]
  rfl

/-- Freshness compares the full record before any constructor, regardless of equal valuation. -/
theorem stale_refusal (settled : continuation.Settled) (snapshot : continuation.Snapshot)
    (closure : Slice Bool) (limits : continuation.RoundLimits) (allowance : Std.Usize)
    (licensed : Licensed settled) (enough : 2 ≤ allowance.val)
    (different : snapshot.state ≠ settled.retained.owner.state) :
    settled_prepare_applicable settled snapshot closure limits allowance =
      ok (.Failed settled (.Preparation .StaleSnapshot) (nativeUsage limits 0#usize false)
        ⟨allowance, 2#usize⟩, closure) := by
  have first : 0#usize < allowance := by scalar_tac
  have second : 1#usize < allowance := by scalar_tac
  unfold settled_prepare_applicable continuation.Settled.prepare_applicable
  rw [spend_step allowance 0#usize 1#usize (by decide)]
  simp only [first, ite_true, bind_tc_ok, uncurry, continuation.Continuation.state,
    runtime.Owner.impl.state, initial_exact, primary_exact, false_primary_exact, validate_exact,
    forced_exact, decide_eq_true_eq]
  rw [license_gate]
  simp only [licensed, ite_true]
  rw [spend_step allowance 1#usize 2#usize (by decide)]
  simp only [second, ite_true, bind_tc_ok, uncurry,
    matches_false snapshot settled.retained.owner.state different, Bool.false_eq_true, ite_false]
  rfl

/-- Every transport refusal consumes exactly allowance 0..6. Later boundaries retain
all four constructors, the actual closure, and precisely the reached comparisons. -/
theorem transport_checked (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) (before after : Slice Bool)
    (limits : continuation.RoundLimits) (allowance : Std.Usize) (returned : continuation.Settled)
    (usage : continuation.PreparationUsage) (transport : continuation.TransportUsage)
    (actual : settled_prepare_applicable settled snapshot before limits allowance =
      ok (.Failed returned .Transport usage transport, after)) :
    returned = settled ∧ transport.allowance = allowance ∧ transport.checks = allowance ∧ allowance.val < 7 ∧
    usage = nativeUsage limits (if allowance.val < 2 then 0#usize else 4#usize) false ∧
    (allowance.val < 2 → after = before) ∧
    (2 ≤ allowance.val → ∃ subject,
      Applicability.ConstructionContact snapshot before after limits.construction subject ∧
      ChecksThrough allowance.val settled.history.judgement.query subject.query settled.history.snapshot snapshot) := by
  have contact := (prepare_checked settled origin snapshot valid before after limits allowance _ actual).contact
  cases contact with
  | transport_initial empty =>
    have zero : allowance = 0#usize := by scalar_tac
    subst allowance
    exact ⟨rfl, rfl, rfl, by decide, rfl, fun _ => rfl, by intro impossible; simp at impossible⟩
  | transport_freshness licensed empty =>
    have one : allowance = 1#usize := by scalar_tac
    subst allowance
    exact ⟨rfl, rfl, rfl, by decide, rfl, fun _ => rfl, by intro impossible; simp at impossible⟩
  | @transport_query groups subject after licensed same lower upper empty constructed checked =>
    subst allowance
    have notEarly : ¬ groups.val < 2 := by omega
    exact ⟨rfl, rfl, rfl, upper, by simp [notEarly], fun impossible => False.elim (notEarly impossible),
      fun _ => ⟨subject, constructed, checked⟩⟩

/-- Actual successful preparation has freshly admitted Replica storage and the
caller checker configuration, with all seven groups consumed and no refunded usage. -/
theorem ready_services (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) (before after : Slice Bool)
    (limits : continuation.RoundLimits) (allowance : Std.Usize) (prepared : continuation.ApplicablePrepared)
    (actual : settled_prepare_applicable settled snapshot before limits allowance = ok (.Ready prepared, after)) :
    prepared.settled = settled ∧ prepared.snapshot = snapshot ∧
    prepared.usage = nativeUsage limits 4#usize true ∧ prepared.transport = ⟨allowance, 7#usize⟩ ∧
    7 ≤ allowance.val ∧ prepared.search.check_limits = limits.checker ∧
    prepared.search.work = limits.search_work ∧ prepared.search.usage = ⟨0#usize, 0#usize⟩ ∧
    Selection.entry prepared.search.catalog 0 = ⟨0#usize, 2#usize⟩ ∧
    prepared.search.catalog.profiles.val.slice 2 4 = [false, true] := by
  have contact := (prepare_checked settled origin snapshot valid before after limits allowance _ actual).contact
  cases contact with
  | ready licensed same enough constructed checked probeCall probesExact admitted searchCall preparedValid configuration =>
    refine ⟨rfl, rfl, rfl, rfl, enough, configuration.1, configuration.2.1, configuration.2.2, ?_, ?_⟩
    · unfold Selection.entry
      rw [preparedValid.probes]
      rfl
    · rw [preparedValid.profiles, preparedValid.snapshot.profiles]
      simp [Array.to_slice, continuation.PROFILES, Array.make, List.slice]

/-- Every actual result reports no evaluation work and excludes evaluator refusal.
Contacts carry phase equations. Operational call absence is established separately
by inspection of the frozen Rust source and generated call graph. -/
theorem no_current_evaluation (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) (before after : Slice Bool)
    (limits : continuation.RoundLimits) (allowance : Std.Usize) (answer : continuation.ApplicablePrepareOutcome)
    (actual : settled_prepare_applicable settled snapshot before limits allowance = ok (answer, after)) :
    PreparationContact settled snapshot before limits allowance answer after ∧
    match answer with
    | .Ready prepared => prepared.usage.evaluation_work = none
    | .Failed _ error usage _ => usage.evaluation_work = none ∧
        ∀ cause, error ≠ .Preparation (.Evaluation cause) := by
  have contact := (prepare_checked settled origin snapshot valid before after limits allowance answer actual).contact
  refine ⟨contact, ?_⟩
  cases contact with
  | construction licensed enough same refusal =>
    cases refusal <;> simp [nativeUsage, preparationUsage]
  | transport_initial _ => simp [nativeUsage, preparationUsage]
  | unlicensed _ _ => simp [nativeUsage, preparationUsage]
  | transport_freshness _ _ => simp [nativeUsage, preparationUsage]
  | stale _ _ _ => simp [nativeUsage, preparationUsage]
  | transport_query _ _ _ _ _ _ _ => simp [nativeUsage, preparationUsage]
  | admission _ _ _ _ _ _ _ _ => simp [nativeUsage, preparationUsage]
  | ready _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- Canonical comparison failures are excluded by the actual historical origin,
false observation and fresh construction; no equality premise is supplied. -/
theorem changed_query_unreachable (settled : continuation.Settled) (origin : SettledValid settled)
    (snapshot : continuation.Snapshot) (valid : SnapshotValid snapshot) (before after : Slice Bool)
    (limits : continuation.RoundLimits) (allowance : Std.Usize) (returned : continuation.Settled)
    (usage : continuation.PreparationUsage) (transport : continuation.TransportUsage)
    (actual : settled_prepare_applicable settled snapshot before limits allowance =
      ok (.Failed returned .ChangedQuery usage transport, after)) : False := by
  have contact := (prepare_checked settled origin snapshot valid before after limits allowance _ actual).contact
  cases contact

end Minerva.Verification.Intuitif.NativeApplicabilityPreparation

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.Licensed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.Licensed

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.nativeUsage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.nativeUsage

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ChecksThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ChecksThrough

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ConstructionRefusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ConstructionRefusal

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.PreparationContact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.PreparationContact

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.PreparationFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.PreparationFacts

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.licensed_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.licensed_current

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.prepare_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.prepare_run

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.prepare_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.prepare_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ready_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ready_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.not_licensed_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.not_licensed_refusal

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.stale_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.stale_refusal

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.transport_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.transport_checked

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ready_services' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.ready_services

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.no_current_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.no_current_evaluation

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityPreparation.changed_query_unreachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityPreparation.changed_query_unreachable
