import StationSummary.Funs
import Minerva.Verification.Rhapsody.Admission
import Minerva.Verification.Rhapsody.FreshCounts

/-! Actual freshness-checked local preflight versus the retained clone/insert
preflight. Native realization, allocation, borrowing and translation adequacy
remain separate. Collection representability is explicit on both observations. -/

open Aeneas Aeneas.Std Result
open minerva Station

set_option maxHeartbeats 3000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.Rhapsody.LocalPreflight

open Context StructuralReaders Admission FreshCounts
open Minerva.Verification.DotSetNextDot

def summaryValue (context : WholeState) (station : U32) : Option metis.dot_set.DotSetStation :=
  (lookupRow station context.stations.entries).map fun row =>
    { station, floor := row.floor, high_water := highWaterWord row }

/-- Exact actual summary read, including the captured closure and its dictionary. -/
theorem summary_normal (context : WholeState) (station : U32) :
    metis.dot_set.reads.DotSet.station context station = ok (summaryValue context station) := by
  unfold metis.dot_set.reads.DotSet.station
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases found : lookupRow station context.stations.entries <;>
    simp [summaryValue, found, core.option.Option.map,
      metis.dot_set.reads.DotSet.station.closure.Insts.CoreOpsFunctionFnOnceTupleSharedStationDotsDotSetStation,
      metis.dot_set.reads.DotSet.station.closure.Insts.CoreOpsFunctionFnOnceTupleSharedStationDotsDotSetStation.call_once,
      row_high_water_normal]

/-- The consuming read returns the literal input beside the actual summary. -/
theorem summary_complete (context : WholeState) (station : U32) :
    metis.dot_set.reads.dot_set_station_summary_extraction_root context station =
      ok (context, summaryValue context station) := by
  simp [metis.dot_set.reads.dot_set_station_summary_extraction_root, summary_normal]

/-- The native guard recognizes exact fresh increments and explicitly excludes MAX. -/
theorem fresh_guard_exact (context : WholeState) (dot : metis.dot.Dot) :
    Fresh context dot ↔
      highWater context dot.station ≠ core.num.U64.MAX ∧
      dot.counter.val = core.num.U64.saturating_add (highWater context dot.station) 1#u64 := by
  have highBound : (highWater context dot.station).val ≤ U64.max := by scalar_tac
  have maxValue : core.num.U64.MAX.val = U64.max := by
    simp only [core.num.U64.MAX, UScalar.ofNat, UScalar.ofNatCore_val_eq,
      U64.rMax, U64.max_eq]
  constructor
  · intro fresh
    have below := fresh_below_max context dot fresh
    have notMax : highWater context dot.station ≠ core.num.U64.MAX := by
      intro equal
      have same := congrArg UScalar.val equal
      omega
    refine ⟨notMax, UScalar.eq_of_val_eq ?_⟩
    rw [MinervaExtract.ScalarSaturation.u64_saturating_add_one_val]
    have within : (highWater context dot.station).val + 1 ≤ 2 ^ 64 - 1 := by
      simpa [U64.max, U64.numBits, UScalarTy.numBits] using below
    rw [min_eq_right within]
    exact fresh
  · rintro ⟨notMax, equal⟩
    have notMaxValue : (highWater context dot.station).val ≠ U64.max := by
      intro same
      exact notMax (UScalar.eq_of_val_eq (same.trans maxValue.symm))
    have below : (highWater context dot.station).val < U64.max := by omega
    have same := congrArg UScalar.val equal
    rw [MinervaExtract.ScalarSaturation.u64_saturating_add_one_val] at same
    have within : (highWater context dot.station).val + 1 ≤ 2 ^ 64 - 1 := by
      simpa [U64.max, U64.numBits, UScalarTy.numBits] using below
    rw [min_eq_right within] at same
    exact same

private theorem widened_add (before after : Usize) (extra : Bool)
    (value : after.val = before.val + if extra then 1 else 0) :
    (UScalar.cast .U128 before) + (if extra then 1#u128 else 0#u128) =
      ok (UScalar.cast .U128 after) := by
  have sumValue : (UScalar.cast .U128 before).val +
      (if extra then 1#u128 else 0#u128).val = (UScalar.cast .U128 after).val := by
    cases extra <;> simp [widen_val] at value ⊢ <;> omega
  have within : (UScalar.cast .U128 before).val +
      (if extra then 1#u128 else 0#u128).val ≤ U128.max := by
    rw [sumValue]
    scalar_tac
  obtain ⟨output, call, outputValue⟩ := WP.spec_imp_exists (U128.add_spec within)
  have same : output = UScalar.cast .U128 after := UScalar.eq_of_val_eq (outputValue.trans sumValue)
  simpa [same] using call

private theorem saturated_add (before after : Usize) (extra : Bool)
    (value : after.val = min Usize.max (before.val + if extra then 1 else 0)) :
    core.num.Usize.saturating_add before (if extra then 1#usize else 0#usize) = after := by
  apply UScalar.eq_of_val_eq
  change (UScalar.saturating_add before _).val = _
  rw [MinervaExtract.ScalarSaturation.usize_saturating_add_val]
  cases extra <;> simp at value ⊢ <;> omega

private theorem summary_bits (context : WholeState) (station : U32) :
    (do
      let summary ← metis.dot_set.reads.DotSet.station context station
      match summary with
      | none => ok (true, false)
      | some row => do
        let high ← metis.dot_set.DotSetStation.impl.high_water row
        let floor ← metis.dot_set.DotSetStation.impl.floor row
        ok (false, high > floor)) =
      ok (missingWriter context station, sparseWriter context station) := by
  rw [summary_normal]
  cases found : lookupRow station context.stations.entries <;>
    simp [summaryValue, found, missingWriter, sparseWriter,
      metis.dot_set.DotSetStation.impl.high_water, metis.dot_set.DotSetStation.impl.floor]

private theorem bind_choice {α β : Type} (condition : Prop) [Decidable condition]
    (yes no : α) (continuation : α → Result β) :
    (do
      let value ← if condition then ok yes else ok no
      continuation value) = continuation (if condition then yes else no) := by
  by_cases chosen : condition <;> simp [chosen]

/-- Widening before the missing-writer increment is normal even at usize MAX.
This arithmetic fact does not assert realization of a MAX-length native map. -/
theorem station_increment_complete (stations : Usize) (missing : Bool) :
    ∃ required,
      (UScalar.cast .U128 stations) + (if missing then 1#u128 else 0#u128) = ok required ∧
      required.val = stations.val + if missing then 1 else 0 := by
  have bounded : stations.val ≤ Usize.max := by scalar_tac
  have within : (UScalar.cast .U128 stations).val +
      (if missing then 1#u128 else 0#u128).val ≤ U128.max := by
    rw [widen_val]
    cases missing <;> cases System.Platform.numBits_eq <;>
      simp_all [Usize.max, Usize.numBits, UScalarTy.numBits, U128.max_eq] <;> omega
  obtain ⟨required, call, value⟩ := WP.spec_imp_exists (U128.add_spec within)
  refine ⟨required, call, ?_⟩
  cases missing <;> simpa [widen_val] using value

/-- The fresh station refusal is independent of exception-length realization.
Its widened required payload remains exact even where the hypothetical
projected station length cannot be represented by usize. -/
theorem fresh_station_refusal (context : WholeState) (limits : Limits) (dot : metis.dot.Dot)
    (live : U128) (stations : Usize) (fresh : Fresh context dot)
    (stationCall : metis.dot_set.reads.DotSet.station_count context = ok stations) :
    ∃ required,
      required.val = stations.val + (if missingWriter context dot.station then 1 else 0) ∧
      (limits.context_stations.val < required.val →
        rhapsody.core_1.preflight_local_context_extraction_root context limits dot live =
          ok (context, .Err (.LimitExceeded .ContextStations limits.context_stations required))) := by
  obtain ⟨required, sumCall, value⟩ :=
    station_increment_complete stations (missingWriter context dot.station)
  refine ⟨required, value, ?_⟩
  intro failed
  obtain ⟨notMax, next⟩ := (fresh_guard_exact context dot).mp fresh
  have counterCall : metis.dot.Dot.impl.counter dot = ok dot.counter.val := rfl
  unfold rhapsody.core_1.preflight_local_context_extraction_root rhapsody.core_1.preflight_local_context
  simp only [metis.dot.Dot.impl.station, counterCall, high_water_of_normal,
    bind_tc_ok, notMax, if_false, lift, next, bne_self_eq_false]
  rw [summary_normal]
  cases found : lookupRow dot.station context.stations.entries
  all_goals
    simp [missingWriter, found] at sumCall
    simp [bind_choice, summaryValue, found, stationCall, sumCall, ensure_count_exact,
      metis.dot_set.DotSetStation.impl.high_water, metis.dot_set.DotSetStation.impl.floor,
      ensureDecision, failed, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Actual fresh-path return from actual input reader returns and exact projected
machine counts. The ordinary result retains every resource, limit and required
field, and the consuming contact returns the literal original context. -/
theorem fresh_returned (context : WholeState) (limits : Limits) (dot : metis.dot.Dot)
    (live : U128) (stations exceptions projectedStations projectedExceptions : Usize)
    (fresh : Fresh context dot)
    (stationCall : metis.dot_set.reads.DotSet.station_count context = ok stations)
    (exceptionCall : metis.dot_set.reads.DotSet.exceptions_len context = ok exceptions)
    (stationValue : projectedStations.val = stations.val + if missingWriter context dot.station then 1 else 0)
    (exceptionValue : projectedExceptions.val =
      min Usize.max (exceptions.val + if sparseWriter context dot.station then 1 else 0)) :
    rhapsody.core_1.preflight_local_context_extraction_root context limits dot live =
      ok (context, stateDecision projectedStations projectedExceptions live limits) := by
  obtain ⟨notMax, next⟩ := (fresh_guard_exact context dot).mp fresh
  have sumCall := widened_add stations projectedStations (missingWriter context dot.station) stationValue
  have saturated := saturated_add exceptions projectedExceptions (sparseWriter context dot.station) exceptionValue
  have counterCall : metis.dot.Dot.impl.counter dot = ok dot.counter.val := rfl
  have normalize : rhapsody.core_1.preflight_local_context context limits dot live =
      ok (stateDecision projectedStations projectedExceptions live limits) := by
    unfold rhapsody.core_1.preflight_local_context
    simp only [metis.dot.Dot.impl.station, counterCall, high_water_of_normal,
      bind_tc_ok, notMax, if_false, lift, next, bne_self_eq_false]
    rw [summary_normal]
    cases found : lookupRow dot.station context.stations.entries
    all_goals
      simp [missingWriter, sparseWriter, found] at sumCall saturated
      by_cases stationFailed : limits.context_stations.val < projectedStations.val <;>
        by_cases exceptionFailed : limits.context_exceptions.val < projectedExceptions.val <;>
        simp [bind_choice, summaryValue, found, stationCall, exceptionCall, sumCall, saturated,
          metis.dot_set.DotSetStation.impl.high_water, metis.dot_set.DotSetStation.impl.floor,
          ensure_count_exact, stateDecision, contextDecision, ensureDecision, widen_val,
          stationFailed, exceptionFailed, lift,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp [rhapsody.core_1.preflight_local_context_extraction_root, normalize]

/-- Every nonfresh dot, including the saturated MAX case, executes the retained
actual clone/insert preflight. Equality includes outer Aeneas failure or divergence. -/
theorem nonfresh_fallback_exact (context : WholeState) (limits : Limits)
    (dot : metis.dot.Dot) (live : U128) (nonfresh : ¬ Fresh context dot) :
    rhapsody.core_1.preflight_local_context_extraction_root context limits dot live =
      rhapsody.core_1.preflight_context_extraction_root context limits dot live := by
  have guard := (fresh_guard_exact context dot).not.mp nonfresh
  by_cases atMax : highWater context dot.station = core.num.U64.MAX
  · simp [rhapsody.core_1.preflight_local_context_extraction_root,
      rhapsody.core_1.preflight_context_extraction_root, rhapsody.core_1.preflight_local_context,
      metis.dot.Dot.impl.station, high_water_of_normal, atMax]
  · have different : dot.counter.val ≠ core.num.U64.saturating_add (highWater context dot.station) 1#u64 := by
      simpa [atMax] using guard
    have differentValue : dot.counter.val.val ≠
        (core.num.U64.saturating_add (highWater context dot.station) 1#u64).val := by
      intro same
      exact different (UScalar.eq_of_val_eq same)
    simp [rhapsody.core_1.preflight_local_context_extraction_root,
      rhapsody.core_1.preflight_context_extraction_root, rhapsody.core_1.preflight_local_context,
      metis.dot.Dot.impl.station, metis.dot.Dot.impl.counter, high_water_of_normal, atMax,
      differentValue, lift]

/-- Construct the actual insertion and both ordinary preflight returns. Input
and projected collection lengths are separate premises; total exceptions may
still exceed usize and retain the exact saturated observation. -/
theorem fresh_complete (context : WholeState) (limits : Limits) (dot : metis.dot.Dot)
    (live : U128) (canonical : WholeCanonical context) (fresh : Fresh context dot)
    (within : Within context)
    (projectionWithin : ∀ projected,
      metis.dot_set.DotSet.insert context dot = ok (true, projected) → Within projected) :
    ∃ projected stations exceptions,
      metis.dot_set.DotSet.insert context dot = ok (true, projected) ∧
      WholeCanonical projected ∧
      stations.val = storedStations projected ∧
      exceptions.val = min (storedExceptions projected) Usize.max ∧
      rhapsody.core_1.preflight_local_context_extraction_root context limits dot live =
        ok (context, stateDecision stations exceptions live limits) ∧
      rhapsody.core_1.preflight_context_extraction_root context limits dot live =
        ok (context, stateDecision stations exceptions live limits) := by
  obtain ⟨projected, insertCall, projectedCanonical, stationCount, exceptionCount⟩ :=
    insert_fresh_counts context dot canonical fresh
  have projectedWithin := projectionWithin projected insertCall
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete context within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete context within.2
  obtain ⟨projectedStations, projectedStationCall, projectedStationValue⟩ :=
    station_count_complete projected projectedWithin.1
  obtain ⟨projectedExceptions, projectedExceptionCall, projectedExceptionValue⟩ :=
    exceptions_len_complete projected projectedWithin.2
  have stationRelation : projectedStations.val =
      stations.val + if missingWriter context dot.station then 1 else 0 := by
    rw [projectedStationValue, stationCount, stationValue]
  have exceptionRelation : projectedExceptions.val =
      min Usize.max (exceptions.val + if sparseWriter context dot.station then 1 else 0) := by
    rw [projectedExceptionValue, exceptionCount, exceptionValue]
    omega
  refine ⟨projected, projectedStations, projectedExceptions, insertCall, projectedCanonical,
    projectedStationValue, projectedExceptionValue,
    fresh_returned context limits dot live stations exceptions projectedStations projectedExceptions
      fresh stationCall exceptionCall stationRelation exceptionRelation, ?_⟩
  exact preflight_returned context projected limits dot live true projectedStations projectedExceptions
    insertCall (check_context_returned projected limits projectedStations projectedExceptions
      projectedStationCall projectedExceptionCall)

/-- Exact arbitrary-dot compatibility on canonical, representable input and
fresh projections. Nonfresh dots need no projection premise because they run
the literal old body. This does not identify oversized model lengths with an
ordinary Rust limit refusal. -/
theorem equivalent (context : WholeState) (limits : Limits) (dot : metis.dot.Dot)
    (live : U128) (canonical : WholeCanonical context) (within : Within context)
    (projectionWithin : ∀ projected,
      metis.dot_set.DotSet.insert context dot = ok (true, projected) → Within projected) :
    rhapsody.core_1.preflight_local_context_extraction_root context limits dot live =
      rhapsody.core_1.preflight_context_extraction_root context limits dot live := by
  by_cases fresh : Fresh context dot
  · obtain ⟨projected, stations, exceptions, _, _, _, _, newCall, oldCall⟩ :=
      fresh_complete context limits dot live canonical fresh within projectionWithin
    rw [newCall, oldCall]
  · exact nonfresh_fallback_exact context limits dot live fresh

/-- The actual next-dot return below exhaustion selects the proved fresh path.
CounterExhausted admission in Owner and full local-caller execution remain
separate; the returned scalar is not a reservation. -/
theorem next_dot_complete (context : WholeState) (station : U32) (limits : Limits)
    (live : U128) (canonical : WholeCanonical context) (within : Within context)
    (belowMax : (highWater context station).val < U64.max)
    (projectionWithin : ∀ dot projected, Fresh context dot →
      metis.dot_set.DotSet.insert context dot = ok (true, projected) → Within projected) :
    ∃ dot projected stations exceptions,
      metis.dot_set.reads.dot_set_next_dot_extraction_root context station = ok (context, dot) ∧
      dot.station = station ∧ Fresh context dot ∧
      metis.dot_set.DotSet.insert context dot = ok (true, projected) ∧
      WholeCanonical projected ∧
      stations.val = storedStations projected ∧
      exceptions.val = min (storedExceptions projected) Usize.max ∧
      rhapsody.core_1.preflight_local_context_extraction_root context limits dot live =
        ok (context, stateDecision stations exceptions live limits) ∧
      rhapsody.core_1.preflight_context_extraction_root context limits dot live =
        ok (context, stateDecision stations exceptions live limits) := by
  obtain ⟨dot, nextCall, sameStation, counterValue, _, _⟩ :=
    next_dot_fresh context station canonical belowMax
  have fresh : Fresh context dot := by
    simpa [Fresh, sameStation] using counterValue
  obtain ⟨projected, stations, exceptions, insertCall, projectedCanonical,
      stationValue, exceptionValue, newCall, oldCall⟩ :=
    fresh_complete context limits dot live canonical fresh within
      (fun projected call => projectionWithin dot projected fresh call)
  exact ⟨dot, projected, stations, exceptions, nextCall, sameStation, fresh,
    insertCall, projectedCanonical, stationValue, exceptionValue, newCall, oldCall⟩

end Minerva.Verification.Rhapsody.LocalPreflight

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.station_increment_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.station_increment_complete

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.fresh_station_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.fresh_station_refusal

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.summary_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.summary_normal

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.summary_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.summary_complete

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.fresh_guard_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.fresh_guard_exact

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.fresh_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.fresh_returned

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.nonfresh_fallback_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.nonfresh_fallback_exact

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.fresh_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.fresh_complete

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.equivalent

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflight.next_dot_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflight.next_dot_complete
