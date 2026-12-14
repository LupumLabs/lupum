import Minerva.Verification.Rhapsody.LocalPreflight
import Minerva.Order.FiniteSupportCompatibility

/-! Exact returned controls and symbolic MAX/realization boundaries. No compact
prefix or model-only huge container is enumerated. -/

open Aeneas Aeneas.Std Result
open minerva Station

set_option maxHeartbeats 3000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.Rhapsody.LocalPreflightExamples

attribute [local simp] Minerva.Order.FiniteSupportCompatibility.unionNat_exact
  Minerva.Order.FiniteSupportCompatibility.unionPair_exact
  Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
  Minerva.Order.FiniteSupportCompatibility.interval_exact
  Minerva.Order.FiniteSupportCompatibility.tag_exact

open Context StructuralReaders Admission FreshCounts LocalPreflight
open Minerva.Verification.DotSetNextDot

private def empty : WholeState := { stations := { entries := [] } }
private def singleton (row : State) : WholeState :=
  { stations := { entries := [(7#u32, row)] } }
private def sparse : WholeState := singleton { floor := 0#u64, above := { entries := [3#u64] } }
private def denseNearMax : WholeState := singleton
  { floor := 18446744073709551614#u64, above := { entries := [] } }
private def denseMax : WholeState := singleton
  { floor := 18446744073709551615#u64, above := { entries := [] } }
private def sparseMax : WholeState := singleton
  { floor := 0#u64, above := { entries := [18446744073709551615#u64] } }
private def dotOne : metis.dot.Dot := ⟨7#u32, ⟨1#u64, by decide⟩⟩
private def dotFour : metis.dot.Dot := ⟨7#u32, ⟨4#u64, by decide⟩⟩
private def dotMax : metis.dot.Dot := ⟨7#u32, ⟨18446744073709551615#u64, by decide⟩⟩
private def limits (live stations exceptions : Usize) : Limits := ⟨live, stations, exceptions⟩

private theorem cast_one : UScalar.cast .U128 1#usize = 1#u128 :=
  UScalar.eq_of_val_eq (by rw [widen_val]; rfl)
private theorem cast_two : UScalar.cast .U128 2#usize = 2#u128 :=
  UScalar.eq_of_val_eq (by rw [widen_val]; rfl)

private theorem sparse_within : Within sparse := by
  norm_num [Within, RowsWithin, sparse, singleton, storedStations]
  scalar_tac

private theorem sparse_canonical : WholeCanonical sparse := by
  norm_num [sparse, singleton, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]

private theorem sparse_fresh : Fresh sparse dotFour := by
  norm_num [Fresh, sparse, singleton, dotFour, highWater, lookupRow, highWaterWord]

private theorem sparse_preflight (ceiling : Limits) (live : U128) :
    rhapsody.core_1.preflight_local_context_extraction_root sparse ceiling dotFour live =
      ok (sparse, stateDecision 1#usize 2#usize live ceiling) := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete sparse sparse_within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete sparse sparse_within.2
  have stationOne : stations = 1#usize := UScalar.eq_of_val_eq (by
    simpa [storedStations, sparse, singleton] using stationValue)
  have exceptionOne : exceptions = 1#usize := UScalar.eq_of_val_eq (by
    simpa [storedExceptions, sparse, singleton, Nat.min_eq_left (show 1 ≤ Usize.max by scalar_tac)]
      using exceptionValue)
  apply fresh_returned sparse ceiling dotFour live 1#usize 1#usize 1#usize 2#usize sparse_fresh
  · simpa [stationOne] using stationCall
  · simpa [exceptionOne] using exceptionCall
  · norm_num [missingWriter, sparse, singleton, dotFour, lookupRow]
  · norm_num [sparseWriter, sparse, singleton, dotFour, lookupRow, highWaterWord]
    scalar_tac

/-- Sparse zero-floor rows are stored writers, and the actual summary preserves
their floor/high-water distinction. -/
theorem sparse_zero_floor_summary :
    WholeCanonical sparse ∧ missingWriter sparse 7#u32 = false ∧
      sparseWriter sparse 7#u32 = true ∧
      metis.dot_set.reads.dot_set_station_summary_extraction_root sparse 7#u32 =
        ok (sparse, some { station := 7#u32, floor := 0#u64, high_water := 3#u64 }) := by
  refine ⟨sparse_canonical, by rfl, by decide, ?_⟩
  rw [summary_complete]
  rfl

/-- A fresh event on an empty context creates a dense one-dot prefix, so an
exception ceiling of zero accepts. The returned context is the original empty one. -/
theorem empty_zero_exception_boundary :
    rhapsody.core_1.preflight_local_context_extraction_root empty (limits 1#usize 1#usize 0#usize)
      dotOne 1#u128 = ok (empty, .Ok ()) := by
  have stationCall : metis.dot_set.reads.DotSet.station_count empty = ok 0#usize := rfl
  have exceptionCall : metis.dot_set.reads.DotSet.exceptions_len empty = ok 0#usize := by
    obtain ⟨count, call, value⟩ := exceptions_len_complete empty (by simp [RowsWithin, empty])
    have zero : count = 0#usize := UScalar.eq_of_val_eq (by simpa [storedExceptions, empty] using value)
    simpa [zero] using call
  have call := fresh_returned empty (limits 1#usize 1#usize 0#usize) dotOne 1#u128
    0#usize 0#usize 1#usize 0#usize (by rfl) stationCall exceptionCall (by rfl) (by simp [sparseWriter, empty, dotOne, lookupRow])
  simpa [stateDecision, contextDecision, ensureDecision, limits, cast_one, widen_val] using call

/-- All three resources fail; the station payload is returned first. -/
theorem station_refusal_first :
    rhapsody.core_1.preflight_local_context_extraction_root sparse (limits 0#usize 0#usize 0#usize)
      dotFour 1#u128 = ok (sparse, .Err (.LimitExceeded .ContextStations 0#usize 1#u128)) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one]

/-- Exception refusal precedes live refusal after the station count fits. -/
theorem exception_refusal_second :
    rhapsody.core_1.preflight_local_context_extraction_root sparse (limits 0#usize 1#usize 1#usize)
      dotFour 1#u128 = ok (sparse, .Err (.LimitExceeded .ContextExceptions 1#usize 2#u128)) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one, cast_two]

theorem live_refusal_third :
    rhapsody.core_1.preflight_local_context_extraction_root sparse (limits 0#usize 1#usize 2#usize)
      dotFour 1#u128 = ok (sparse, .Err (.LimitExceeded .LiveBindings 0#usize 1#u128)) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one, cast_two]

theorem exact_boundaries_accept :
    rhapsody.core_1.preflight_local_context_extraction_root sparse (limits 1#usize 1#usize 2#usize)
      dotFour 1#u128 = ok (sparse, .Ok ()) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one, cast_two]

/-- Extending a dense prefix to U64 MAX raises no exception count. -/
theorem near_max_dense_increment :
    Fresh denseNearMax dotMax ∧ missingWriter denseNearMax 7#u32 = false ∧
      sparseWriter denseNearMax 7#u32 = false := by
  norm_num [Fresh, denseNearMax, singleton, dotMax, highWater, lookupRow,
    highWaterWord, missingWriter, sparseWriter]

/-- Dense MAX and sparse MAX both select the actual fallback; sparse MAX keeps
its sparse bit. No +1 beyond the U64 domain is treated as fresh. -/
theorem maximal_high_water_fallback (ceiling : Limits) (live : U128) :
    sparseWriter sparseMax 7#u32 = true ∧
      rhapsody.core_1.preflight_local_context_extraction_root denseMax ceiling dotMax live =
        rhapsody.core_1.preflight_context_extraction_root denseMax ceiling dotMax live ∧
      rhapsody.core_1.preflight_local_context_extraction_root sparseMax ceiling dotMax live =
        rhapsody.core_1.preflight_context_extraction_root sparseMax ceiling dotMax live := by
  refine ⟨by decide, nonfresh_fallback_exact _ _ _ _ ?_, nonfresh_fallback_exact _ _ _ _ ?_⟩ <;>
    norm_num [Fresh, denseMax, sparseMax, singleton, dotMax, highWater, lookupRow, highWaterWord]

/-- An explicit zero row is a present key but violates canonical stored-row
policy. The semantic count proof does not silently accept it as a missing writer. -/
theorem stored_empty_row_rejected :
    missingWriter (singleton { floor := 0#u64, above := { entries := [] } }) 7#u32 = false ∧
      ¬ WholeCanonical (singleton { floor := 0#u64, above := { entries := [] } }) := by
  norm_num [missingWriter, singleton, lookupRow, WholeCanonical, RowsOrdered,
    Canonical, Ordered, denote, exceptionDots]

/-- The aggregate stays saturated after a sparse increment, even for a symbolic
Nat total larger than usize MAX. This is not a native huge-container claim. -/
theorem saturated_sparse_increment (total : Nat) :
    min Usize.max (min total Usize.max + 1) = min (total + 1) Usize.max := by
  omega

/-- Widening a maximal station observation then adding one yields an ordinary
exact limit refusal. It does not make a MAX+1-length projected model realizable. -/
theorem maximal_station_observation (stations : Usize) (atMax : stations.val = Usize.max) :
    ∃ required,
      (UScalar.cast .U128 stations) + 1#u128 = ok required ∧
      required.val = Usize.max + 1 ∧
      rhapsody.core_1.ensure_count .ContextStations required stations =
        ok (.Err (.LimitExceeded .ContextStations stations required)) := by
  obtain ⟨required, call, value⟩ := station_increment_complete stations true
  refine ⟨required, call, by simpa [atMax] using value, ?_⟩
  rw [ensure_count_exact]
  have failed : stations.val < required.val := by simp_all
  simp [ensureDecision, failed]

/-- An unrepresentable projected map remains an outer model failure in the old
oracle. It is distinct from the widened ordinary refusal above. -/
theorem oversized_projection_is_model_failure (projected : WholeState) (ceiling : Limits)
    (tooLarge : Usize.max < storedStations projected) (required : U128) :
    rhapsody.core_1.check_context_extraction_root projected ceiling ≠
      ok (projected, .Err (.LimitExceeded .ContextStations ceiling.context_stations required)) := by
  rw [check_context_model_failure projected ceiling tooLarge]
  intro impossible
  cases impossible

private def gap : WholeState := singleton
  { floor := 2#u64, above := { entries := [4#u64, 5#u64] } }
private def gapClosed : WholeState := singleton
  { floor := 5#u64, above := { entries := [] } }
private def gapDot : metis.dot.Dot := ⟨7#u32, ⟨3#u64, by decide⟩⟩

/-- A nonfresh point closes a gap and removes two exceptions. The exact new
return comes from the retained oracle and keeps the original context. -/
theorem gap_closure_preserves_oracle :
    storedExceptions gap = 2 ∧ storedExceptions gapClosed = 0 ∧
      rhapsody.core_1.preflight_local_context_extraction_root gap (limits 0#usize 1#usize 0#usize)
        gapDot 0#u128 = ok (gap, .Ok ()) := by
  have canonical : WholeCanonical gap := by
    norm_num [gap, singleton, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  have closedCanonical : WholeCanonical gapClosed := by
    norm_num [gapClosed, singleton, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  obtain ⟨⟨novel, projected⟩, insertCall, projectedCanonical, meaning⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec gap gapDot canonical)
  have same := whole_eq_of_denote_eq projectedCanonical closedCanonical (by
    apply pure.FrameSupport.ext
    rw [meaning]
    norm_num [gap, gapClosed, singleton, gapDot, taggedDot, denoteWhole, denoteRows,
      taggedRow, denote, exceptionDots, pure.FrameSupport.merge]
    decide)
  change projected = gapClosed at same
  rw [same] at insertCall
  have within : Within gapClosed := by
    norm_num [Within, RowsWithin, storedStations, gapClosed, singleton]
    scalar_tac
  obtain ⟨stations, exceptions, _, _, stationValue, exceptionValue, oracle⟩ :=
    preflight_complete gap gapClosed (limits 0#usize 1#usize 0#usize) gapDot 0#u128 novel insertCall within
  have stationOne : stations = 1#usize := UScalar.eq_of_val_eq (by
    simpa [storedStations, gapClosed, singleton] using stationValue)
  have exceptionZero : exceptions = 0#usize := UScalar.eq_of_val_eq (by
    simpa [storedExceptions, gapClosed, singleton] using exceptionValue)
  refine ⟨rfl, rfl, ?_⟩
  rw [nonfresh_fallback_exact _ _ _ _ (by
    norm_num [Fresh, gap, singleton, gapDot, highWater, lookupRow, highWaterWord]), oracle]
  simp [stationOne, exceptionZero, stateDecision, contextDecision, ensureDecision, limits,
    cast_one, widen_val]

end Minerva.Verification.Rhapsody.LocalPreflightExamples

/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.sparse_zero_floor_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.sparse_zero_floor_summary
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.empty_zero_exception_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.empty_zero_exception_boundary
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.station_refusal_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.station_refusal_first
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.exception_refusal_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.exception_refusal_second
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.live_refusal_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.live_refusal_third
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.exact_boundaries_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.exact_boundaries_accept
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.near_max_dense_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.near_max_dense_increment
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.maximal_high_water_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.maximal_high_water_fallback
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.stored_empty_row_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.stored_empty_row_rejected
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.saturated_sparse_increment' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.saturated_sparse_increment
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.maximal_station_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.maximal_station_observation
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.oversized_projection_is_model_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.oversized_projection_is_model_failure
/-- info: 'Minerva.Verification.Rhapsody.LocalPreflightExamples.gap_closure_preserves_oracle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.LocalPreflightExamples.gap_closure_preserves_oracle
