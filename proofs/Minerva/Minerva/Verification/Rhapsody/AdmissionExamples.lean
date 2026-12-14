import Minerva.Verification.Rhapsody.Admission
import Minerva.Order.FiniteSupportCompatibility

/-! Actual return and symbolic boundary controls. No huge native container is constructed. -/

namespace Minerva.Verification.Rhapsody.AdmissionExamples

attribute [local simp] Minerva.Order.FiniteSupportCompatibility.unionNat_exact
  Minerva.Order.FiniteSupportCompatibility.unionPair_exact
  Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
  Minerva.Order.FiniteSupportCompatibility.interval_exact
  Minerva.Order.FiniteSupportCompatibility.tag_exact

open Aeneas Aeneas.Std Result
open minerva Station Context StructuralReaders Admission

private def empty : WholeState := { stations := { entries := [] } }
private def sparse : WholeState := { stations := { entries := [
  (7#u32, { floor := 0#u64, above := { entries := [3#u64] } })] } }
private def event : metis.dot.Dot := ⟨7#u32, ⟨3#u64, by decide⟩⟩
private def limits (live stations exceptions : Usize) : Limits := ⟨live, stations, exceptions⟩

private theorem cast_one : UScalar.cast .U128 1#usize = 1#u128 :=
  UScalar.eq_of_val_eq (by rw [widen_val]; rfl)

private theorem sparse_insertion :
    ∃ novel, metis.dot_set.DotSet.insert empty event = ok (novel, sparse) := by
  have canonical : WholeCanonical empty := by simp [empty, WholeCanonical, RowsOrdered]
  obtain ⟨⟨novel, projected⟩, call, projectedCanonical, meaning⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec empty event canonical)
  have sparseCanonical : WholeCanonical sparse := by
    norm_num [sparse, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  have same := whole_eq_of_denote_eq projectedCanonical sparseCanonical (by
    apply pure.FrameSupport.ext
    rw [meaning]
    norm_num [empty, sparse, event, taggedDot, denoteWhole, denoteRows, taggedRow,
      denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty])
  refine ⟨novel, ?_⟩
  change projected = sparse at same
  rw [same] at call
  exact call

private theorem sparse_preflight (ceiling : Limits) (live : U128) :
    rhapsody.core_1.preflight_context_extraction_root empty ceiling event live =
      ok (empty, stateDecision 1#usize 1#usize live ceiling) := by
  obtain ⟨novel, insertion⟩ := sparse_insertion
  have within : Within sparse := by
    norm_num [Within, RowsWithin, sparse, storedStations]
    scalar_tac
  obtain ⟨stations, exceptions, _, _, stationValue, exceptionValue, call⟩ :=
    preflight_complete empty sparse ceiling event live novel insertion within
  have stationOne : stations = 1#usize := UScalar.eq_of_val_eq (by
    simpa [storedStations, sparse] using stationValue)
  have exceptionOne : exceptions = 1#usize := UScalar.eq_of_val_eq (by
    simpa [storedExceptions, sparse, Nat.min_eq_left (show 1 ≤ Usize.max by scalar_tac)] using exceptionValue)
  simpa [stationOne, exceptionOne] using call

/-- Equality at zero accepts, while its immediate successor reports exact fields. -/
theorem zero_count_boundary :
    rhapsody.core_1.ensure_count .LiveBindings 0#u128 0#usize = ok (.Ok ()) ∧
      rhapsody.core_1.ensure_count .LiveBindings 1#u128 0#usize =
        ok (.Err (.LimitExceeded .LiveBindings 0#usize 1#u128)) := by
  simp [ensure_count_exact, ensureDecision]

/-- Three failing resources refuse first on projected station count. -/
theorem station_refusal_first :
    rhapsody.core_1.preflight_context_extraction_root empty (limits 0#usize 0#usize 0#usize) event 1#u128 =
      ok (empty, .Err (.LimitExceeded .ContextStations 0#usize 1#u128)) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one]

/-- Once stations fit, sparse exceptions precede live bindings. -/
theorem exception_refusal_second :
    rhapsody.core_1.preflight_context_extraction_root empty (limits 0#usize 1#usize 0#usize) event 1#u128 =
      ok (empty, .Err (.LimitExceeded .ContextExceptions 0#usize 1#u128)) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one]

/-- The live check retains its exact required count after both context checks fit. -/
theorem live_refusal_third :
    rhapsody.core_1.preflight_context_extraction_root empty (limits 0#usize 1#usize 1#usize) event 1#u128 =
      ok (empty, .Err (.LimitExceeded .LiveBindings 0#usize 1#u128)) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one]

/-- Exact structural ceilings accept; the selector packet still retains input. -/
theorem exact_preflight_boundary :
    rhapsody.core_1.preflight_context_extraction_root empty (limits 1#usize 1#usize 1#usize) event 1#u128 =
      ok (empty, .Ok ()) := by
  rw [sparse_preflight]
  norm_num [stateDecision, contextDecision, ensureDecision, limits, cast_one]

/-- Symbolic saturation discards excess before widening, without postulating a
native container large enough to realize this Nat total. -/
theorem saturation_is_not_nat_equality :
    min (Usize.max + 1) Usize.max = Usize.max ∧ ¬ Usize.max + 1 ≤ Usize.max := by
  omega

/-- Model-only len failure is outside the ordinary Rust error Result. -/
theorem model_failure_is_not_limit_exceeded (context : WholeState) (ceiling : Limits)
    (tooLarge : Usize.max < storedStations context) (required : U128) :
    rhapsody.core_1.check_context_extraction_root context ceiling ≠
      ok (context, .Err (.LimitExceeded .ContextStations ceiling.context_stations required)) := by
  rw [check_context_model_failure context ceiling tooLarge]
  intro impossible
  cases impossible

private def compactMax : WholeState := { stations := { entries := [
  (7#u32, { floor := 18446744073709551615#u64, above := { entries := [] } })] } }

/-- Actual native-width readers ignore even a MAX compact prefix. -/
theorem compact_max_returns :
    metis.dot_set.reads.dot_set_station_count_extraction_root compactMax = ok (compactMax, 1#usize) ∧
      metis.dot_set.reads.dot_set_exceptions_len_extraction_root compactMax = ok (compactMax, 0#usize) := by
  have within : Within compactMax := by
    norm_num [Within, RowsWithin, compactMax, storedStations]
    scalar_tac
  obtain ⟨stations, exceptions, stationCall, exceptionCall, stationValue, exceptionValue⟩ :=
    StructuralReaders.complete compactMax within
  have stationOne : stations = 1#usize := UScalar.eq_of_val_eq (by
    simpa [storedStations, compactMax] using stationValue)
  have exceptionZero : exceptions = 0#usize := UScalar.eq_of_val_eq (by
    simpa [storedExceptions, compactMax] using exceptionValue)
  exact ⟨by simpa [stationOne] using stationCall, by simpa [exceptionZero] using exceptionCall⟩

/-- MAX exception ceilings admit the saturated read whenever station count fits;
this generic actual-return law makes no unsaturated total-cardinality claim. -/
theorem maximal_exception_ceiling (context : WholeState) (ceiling : Limits)
    (within : Within context) (maximal : ceiling.context_exceptions.val = Usize.max)
    (stationsFit : storedStations context ≤ ceiling.context_stations.val) :
    rhapsody.core_1.check_context context ceiling = ok (.Ok ()) :=
  (check_context_ok_iff_max context ceiling within maximal).mpr stationsFit

end Minerva.Verification.Rhapsody.AdmissionExamples

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.zero_count_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.zero_count_boundary

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.station_refusal_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.station_refusal_first

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.exception_refusal_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.exception_refusal_second

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.live_refusal_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.live_refusal_third

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.exact_preflight_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.exact_preflight_boundary

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.saturation_is_not_nat_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.saturation_is_not_nat_equality

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.model_failure_is_not_limit_exceeded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.model_failure_is_not_limit_exceeded

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.compact_max_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.compact_max_returns

/-- info: 'Minerva.Verification.Rhapsody.AdmissionExamples.maximal_exception_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.AdmissionExamples.maximal_exception_ceiling
