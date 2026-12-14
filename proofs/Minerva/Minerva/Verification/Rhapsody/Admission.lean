import StructuralAdmission.Funs
import Minerva.Verification.Rhapsody.StructuralReaders
import Minerva.Verification.Rhapsody.EditEnvelope

/-! Exact actual structural admission, including ordinary refusal payload/order.
Native realization, loans, compiler adequacy and complete assignment remain separate. -/

set_option linter.unusedSimpArgs false

namespace Minerva.Verification.Rhapsody.Admission

open Aeneas Aeneas.Std Result
open minerva Station Context StructuralReaders

abbrev Limits := rhapsody.common.Limits
abbrev Resource := rhapsody.common.Resource
abbrev Refusal := rhapsody.common.Error
abbrev Outcome := core.result.Result Unit Refusal

/-- Native usize observations widen without recovering counts lost to saturation. -/
theorem widen_val (value : Usize) : (UScalar.cast .U128 value).val = value.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]

def ensureDecision (resource : Resource) (required : U128) (limit : Usize) : Outcome :=
  if limit.val < required.val then .Err (.LimitExceeded resource limit required) else .Ok ()

/-- The actual count check returns the exact ordinary Rust payload. -/
theorem ensure_count_exact (resource : Resource) (required : U128) (limit : Usize) :
    rhapsody.core_1.ensure_count resource required limit = ok (ensureDecision resource required limit) := by
  by_cases failed : limit.val < required.val <;>
    simp [rhapsody.core_1.ensure_count, ensureDecision, lift, widen_val, failed]

/-- Context admission preserves station-before-exception refusal precedence. -/
def contextDecision (stations exceptions : Usize) (limits : Limits) : Outcome :=
  if limits.context_stations.val < stations.val then
    .Err (.LimitExceeded .ContextStations limits.context_stations (UScalar.cast .U128 stations))
  else ensureDecision .ContextExceptions (UScalar.cast .U128 exceptions) limits.context_exceptions

def stateDecision (stations exceptions : Usize) (live : U128) (limits : Limits) : Outcome :=
  match contextDecision stations exceptions limits with
  | .Err error => .Err error
  | .Ok _ => ensureDecision .LiveBindings live limits.live_bindings

/-- Exact actual check_context outcome from actual native-width reader returns. -/
theorem check_context_returned (context : WholeState) (limits : Limits) (stations exceptions : Usize)
    (stationCall : metis.dot_set.reads.DotSet.station_count context = ok stations)
    (exceptionCall : metis.dot_set.reads.DotSet.exceptions_len context = ok exceptions) :
    rhapsody.core_1.check_context context limits = ok (contextDecision stations exceptions limits) := by
  by_cases failed : limits.context_stations.val < stations.val <;>
    simp [rhapsody.core_1.check_context, stationCall, exceptionCall, ensure_count_exact,
    ensureDecision, contextDecision, lift, widen_val, failed,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame]

/-- Actual structural reads and admission are normal under collection-len premises.
Exceptions retain the explicit saturated formula, even if the Nat sum exceeds MAX. -/
theorem check_context_complete (context : WholeState) (limits : Limits) (within : Within context) :
    ∃ stations exceptions,
      metis.dot_set.reads.DotSet.station_count context = ok stations ∧
      metis.dot_set.reads.DotSet.exceptions_len context = ok exceptions ∧
      stations.val = storedStations context ∧
      exceptions.val = min (storedExceptions context) Usize.max ∧
      rhapsody.core_1.check_context_extraction_root context limits =
        ok (context, contextDecision stations exceptions limits) := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete context within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete context within.2
  exact ⟨stations, exceptions, stationCall, exceptionCall, stationValue, exceptionValue,
    by simp [rhapsody.core_1.check_context_extraction_root,
      check_context_returned context limits stations exceptions stationCall exceptionCall]⟩

/-- The actual generic state check reads its actual context, then checks live
bindings only after both context resources passed. -/
theorem check_state_returned {S : Type} (state : metis.causal_store.pair.Dotted S)
    (live : U128) (limits : Limits) (stations exceptions : Usize)
    (contextCall : rhapsody.core_1.check_context state.context limits =
      ok (contextDecision stations exceptions limits)) :
    rhapsody.core_1.check_state state live limits = ok (stateDecision stations exceptions live limits) := by
  cases decision : contextDecision stations exceptions limits <;>
    simp [rhapsody.core_1.check_state, metis.causal_store.pair.Dotted.impl.context, contextCall, decision,
    stateDecision, ensure_count_exact,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame]

/-- First refusal does not inspect exception lengths, even where that later
observation would fail in the executable collection model. -/
theorem check_context_station_refusal (context : WholeState) (limits : Limits) (stations : Usize)
    (stationCall : metis.dot_set.reads.DotSet.station_count context = ok stations)
    (failed : limits.context_stations.val < stations.val) :
    rhapsody.core_1.check_context context limits =
      ok (.Err (.LimitExceeded .ContextStations limits.context_stations (UScalar.cast .U128 stations))) := by
  simp [rhapsody.core_1.check_context, stationCall, lift, ensure_count_exact, ensureDecision,
    widen_val, failed, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- A model-only unrepresentable station length is an Aeneas failure, not
ordinary Rust LimitExceeded. The latter always lies inside the outer ok. -/
theorem check_context_model_failure (context : WholeState) (limits : Limits)
    (tooLarge : Usize.max < storedStations context) :
    rhapsody.core_1.check_context_extraction_root context limits = fail .maximumSizeExceeded := by
  simp [rhapsody.core_1.check_context_extraction_root, rhapsody.core_1.check_context,
    station_count_model_failure context tooLarge]

/-- Exact actual state outcome also retains the literal input state packet. -/
theorem check_state_complete (state : metis.causal_store.pair.Dotted (metis.dot_fun.DotFun U8))
    (live : U128) (limits : Limits) (within : Within state.context) :
    ∃ stations exceptions,
      stations.val = storedStations state.context ∧
      exceptions.val = min (storedExceptions state.context) Usize.max ∧
      rhapsody.core_1.check_state_extraction_root state live limits =
        ok (state, stateDecision stations exceptions live limits) := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete state.context within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete state.context within.2
  have contextCall := check_context_returned state.context limits stations exceptions stationCall exceptionCall
  exact ⟨stations, exceptions, stationValue, exceptionValue, by
    simp [rhapsody.core_1.check_state_extraction_root,
      check_state_returned state live limits stations exceptions contextCall]⟩

/-- The actual preflight clones and inserts exactly once, observes that projection,
and returns the original context with every ordinary outcome, including refusal. -/
theorem preflight_returned (context projected : WholeState) (limits : Limits) (dot : metis.dot.Dot)
    (live : U128) (novel : Bool) (stations exceptions : Usize)
    (insertCall : metis.dot_set.DotSet.insert context dot = ok (novel, projected))
    (contextCall : rhapsody.core_1.check_context projected limits =
      ok (contextDecision stations exceptions limits)) :
    rhapsody.core_1.preflight_context_extraction_root context limits dot live =
      ok (context, stateDecision stations exceptions live limits) := by
  have cloneCall : metis.dot_set.DotSet.Insts.CoreCloneClone.clone context = ok context := by
    simpa [metis.dot_set.dot_set_clone_extraction_root] using dot_set_clone_exact context
  cases decision : contextDecision stations exceptions limits <;>
    simp [rhapsody.core_1.preflight_context_extraction_root, rhapsody.core_1.preflight_context,
      cloneCall, insertCall, contextCall, stateDecision, decision, ensure_count_exact,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Representability concerns the actual projected collections, not the logical
prefix cardinality or an unconditional Nat-to-machine equality. -/
theorem preflight_complete (context projected : WholeState) (limits : Limits) (dot : metis.dot.Dot)
    (live : U128) (novel : Bool)
    (insertCall : metis.dot_set.DotSet.insert context dot = ok (novel, projected))
    (within : Within projected) :
    ∃ stations exceptions,
      metis.dot_set.reads.DotSet.station_count projected = ok stations ∧
      metis.dot_set.reads.DotSet.exceptions_len projected = ok exceptions ∧
      stations.val = storedStations projected ∧
      exceptions.val = min (storedExceptions projected) Usize.max ∧
      rhapsody.core_1.preflight_context_extraction_root context limits dot live =
        ok (context, stateDecision stations exceptions live limits) := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete projected within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete projected within.2
  exact ⟨stations, exceptions, stationCall, exceptionCall, stationValue, exceptionValue,
    preflight_returned context projected limits dot live novel stations exceptions insertCall
      (check_context_returned projected limits stations exceptions stationCall exceptionCall)⟩

theorem context_decision_ok_iff (stations exceptions : Usize) (limits : Limits) :
    contextDecision stations exceptions limits = .Ok () ↔
      stations.val ≤ limits.context_stations.val ∧ exceptions.val ≤ limits.context_exceptions.val := by
  unfold contextDecision ensureDecision
  split_ifs <;> simp_all [widen_val, not_lt]

/-- Below MAX, exact acceptance is equivalent to both unbounded structural Nat
ceilings, despite the real reader using saturating arithmetic. -/
theorem check_context_ok_iff_nonmax (context : WholeState) (limits : Limits)
    (within : Within context) (nonmax : limits.context_exceptions.val < Usize.max) :
    rhapsody.core_1.check_context context limits = ok (.Ok ()) ↔
      storedStations context ≤ limits.context_stations.val ∧
      storedExceptions context ≤ limits.context_exceptions.val := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete context within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete context within.2
  rw [check_context_returned context limits stations exceptions stationCall exceptionCall,
    Result.ok.injEq, context_decision_ok_iff, stationValue, exceptionValue,
    nonmax_exception_ceiling _ _ nonmax]

/-- At the maximal exception ceiling, the native saturated observation cannot
refuse on exceptions. No unsaturated Nat bound is inferred. -/
theorem check_context_ok_iff_max (context : WholeState) (limits : Limits)
    (within : Within context) (atMax : limits.context_exceptions.val = Usize.max) :
    rhapsody.core_1.check_context context limits = ok (.Ok ()) ↔
      storedStations context ≤ limits.context_stations.val := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete context within.1
  obtain ⟨exceptions, exceptionCall, _⟩ := exceptions_len_complete context within.2
  rw [check_context_returned context limits stations exceptions stationCall exceptionCall,
    Result.ok.injEq, context_decision_ok_iff, stationValue, atMax]
  have bounded : exceptions.val ≤ Usize.max := by scalar_tac
  simp [bounded]

/-- Complete representation equality transports the actual reader/admission
outcome, including collection-model failure, not only Nat count decisions. -/
theorem merged_admission_eq {merged projected : WholeState} (same : merged = projected)
    (limits : Limits) :
    rhapsody.core_1.check_context merged limits = rhapsody.core_1.check_context projected limits :=
  Context.read_eq same (fun context => rhapsody.core_1.check_context context limits)

/-- Existing actual observer/insertion/in-place returns identify the preflight
projection and native admission outcome. Post-insert collection representability
is explicit; this does not assume an admission return or complete caller execution. -/
theorem context_complete (store : DotFunObserved.Store U8) (held : WholeState)
    (dot : metis.dot.Dot) (limits : Limits) (live : U128)
    (canonical : WholeCanonical held)
    (covered : DotFunObserved.support store ⊆ (denoteWhole held).dots)
    (fresh : taggedDot dot ∉ DotFunObserved.support store)
    (projectionWithin : ∀ novel projected,
      metis.dot_set.DotSet.insert held dot = ok (novel, projected) → Within projected) :
    ∃ observed projectedNovel projected emittedNovel emitted merged stations exceptions,
      metis.dot_fun.dot_fun_observed_extraction_root store = ok (store, observed) ∧
      metis.dot_set.DotSet.insert held dot = ok (projectedNovel, projected) ∧
      metis.dot_set.DotSet.insert observed dot = ok (emittedNovel, emitted) ∧
      metis.dot_set.algebra.dot_set_merge_from_extraction_root held emitted = ok merged ∧
      EditEnvelope.Envelope store dot emitted ∧ merged = projected ∧
      stations.val = storedStations projected ∧
      exceptions.val = min (storedExceptions projected) Usize.max ∧
      rhapsody.core_1.preflight_context_extraction_root held limits dot live =
        ok (held, stateDecision stations exceptions live limits) ∧
      rhapsody.core_1.check_context merged limits = ok (contextDecision stations exceptions limits) := by
  obtain ⟨observed, projectedNovel, projected, emittedNovel, emitted, merged,
      observedCall, projectedCall, emittedCall, mergedCall, _, _, _, envelope, _, _, same⟩ :=
    EditEnvelope.context_complete store held dot canonical covered fresh
  obtain ⟨stations, exceptions, stationCall, exceptionCall, stationValue, exceptionValue, admitted⟩ :=
    preflight_complete held projected limits dot live projectedNovel projectedCall
      (projectionWithin projectedNovel projected projectedCall)
  refine ⟨observed, projectedNovel, projected, emittedNovel, emitted, merged, stations, exceptions,
    observedCall, projectedCall, emittedCall, mergedCall, envelope, same,
    stationValue, exceptionValue, admitted, ?_⟩
  rw [merged_admission_eq same]
  exact check_context_returned projected limits stations exceptions stationCall exceptionCall

end Minerva.Verification.Rhapsody.Admission

/-- info: 'Minerva.Verification.Rhapsody.Admission.widen_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.widen_val

/-- info: 'Minerva.Verification.Rhapsody.Admission.ensure_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.ensure_count_exact

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_context_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_context_returned

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_context_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_context_complete

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_state_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_state_returned

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_context_station_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_context_station_refusal

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_context_model_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_context_model_failure

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_state_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_state_complete

/-- info: 'Minerva.Verification.Rhapsody.Admission.preflight_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.preflight_returned

/-- info: 'Minerva.Verification.Rhapsody.Admission.preflight_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.preflight_complete

/-- info: 'Minerva.Verification.Rhapsody.Admission.context_decision_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.context_decision_ok_iff

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_context_ok_iff_nonmax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_context_ok_iff_nonmax

/-- info: 'Minerva.Verification.Rhapsody.Admission.check_context_ok_iff_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.check_context_ok_iff_max

/-- info: 'Minerva.Verification.Rhapsody.Admission.merged_admission_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.merged_admission_eq

/-- info: 'Minerva.Verification.Rhapsody.Admission.context_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Admission.context_complete
