import Issy.Lifecycle.SharedBoundsIntuit
import Minerva.Verification.Issy.SharedBoundsNativeObservation
import Minerva.Verification.Issy.SharedBoundsFollowupJudgement

/-! Complete normal returns of the captured shared-allowance observation adapter.

The actual adapter supplies its observation, class, canonical tables, and reached
generated calls. Decoding preserves every error stage and payload and the complete
outcome/scratch pair. Successful judgements retain their original query and source
contract. Only forcing of a formula or its negation transports along the actual
returned-owner followup. Native owner/loan identity, compiler adequacy, issuance,
and reachable-prefix or unwind correspondence remain external assumptions.
-/

namespace Minerva.Verification.Issy.SharedBoundsObserverGenerated

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsGenerated SharedBoundsFutureCore SharedBoundsFrame
open SharedBoundsNativeObservation SharedBoundsFollowup SharedBoundsFollowupJudgement
open SharedBoundsWeightedExecution

/-- Exhaustive stage decoding retains the actual generated error payload. -/
def decodeError : shared_bounds_intuit.ObserverError → bounds_intuit.ObserverError
  | .Frame error => .Frame error
  | .Model error => .Model error
  | .Formula error => .Formula error
  | .Query error => .Query error
  | .Evaluation refusal => .Evaluation refusal

def decodeOutcome : core.result.Result intuit.evaluate.Judgement shared_bounds_intuit.ObserverError →
    core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError
  | .Ok judgement => .Ok judgement
  | .Err error => .Err (decodeError error)

def decodePair (pair : core.result.Result intuit.evaluate.Judgement
    shared_bounds_intuit.ObserverError × Slice Bool) :
    core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError × Slice Bool :=
  (decodeOutcome pair.1, pair.2)

/-- The existing semantic world is encoded as the generated query's index. -/
def classPoint (value : HistoricalClass) : Usize :=
  Usize.ofNat (classWorld value).val (by
    have inside := (classWorld value).isLt
    scalar_tac)

private theorem class_point_val (value : HistoricalClass) :
    (classPoint value).val = (classWorld value).val := by
  unfold classPoint
  scalar_tac

/-- This is the rejection site for a mutation of the actual canonical tables. -/
theorem canonical_tables_exact :
    Array.to_slice shared_bounds_intuit.ACCESS = observerFrame.access ∧
    Array.to_slice shared_bounds_intuit.VALUES = observerModel.values := by
  unfold shared_bounds_intuit.ACCESS shared_bounds_intuit.VALUES
  exact ⟨rfl, rfl⟩

/-- The actual captured equation, including the class-world call and all five
error branches, supplies the complete reached-call contact. This is the rejection
site for wrong world selection, error stage, or evaluation-refusal payload. -/
theorem reached_calls_exact (value : HistoricalClass) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement shared_bounds_intuit.ObserverError × Slice Bool)
    (actual : shared_bounds_intuit.evaluate_class value
      (Array.to_slice shared_bounds_intuit.ACCESS) (Array.to_slice shared_bounds_intuit.VALUES)
      nodes scratch construction evaluation = .ok pair) :
    ReachedCalls observerFrame.access observerModel.values nodes (classPoint value) scratch
      construction evaluation (decodePair pair) := by
  have classWorldActual : shared_bounds_intuit.class_world value = .ok (classPoint value) := by
    cases value <;> rfl
  rw [canonical_tables_exact.1, canonical_tables_exact.2] at actual
  obtain ⟨frameResult, frameActual, frameContract⟩ :=
    Intuit.Frame.construct 8#usize observerFrame.access construction
  rw [shared_bounds_intuit.evaluate_class, frameActual] at actual
  simp only [bind_tc_ok] at actual
  cases frameResult with
  | Err error =>
    have equal := Result.ok.inj actual
    rw [← equal]
    exact ⟨frameActual, rfl⟩
  | Ok frame =>
    have frameEqual : frame = observerFrame := frameContract.1
    subst frame
    dsimp only at actual
    obtain ⟨modelResult, modelActual, modelContract⟩ :=
      Intuit.Model.construct observerFrame observerFrame_valid 2#usize
        observerModel.values construction
    rw [modelActual] at actual
    simp only [bind_tc_ok] at actual
    cases modelResult with
    | Err error =>
      have equal := Result.ok.inj actual
      rw [← equal]
      exact ⟨frameActual, modelActual, rfl⟩
    | Ok model =>
      have modelEqual : model = observerModel := modelContract.1
      subst model
      dsimp only at actual
      obtain ⟨formulaResult, formulaActual, formulaContract⟩ :=
        Intuit.Formula.construct 2#usize nodes construction
      rw [formulaActual] at actual
      simp only [bind_tc_ok] at actual
      cases formulaResult with
      | Err error =>
        have equal := Result.ok.inj actual
        rw [← equal]
        exact ⟨frameActual, modelActual, formulaActual, rfl⟩
      | Ok formula =>
        have formulaEqual : formula = ⟨2#usize, nodes⟩ := formulaContract.1
        subst formula
        dsimp only at actual
        rw [classWorldActual] at actual
        simp only [bind_tc_ok] at actual
        obtain ⟨queryResult, queryActual, queryContract⟩ :=
          Intuit.Query.construct observerModel ⟨2#usize, nodes⟩ (classPoint value)
        rw [queryActual] at actual
        simp only [bind_tc_ok] at actual
        cases queryResult with
        | Err error =>
          have equal := Result.ok.inj actual
          rw [← equal]
          exact ⟨frameActual, modelActual, formulaActual, queryActual, rfl⟩
        | Ok query =>
          dsimp only at actual
          have constructed : ConstructedCalls observerFrame.access observerModel.values nodes
              (classPoint value) construction query :=
            ⟨frameActual, modelActual, formulaActual, queryActual⟩
          have modelValid : Intuit.Model.Valid query.model := by
            rw [queryContract.1.1]
            exact observerModel_valid
          have formulaReady := (Intuit.Formula.new_eq_ok_iff _ _ _ _).mp formulaActual
          have queryValid := Intuit.Query.valid_of_query observerModel ⟨2#usize, nodes⟩
            (classPoint value) formulaReady.2.2.2.2.1 formulaReady.2.2.2.1 query queryActual
          obtain ⟨⟨result, updated⟩, evaluated, _⟩ :=
            Intuit.Evaluation.evaluate query modelValid queryValid scratch evaluation
          rw [evaluated] at actual
          simp only [bind_tc_ok] at actual
          cases result with
          | Err refusal =>
            have equal := Result.ok.inj actual
            rw [← equal]
            exact ⟨query, constructed, evaluated⟩
          | Ok judgement =>
            have equal := Result.ok.inj actual
            rw [← equal]
            exact ⟨query, constructed, evaluated⟩

private theorem observation_contact (owner : SharedBounds)
    (access : Array Bool 64#usize) (values : Array Bool 16#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits)
    (answer : shared_bounds_intuit.SharedBoundsAnswer)
    (buffers : Array Bool 64#usize × Array Bool 16#usize) (updated : Slice Bool)
    (actual : shared_bounds_intuit.observe_evaluate owner access values nodes scratch
      construction evaluation = .ok (answer, buffers, updated)) :
    answer.view = (⟨owner⟩ : Observation) ∧ answer.«class» = historicalClass owner ∧
    buffers = (shared_bounds_intuit.ACCESS, shared_bounds_intuit.VALUES) ∧
    SharedBounds.observe owner = .ok answer.view ∧
    Observation.historical_class answer.view = .ok answer.«class» ∧
    ReachedCalls observerFrame.access observerModel.values nodes (classPoint answer.«class»)
      scratch construction evaluation (decodePair (answer.outcome, updated)) := by
  rw [shared_bounds_intuit.observe_evaluate, observe_exact] at actual
  simp only [bind_tc_ok] at actual
  rw [shared_bounds_intuit.evaluate_observed, historical_class_exact] at actual
  simp only [bind_tc_ok, lift] at actual
  cases evaluated : shared_bounds_intuit.evaluate_class (historicalClass owner)
      (Array.to_slice shared_bounds_intuit.ACCESS) (Array.to_slice shared_bounds_intuit.VALUES)
      nodes scratch construction evaluation with
  | fail error => simp only [evaluated, bind_tc_fail] at actual; cases actual
  | div => simp only [evaluated, bind_tc_div] at actual; cases actual
  | ok pair =>
    rcases pair with ⟨result, final⟩
    rw [evaluated] at actual
    simp only [bind_tc_ok] at actual
    have equal := Result.ok.inj actual
    have answerEqual : (⟨⟨owner⟩, historicalClass owner, result⟩ :
        shared_bounds_intuit.SharedBoundsAnswer) = answer := congrArg Prod.fst equal
    have buffersEqual : (shared_bounds_intuit.ACCESS, shared_bounds_intuit.VALUES) = buffers :=
      congrArg (fun returned => returned.2.1) equal
    have finalEqual : final = updated := congrArg (fun returned => returned.2.2) equal
    subst answer buffers updated
    exact ⟨rfl, rfl, rfl, observe_exact owner, historical_class_exact ⟨owner⟩,
      reached_calls_exact _ nodes scratch construction evaluation (result, final) evaluated⟩

/-- A captured normal observation return supplies association and all stages.
The only semantic interpretation premise names the intended raw formula. -/
theorem generated_observation_returned (source : State)
    (access : Array Bool 64#usize) (values : Array Bool 16#usize)
    (nodes : Slice intuit.formula.Node) (formula : IFormula)
    (formulaContact : CanonicalFormulaContact nodes formula)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (answer : shared_bounds_intuit.SharedBoundsAnswer)
    (buffers : Array Bool 64#usize × Array Bool 16#usize) (updated : Slice Bool)
    (actual : shared_bounds_intuit.observe_evaluate source.val access values nodes scratch
      construction evaluation = .ok (answer, buffers, updated)) :
    answer.view = (⟨source.val⟩ : Observation) ∧
    answer.«class» = historicalClass source.val ∧
    SharedBounds.observe source.val = .ok answer.view ∧
    Observation.historical_class answer.view = .ok answer.«class» ∧
    buffers = (shared_bounds_intuit.ACCESS, shared_bounds_intuit.VALUES) ∧
    Array.to_slice buffers.1 = observerFrame.access ∧
    Array.to_slice buffers.2 = observerModel.values ∧
    StageOutcome observerFrame.access observerModel.values nodes (classPoint answer.«class»)
      scratch construction evaluation (decodePair (answer.outcome, updated)) ∧
    ∀ judgement, answer.outcome = .Ok judgement →
      SuccessOutcome source formula observerFrame.access observerModel.values nodes
        (classPoint answer.«class») scratch construction evaluation judgement updated := by
  obtain ⟨view, value, arrays, observed, classified, reached⟩ := observation_contact source.val
    access values nodes scratch construction evaluation answer buffers updated actual
  have contact : ObservedClassContact source.val answer.view answer.«class»
      (classPoint answer.«class») := ⟨observed, classified, class_point_val _⟩
  obtain ⟨stage, successes⟩ := returned_judgement_contact source.val source rfl answer.view
    answer.«class» (classPoint answer.«class») contact observerFrame.access observerModel.values
    ⟨rfl, rfl⟩ nodes formula formulaContact scratch construction evaluation
    (decodePair (answer.outcome, updated)) reached
  refine ⟨view, value, observed, classified, arrays, ?_, ?_, stage, ?_⟩
  · rw [arrays]
    exact canonical_tables_exact.1
  · rw [arrays]
    exact canonical_tables_exact.2
  · intro judgement accepted
    exact successes judgement (by simp only [decodePair, decodeOutcome, accepted])

/-- The actual captured old judgement retains its source/query contract while
its decisive evidence transports along the complete returned-owner followup. -/
theorem generated_followup_transport (source : State)
    (access : Array Bool 64#usize) (values : Array Bool 16#usize)
    (nodes : Slice intuit.formula.Node) (formula : IFormula)
    (formulaContact : CanonicalFormulaContact nodes formula)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (answer : shared_bounds_intuit.SharedBoundsAnswer)
    (buffers : Array Bool 64#usize × Array Bool 16#usize) (updated : Slice Bool)
    (observationActual : shared_bounds_intuit.observe_evaluate source.val access values nodes scratch
      construction evaluation = .ok (answer, buffers, updated))
    (firstRequest : Request) (returned : TwoReply)
    (followupActual : SharedBounds.invoke_with_followup source.val firstRequest = .ok returned) :
    answer.view = (⟨source.val⟩ : Observation) ∧
    answer.«class» = historicalClass source.val ∧
    buffers = (shared_bounds_intuit.ACCESS, shared_bounds_intuit.VALUES) ∧
    StageOutcome observerFrame.access observerModel.values nodes (classPoint answer.«class»)
      scratch construction evaluation (decodePair (answer.outcome, updated)) ∧
    (followupReceipts source firstRequest).map Subtype.val =
      [(firstRequest, (⟨returned.first, (afterCall source firstRequest).val⟩ : Reply)),
        (followupRequest returned.first, (⟨returned.second, returned.owner⟩ : Reply))] ∧
    execution.calls.Path (followupReceipts source firstRequest) source
      (returnedState source firstRequest returned followupActual) ∧
    calls.Path ((followupReceipts source firstRequest).map Subtype.val) source
      (returnedState source firstRequest returned followupActual) ∧
    ∀ judgement, answer.outcome = .Ok judgement →
      SuccessOutcome source formula observerFrame.access observerModel.values nodes
        (classPoint answer.«class») scratch construction evaluation judgement updated ∧
      (judgement.truth = .Forced → actualModel.Forces
        ⟨returnedState source firstRequest returned followupActual⟩ formula) ∧
      (judgement.truth = .NegationForced → actualModel.Forces
        ⟨returnedState source firstRequest returned followupActual⟩ formula.neg) := by
  obtain ⟨view, value, arrays, observed, classified, reached⟩ := observation_contact source.val
    access values nodes scratch construction evaluation answer buffers updated observationActual
  have contact : ObservedClassContact source.val answer.view answer.«class»
      (classPoint answer.«class») := ⟨observed, classified, class_point_val _⟩
  obtain ⟨stage, events, weighted, path, transported⟩ :=
    returned_judgement_transport source.val source rfl answer.view answer.«class»
      (classPoint answer.«class») contact observerFrame.access observerModel.values ⟨rfl, rfl⟩
      nodes formula formulaContact scratch construction evaluation
      (decodePair (answer.outcome, updated)) reached firstRequest returned followupActual
  refine ⟨view, value, arrays, stage, events, weighted, path, ?_⟩
  intro judgement accepted
  exact transported judgement (by simp only [decodePair, decodeOutcome, accepted])

end Minerva.Verification.Issy.SharedBoundsObserverGenerated

/-- info: 'Minerva.Verification.Issy.SharedBoundsObserverGenerated.canonical_tables_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsObserverGenerated.canonical_tables_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsObserverGenerated.reached_calls_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsObserverGenerated.reached_calls_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsObserverGenerated.generated_observation_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsObserverGenerated.generated_observation_returned

/-- info: 'Minerva.Verification.Issy.SharedBoundsObserverGenerated.generated_followup_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsObserverGenerated.generated_followup_transport
