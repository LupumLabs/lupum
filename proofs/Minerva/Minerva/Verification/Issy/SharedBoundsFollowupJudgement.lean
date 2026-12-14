import Minerva.Verification.Issy.SharedBoundsNativeObservation
import Minerva.Verification.Issy.SharedBoundsFollowup

/-! Returned observation contracts along the actual bounded continuation.

The old query and its complete stage/success contracts stay at their source.
Only forcing of a formula or its negation persists to the returned owner in the
fixed full generated-call relation. A fresh successful observation agrees with
that evidence; a fresh refusal retains its stage and scratch contract. Neither
may resolve in either direction. Native decoding, issuance, and compiler contact
remain the assumptions of the imported observation boundary.
-/

namespace Minerva.Verification.Issy.SharedBoundsFollowupJudgement

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsGenerated SharedBoundsFutureCore SharedBoundsFrame
open SharedBoundsWeightedExecution SharedBoundsNativeObservation SharedBoundsFollowup

/-- The endpoint uses the actual returned owner and the proved validity of that
return. It carries no native identity or observation provenance. -/
def returnedState (source : State) (firstRequest : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val firstRequest = .ok returned) : State :=
  ⟨returned.owner, followup_valid_preserved source.val source.property firstRequest returned actual⟩

theorem returned_owner_path (source : State) (firstRequest : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val firstRequest = .ok returned) :
    (followupReceipts source firstRequest).map Subtype.val =
      [(firstRequest, (⟨returned.first, (afterCall source firstRequest).val⟩ : Reply)),
        (followupRequest returned.first, (⟨returned.second, returned.owner⟩ : Reply))] ∧
    execution.calls.Path (followupReceipts source firstRequest) source
      (returnedState source firstRequest returned actual) ∧
    calls.Path ((followupReceipts source firstRequest).map Subtype.val) source
      (returnedState source firstRequest returned actual) := by
  obtain ⟨owner, events, weighted, path⟩ :=
    followup_actual_path source firstRequest returned actual
  have endpoint : afterFollowup source firstRequest =
      returnedState source firstRequest returned actual := Subtype.ext owner
  exact ⟨events, endpoint ▸ weighted, endpoint ▸ path⟩

private theorem success_transport (source target : State) (formula : IFormula)
    (access values : Slice Bool) (nodes : Slice intuit.formula.Node) (point : Usize)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) (updated : Slice Bool)
    (successful : SuccessOutcome source formula access values nodes point scratch
      construction evaluation judgement updated) (reachable : calls.Reach source target) :
    (judgement.truth = .Forced → actualModel.Forces ⟨target⟩ formula) ∧
    (judgement.truth = .NegationForced → actualModel.Forces ⟨target⟩ formula.neg) := by
  obtain ⟨query, constructed, evaluated, modelValid, queryValid, publicOutcome,
    subject, work, preserved, classified⟩ := successful
  constructor
  · intro truth
    exact actualModel.forces_mono formula reachable
      (by simpa only [truth, Intuit.ForcesTruth] using classified)
  · intro truth
    exact actualModel.forces_mono formula.neg reachable
      (by simpa only [truth, Intuit.ForcesTruth] using classified)

/-- Preserve the supplied complete source return and its original query, retain
the actual two-event receipt path, and transport just the two persistent cases.
No old judgement is relabelled with the returned owner or a fresh query. -/
theorem returned_judgement_transport (decodedOwner : SharedBounds) (source : State)
    (decoded : FaithfulNativeOwnerDecoding decodedOwner source)
    (view : Observation) (value : HistoricalClass) (point : Usize)
    (observation : ObservedClassContact decodedOwner view value point)
    (access values : Slice Bool) (tables : CanonicalTableContact access values)
    (nodes : Slice intuit.formula.Node) (formula : IFormula)
    (formulaContact : CanonicalFormulaContact nodes formula)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError × Slice Bool)
    (reached : ReachedCalls access values nodes point scratch construction evaluation pair)
    (firstRequest : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val firstRequest = .ok returned) :
    StageOutcome access values nodes point scratch construction evaluation pair ∧
    (followupReceipts source firstRequest).map Subtype.val =
      [(firstRequest, (⟨returned.first, (afterCall source firstRequest).val⟩ : Reply)),
        (followupRequest returned.first, (⟨returned.second, returned.owner⟩ : Reply))] ∧
    execution.calls.Path (followupReceipts source firstRequest) source
      (returnedState source firstRequest returned actual) ∧
    calls.Path ((followupReceipts source firstRequest).map Subtype.val) source
      (returnedState source firstRequest returned actual) ∧
    ∀ judgement, pair.1 = .Ok judgement →
      SuccessOutcome source formula access values nodes point scratch construction evaluation
        judgement pair.2 ∧
      (judgement.truth = .Forced → actualModel.Forces
        ⟨returnedState source firstRequest returned actual⟩ formula) ∧
      (judgement.truth = .NegationForced → actualModel.Forces
        ⟨returnedState source firstRequest returned actual⟩ formula.neg) := by
  obtain ⟨stage, successes⟩ := returned_judgement_contact decodedOwner source decoded
    view value point observation access values tables nodes formula formulaContact scratch
    construction evaluation pair reached
  obtain ⟨events, weighted, path⟩ := returned_owner_path source firstRequest returned actual
  refine ⟨stage, events, weighted, path, ?_⟩
  intro judgement accepted
  have successful := successes judgement accepted
  exact ⟨successful, success_transport source _ formula access values nodes point scratch
    construction evaluation judgement pair.2 successful path.reach⟩

private theorem truth_of_forcing (source : State) (formula : IFormula)
    (truth : intuit.evaluate.Truth)
    (classified : Intuit.ForcesTruth actualModel ⟨source⟩ formula truth)
    (forced : actualModel.Forces ⟨source⟩ formula) : truth = .Forced := by
  cases truth with
  | Forced => rfl
  | Neither => exact False.elim (classified.1 forced)
  | NegationForced => exact False.elim (classified ⟨source⟩ le_rfl forced)

private theorem truth_of_negation (source : State) (formula : IFormula)
    (truth : intuit.evaluate.Truth)
    (classified : Intuit.ForcesTruth actualModel ⟨source⟩ formula truth)
    (forced : actualModel.Forces ⟨source⟩ formula.neg) : truth = .NegationForced := by
  cases truth with
  | Forced => exact False.elim (forced ⟨source⟩ le_rfl classified)
  | Neither => exact False.elim (classified.2 forced)
  | NegationForced => rfl

/-- A fresh complete return may refuse at any reached stage. Agreement is stated
only for an actual fresh Ok judgement of the same formula at the returned owner.
Both successful queries keep their complete individual contracts. -/
theorem fresh_success_agreement (source : State) (firstRequest : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val firstRequest = .ok returned)
    (formula : IFormula) (oldAccess oldValues : Slice Bool)
    (oldNodes : Slice intuit.formula.Node) (oldPoint : Usize) (oldScratch : Slice Bool)
    (oldConstruction oldEvaluation : intuit.error.Limits)
    (oldJudgement : intuit.evaluate.Judgement) (oldUpdated : Slice Bool)
    (oldSuccess : SuccessOutcome source formula oldAccess oldValues oldNodes oldPoint oldScratch
      oldConstruction oldEvaluation oldJudgement oldUpdated)
    (decodedOwner : SharedBounds)
    (decoded : FaithfulNativeOwnerDecoding decodedOwner
      (returnedState source firstRequest returned actual))
    (view : Observation) (value : HistoricalClass) (point : Usize)
    (observation : ObservedClassContact decodedOwner view value point)
    (access values : Slice Bool) (tables : CanonicalTableContact access values)
    (nodes : Slice intuit.formula.Node) (formulaContact : CanonicalFormulaContact nodes formula)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError × Slice Bool)
    (reached : ReachedCalls access values nodes point scratch construction evaluation pair) :
    SuccessOutcome source formula oldAccess oldValues oldNodes oldPoint oldScratch
      oldConstruction oldEvaluation oldJudgement oldUpdated ∧
    StageOutcome access values nodes point scratch construction evaluation pair ∧
    ∀ judgement, pair.1 = .Ok judgement →
      SuccessOutcome (returnedState source firstRequest returned actual) formula access values
        nodes point scratch construction evaluation judgement pair.2 ∧
      (oldJudgement.truth = .Forced → judgement.truth = .Forced) ∧
      (oldJudgement.truth = .NegationForced → judgement.truth = .NegationForced) := by
  obtain ⟨stage, successes⟩ := returned_judgement_contact decodedOwner _ decoded view value
    point observation access values tables nodes formula formulaContact scratch construction
    evaluation pair reached
  have reachable := (returned_owner_path source firstRequest returned actual).2.2.reach
  have transported := success_transport source _ formula oldAccess oldValues oldNodes oldPoint
    oldScratch oldConstruction oldEvaluation oldJudgement oldUpdated oldSuccess reachable
  refine ⟨oldSuccess, stage, ?_⟩
  intro judgement accepted
  have successful := successes judgement accepted
  obtain ⟨query, constructed, evaluated, modelValid, queryValid, publicOutcome,
    subject, work, preserved, classified⟩ := successful
  exact ⟨successes judgement accepted,
    fun forced => truth_of_forcing _ formula judgement.truth classified (transported.1 forced),
    fun forced => truth_of_negation _ formula judgement.truth classified (transported.2 forced)⟩

/-- Concrete inputs for the generated atom-query controls. The extra scratch
cell is outside the eight-cell query region. -/
def controlNodes : Slice intuit.formula.Node := ⟨[.Atom 0#usize], by scalar_tac⟩
def controlScratch : Slice Bool :=
  ⟨[false, false, false, false, false, false, false, false, true], by scalar_tac⟩
def controlLimits : intuit.error.Limits := ⟨8#usize, 2#usize, 1#usize, 64#usize, 65536#usize⟩
def controlQuery (point : Usize) : intuit.query.Query :=
  ⟨observerModel, ⟨2#usize, controlNodes⟩, point, 8#usize⟩

private theorem control_nodes_valid : Intuit.Formula.Valid 2 controlNodes := by
  intro ⟨position, inside⟩
  change position < 1 at inside
  have zero : position = 0 := by omega
  subst position
  change (0 : Nat) < 2
  decide

private theorem control_constructed (point : Usize) (inside : point.val < 8) :
    ConstructedCalls observerFrame.access observerModel.values controlNodes point controlLimits
      (controlQuery point) := by
  constructor
  · apply (Intuit.Frame.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by decide, by decide, observerFrame_valid, by decide⟩
  constructor
  · apply (Intuit.Model.new_eq_ok_iff _ observerFrame_valid _ _ _ _).mpr
    exact ⟨rfl, by decide, by decide, by decide, by decide, observerModel_valid, by decide⟩
  constructor
  · apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by decide, by decide, by decide, control_nodes_valid, by decide⟩
  · apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, inside, ?_⟩
    change (8 : Nat) ≤ core.num.Usize.MAX.val
    scalar_tac

private abbrev control_checked (point : Usize) (inside : point.val < 8) :=
  Intuit.Query.valid_of_query observerModel ⟨2#usize, controlNodes⟩ point control_nodes_valid
    (by decide) (controlQuery point) (control_constructed point inside).2.2.2

private theorem control_ready (point : Usize) (inside : point.val < 8) :
    Intuit.Evaluation.Ready (controlQuery point) observerModel_valid
      (control_checked point inside) controlScratch controlLimits := by
  constructor
  · constructor <;> simp [controlQuery, observerModel, observerFrame, controlNodes,
      controlScratch, controlLimits]
  · unfold Intuit.Evaluation.work
    change 9 + (if _ then 0 else 8) ≤ 65536
    split <;> decide

private theorem control_observation (source : State) (point : Usize)
    (associated : point.val = (classify source).val) :
    ∃ judgement updated,
      intuit.evaluate.Query.evaluate (controlQuery point) controlScratch controlLimits =
        .ok (.Ok judgement, updated) ∧
      StageOutcome observerFrame.access observerModel.values controlNodes point controlScratch
        controlLimits controlLimits (.Ok judgement, updated) ∧
      SuccessOutcome source P observerFrame.access observerModel.values controlNodes point
        controlScratch controlLimits controlLimits judgement updated := by
  have inside : point.val < 8 := by
    rw [associated]
    exact (classify source).isLt
  obtain ⟨judgement, updated, actual⟩ :=
    (Intuit.Evaluation.accepts_iff (controlQuery point) observerModel_valid
      (control_checked point inside) controlScratch controlLimits).mpr (control_ready point inside)
  have reached : ReachedCalls observerFrame.access observerModel.values controlNodes point
      controlScratch controlLimits controlLimits (.Ok judgement, updated) :=
    ⟨controlQuery point, control_constructed point inside, actual⟩
  have contact : ObservedClassContact source.val ⟨source.val⟩
      (historicalClass source.val) point :=
    ⟨observe_exact source.val, historical_class_exact ⟨source.val⟩, associated⟩
  have formulaContact : CanonicalFormulaContact controlNodes P := by
    intro valid nonempty
    rfl
  have boundary := returned_judgement_contact source.val source rfl _ _ point contact
    observerFrame.access observerModel.values ⟨rfl, rfl⟩ controlNodes P formulaContact
    controlScratch controlLimits controlLimits (.Ok judgement, updated) reached
  exact ⟨judgement, updated, actual, boundary.1, boundary.2 judgement rfl⟩

private theorem success_truth (source : State) (point : Usize)
    (judgement : intuit.evaluate.Judgement) (updated : Slice Bool)
    (successful : SuccessOutcome source P observerFrame.access observerModel.values controlNodes
      point controlScratch controlLimits controlLimits judgement updated) :
    Intuit.ForcesTruth actualModel ⟨source⟩ P judgement.truth := by
  obtain ⟨query, constructed, evaluated, modelValid, queryValid, publicOutcome,
    subject, work, preserved, classified⟩ := successful
  exact classified

private theorem initial_neither : Intuit.ForcesTruth actualModel ⟨initial⟩ P .Neither := by
  constructor
  · intro forced
    have value := (SharedBoundsFutureCoverage.finite_evaluation_exact initial P).mpr forced
    have absent : finiteModel.evaluate P (classify initial) = false := by decide
    rw [absent] at value
    contradiction
  · intro forced
    have value := (SharedBoundsFutureCoverage.finite_evaluation_exact initial P.neg).mpr forced
    have absent : finiteModel.evaluate P.neg (classify initial) = false := by decide
    rw [absent] at value
    contradiction

private theorem truth_of_neither (source : State) (formula : IFormula)
    (truth : intuit.evaluate.Truth)
    (classified : Intuit.ForcesTruth actualModel ⟨source⟩ formula truth)
    (neither : Intuit.ForcesTruth actualModel ⟨source⟩ formula .Neither) : truth = .Neither := by
  cases truth with
  | Forced => exact False.elim (neither.1 classified)
  | Neither => rfl
  | NegationForced => exact False.elim (neither.2 classified)

def identityRequest : Request := ⟨.Left, 1#u32, 2#u32, 113#u32⟩
def identityReturn : TwoReply :=
  ⟨⟨identityRequest, .Accepted, .Ok (1#u32)⟩,
    ⟨identityRequest, .Accepted, .Ok (1#u32)⟩,
    ⟨⟨⟨1#u32, 2#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨0#u32⟩⟩⟩

private theorem identity_actual :
    SharedBounds.invoke_with_followup initial.val identityRequest = .ok identityReturn := by
  rw [followup_complete]
  rfl

/-- An actual accepted expansion and its NonContaining followup refusal resolve
the old Neither judgement to a fresh Forced judgement, retaining one credit. -/
theorem neither_to_forced_success_followup :
    SharedBounds.invoke_with_followup initial.val successRequest = .ok successReturn ∧
    ∃ oldJudgement oldUpdated freshJudgement freshUpdated,
      intuit.evaluate.Query.evaluate (controlQuery 2#usize) controlScratch controlLimits =
        .ok (.Ok oldJudgement, oldUpdated) ∧
      SuccessOutcome initial P observerFrame.access observerModel.values controlNodes 2#usize
        controlScratch controlLimits controlLimits oldJudgement oldUpdated ∧
      oldJudgement.truth = .Neither ∧
      intuit.evaluate.Query.evaluate (controlQuery 4#usize) controlScratch controlLimits =
        .ok (.Ok freshJudgement, freshUpdated) ∧
      SuccessOutcome (returnedState initial successRequest successReturn success_followup_complete)
        P observerFrame.access observerModel.values controlNodes 4#usize controlScratch
        controlLimits controlLimits freshJudgement freshUpdated ∧
      freshJudgement.truth = .Forced ∧
      execution.calls.Path (followupReceipts initial successRequest) initial
        (returnedState initial successRequest successReturn success_followup_complete) := by
  have endpoint : afterFollowup initial successRequest =
      returnedState initial successRequest successReturn success_followup_complete :=
    Subtype.ext (followup_actual_path initial successRequest successReturn
      success_followup_complete).1
  have freshPoint : (4#usize).val =
      (classify (returnedState initial successRequest successReturn success_followup_complete)).val := by
    rw [← endpoint]
    decide
  obtain ⟨oldJudgement, oldUpdated, oldActual, oldStage, oldSuccess⟩ :=
    control_observation initial 2#usize (by decide)
  obtain ⟨freshJudgement, freshUpdated, freshActual, freshStage, freshSuccess⟩ :=
    control_observation _ 4#usize freshPoint
  have forced : actualModel.Forces
      ⟨returnedState initial successRequest successReturn success_followup_complete⟩ P := by
    rw [← endpoint]
    exact (SharedBoundsFutureCoverage.finite_evaluation_exact _ P).mp (by decide)
  exact ⟨success_followup_complete, oldJudgement, oldUpdated, freshJudgement, freshUpdated,
    oldActual, oldSuccess,
    truth_of_neither initial P oldJudgement.truth
      (success_truth _ _ _ _ oldSuccess) initial_neither,
    freshActual, freshSuccess,
    truth_of_forcing _ P freshJudgement.truth (success_truth _ _ _ _ freshSuccess) forced,
    (returned_owner_path initial successRequest successReturn success_followup_complete).2.1⟩

/-- Two actual accepted identities consume both credits without acquiring P.
The fresh generated judgement therefore resolves Neither to NegationForced. -/
theorem neither_to_negation_forced_identities :
    SharedBounds.invoke_with_followup initial.val identityRequest = .ok identityReturn ∧
    identityReturn.first.decision = .Accepted ∧ identityReturn.second.decision = .Accepted ∧
    ∃ oldJudgement oldUpdated freshJudgement freshUpdated,
      intuit.evaluate.Query.evaluate (controlQuery 2#usize) controlScratch controlLimits =
        .ok (.Ok oldJudgement, oldUpdated) ∧
      SuccessOutcome initial P observerFrame.access observerModel.values controlNodes 2#usize
        controlScratch controlLimits controlLimits oldJudgement oldUpdated ∧
      oldJudgement.truth = .Neither ∧
      intuit.evaluate.Query.evaluate (controlQuery 0#usize) controlScratch controlLimits =
        .ok (.Ok freshJudgement, freshUpdated) ∧
      SuccessOutcome (returnedState initial identityRequest identityReturn identity_actual)
        P observerFrame.access observerModel.values controlNodes 0#usize controlScratch
        controlLimits controlLimits freshJudgement freshUpdated ∧
      freshJudgement.truth = .NegationForced ∧
      execution.calls.Path (followupReceipts initial identityRequest) initial
        (returnedState initial identityRequest identityReturn identity_actual) := by
  have endpoint : afterFollowup initial identityRequest =
      returnedState initial identityRequest identityReturn identity_actual :=
    Subtype.ext (followup_actual_path initial identityRequest identityReturn identity_actual).1
  have freshPoint : (0#usize).val =
      (classify (returnedState initial identityRequest identityReturn identity_actual)).val := by
    rw [← endpoint]
    decide
  obtain ⟨oldJudgement, oldUpdated, oldActual, oldStage, oldSuccess⟩ :=
    control_observation initial 2#usize (by decide)
  obtain ⟨freshJudgement, freshUpdated, freshActual, freshStage, freshSuccess⟩ :=
    control_observation _ 0#usize freshPoint
  have forced : actualModel.Forces
      ⟨returnedState initial identityRequest identityReturn identity_actual⟩ P.neg := by
    rw [← endpoint]
    exact (SharedBoundsFutureCoverage.finite_evaluation_exact _ P.neg).mp (by decide)
  exact ⟨identity_actual, rfl, rfl, oldJudgement, oldUpdated, freshJudgement, freshUpdated,
    oldActual, oldSuccess,
    truth_of_neither initial P oldJudgement.truth
      (success_truth _ _ _ _ oldSuccess) initial_neither,
    freshActual, freshSuccess,
    truth_of_negation _ P freshJudgement.truth (success_truth _ _ _ _ freshSuccess) forced,
    (returned_owner_path initial identityRequest identityReturn identity_actual).2.1⟩

end Minerva.Verification.Issy.SharedBoundsFollowupJudgement

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowupJudgement.returned_owner_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowupJudgement.returned_owner_path

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowupJudgement.returned_judgement_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowupJudgement.returned_judgement_transport

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowupJudgement.fresh_success_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowupJudgement.fresh_success_agreement

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowupJudgement.neither_to_forced_success_followup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowupJudgement.neither_to_forced_success_followup

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowupJudgement.neither_to_negation_forced_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowupJudgement.neither_to_negation_forced_identities
