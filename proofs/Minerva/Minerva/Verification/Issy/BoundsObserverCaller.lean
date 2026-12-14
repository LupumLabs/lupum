import Minerva.Verification.Issy.BoundsFiniteObserver
import Issy.Lifecycle.BoundsIntuit

/-! Complete generated observer calls, including construction and evaluation refusals. -/

namespace Minerva.Verification.Issy.BoundsObserverCaller

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed
open BoundsFiniteObserver

private instance (resource : Bounds) (index : U32) :
    Decidable (BoundsExpansion.Member resource index) :=
  inferInstanceAs (Decidable (resource.pair.left ≤ index ∧ index ≤ resource.pair.right))

def accessBuffer : Array Bool 4#usize :=
  Array.make 4#usize [true, true, false, true]

def valuesBuffer : Array Bool 2#usize :=
  Array.make 2#usize [false, true]

def Constructed (nodes : Slice intuit.formula.Node) (bit : Bool)
    (limits : intuit.error.Limits) (query : intuit.query.Query) : Prop :=
  intuit.frame.Frame.new 2#usize observerFrame.access limits = .ok (.Ok observerFrame) ∧
  intuit.model.Model.new observerFrame 1#usize observerModel.values limits =
    .ok (.Ok observerModel) ∧
  intuit.formula.Formula.new 1#usize nodes limits = .ok (.Ok ⟨1#usize, nodes⟩) ∧
  intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
    (if bit then 1#usize else 0#usize) = .ok (.Ok query)

def EvaluationOutcome (query : intuit.query.Query) (scratch : Slice Bool)
    (limits : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement intuit.error.Refusal × Slice Bool) : Prop :=
  intuit.evaluate.Query.evaluate query scratch limits = .ok pair ∧
    ∃ (modelValid : Intuit.Model.Valid query.model) (queryValid : Intuit.Query.Valid query),
      Intuit.Evaluation.PublicOutcome query modelValid queryValid scratch limits pair

def StageOutcome (bit : Bool) (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError ×
      Slice Bool) : Prop :=
  match pair.1 with
  | .Err (.Frame error) =>
    intuit.frame.Frame.new 2#usize observerFrame.access construction = .ok (.Err error) ∧
      pair.2 = scratch
  | .Err (.Model error) =>
    intuit.frame.Frame.new 2#usize observerFrame.access construction = .ok (.Ok observerFrame) ∧
    intuit.model.Model.new observerFrame 1#usize observerModel.values construction =
      .ok (.Err error) ∧ pair.2 = scratch
  | .Err (.Formula error) =>
    intuit.frame.Frame.new 2#usize observerFrame.access construction = .ok (.Ok observerFrame) ∧
    intuit.model.Model.new observerFrame 1#usize observerModel.values construction =
      .ok (.Ok observerModel) ∧
    intuit.formula.Formula.new 1#usize nodes construction = .ok (.Err error) ∧
      pair.2 = scratch
  | .Err (.Query error) =>
    intuit.frame.Frame.new 2#usize observerFrame.access construction = .ok (.Ok observerFrame) ∧
    intuit.model.Model.new observerFrame 1#usize observerModel.values construction =
      .ok (.Ok observerModel) ∧
    intuit.formula.Formula.new 1#usize nodes construction = .ok (.Ok ⟨1#usize, nodes⟩) ∧
    intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Err error) ∧ pair.2 = scratch
  | .Err (.Evaluation refusal) =>
    ∃ query, Constructed nodes bit construction query ∧
      EvaluationOutcome query scratch evaluation (.Err refusal, pair.2)
  | .Ok judgement =>
    ∃ query, Constructed nodes bit construction query ∧
      EvaluationOutcome query scratch evaluation (.Ok judgement, pair.2)

def SuccessOutcome (resource : Bounds) (index : U32) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) (updated : Slice Bool) : Prop :=
  ∃ (cells : Usize) (valid : Intuit.Formula.Valid 1 nodes)
    (nonempty : nodes.val.length ≠ 0)
    (constructed : intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
      (if decide (BoundsExpansion.Member resource index) then 1#usize else 0#usize) =
        .ok (.Ok (queryFor nodes (decide (BoundsExpansion.Member resource index)) cells))),
    let checked := query_checked nodes (decide (BoundsExpansion.Member resource index))
      cells valid nonempty constructed
    Constructed nodes (decide (BoundsExpansion.Member resource index)) construction
      (queryFor nodes (decide (BoundsExpansion.Member resource index)) cells) ∧
    intuit.evaluate.Query.evaluate
      (queryFor nodes (decide (BoundsExpansion.Member resource index)) cells) scratch evaluation =
        .ok (.Ok judgement, updated) ∧
    Intuit.Evaluation.Ready
      (queryFor nodes (decide (BoundsExpansion.Member resource index)) cells)
        observerModel_valid checked scratch evaluation ∧
    judgement.query = queryFor nodes (decide (BoundsExpansion.Member resource index)) cells ∧
    judgement.work.val = Intuit.Evaluation.work
      (queryFor nodes (decide (BoundsExpansion.Member resource index)) cells)
        observerModel_valid checked ∧
    Intuit.Preserves scratch updated 0 cells.val ∧
    Intuit.ForcesTruth (selectedModel index) ⟨⟨resource, ()⟩⟩
      (Intuit.Evaluation.rootFormula checked.subject) judgement.truth

def AnswerOutcome (resource : Bounds) (index : U32) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (answer : bounds_intuit.BoundsAnswer) (updated : Slice Bool) : Prop :=
  answer.view = resource ∧ answer.index = index ∧
  StageOutcome (decide (BoundsExpansion.Member resource index)) nodes scratch
    construction evaluation (answer.outcome, updated) ∧
  ∀ judgement, answer.outcome = .Ok judgement →
    SuccessOutcome resource index nodes scratch construction evaluation judgement updated

def Ready (bit : Bool) (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) : Prop :=
  ∃ query, Constructed nodes bit construction query ∧
    ∃ (modelValid : Intuit.Model.Valid query.model) (queryValid : Intuit.Query.Valid query),
      Intuit.Evaluation.Ready query modelValid queryValid scratch evaluation

theorem constructed_valid (nodes : Slice intuit.formula.Node) (bit : Bool)
    (limits : intuit.error.Limits) (query : intuit.query.Query)
    (constructed : Constructed nodes bit limits query) :
    Intuit.Model.Valid query.model ∧ Intuit.Query.Valid query := by
  have formulaReady := (Intuit.Formula.new_eq_ok_iff _ _ _ _).mp constructed.2.2.1
  have queryShape := (Intuit.Query.new_eq_ok_iff _ _ _ _).mp constructed.2.2.2
  refine ⟨?_, Intuit.Query.valid_of_query observerModel ⟨1#usize, nodes⟩
    (if bit then 1#usize else 0#usize) formulaReady.2.2.2.2.1
    formulaReady.2.2.2.1 query constructed.2.2.2⟩
  rw [queryShape.1.1]
  exact observerModel_valid

theorem evaluate_bit_complete (bit : Bool) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits) :
    ∃ pair, bounds_intuit.evaluate_bit bit observerFrame.access observerModel.values
      nodes scratch construction evaluation = .ok pair ∧
      StageOutcome bit nodes scratch construction evaluation pair := by
  have point : (if bit then (.ok 1#usize : Result Usize) else .ok 0#usize) =
      .ok (if bit then 1#usize else 0#usize) := by cases bit <;> rfl
  obtain ⟨frameResult, frameActual, frameContract⟩ :=
    Intuit.Frame.construct 2#usize observerFrame.access construction
  rw [bounds_intuit.evaluate_bit, frameActual]
  simp only [bind_tc_ok]
  cases frameResult with
  | Err error => exact ⟨_, rfl, frameActual, rfl⟩
  | Ok frame =>
    have frameEqual : frame = observerFrame := frameContract.1
    subst frame
    dsimp only
    obtain ⟨modelResult, modelActual, modelContract⟩ :=
      Intuit.Model.construct observerFrame observerFrame_valid 1#usize
        observerModel.values construction
    rw [modelActual]
    simp only [bind_tc_ok]
    cases modelResult with
    | Err error => exact ⟨_, rfl, frameActual, modelActual, rfl⟩
    | Ok model =>
      have modelEqual : model = observerModel := modelContract.1
      subst model
      dsimp only
      obtain ⟨formulaResult, formulaActual, formulaContract⟩ :=
        Intuit.Formula.construct 1#usize nodes construction
      rw [formulaActual]
      simp only [bind_tc_ok]
      cases formulaResult with
      | Err error => exact ⟨_, rfl, frameActual, modelActual, formulaActual, rfl⟩
      | Ok formula =>
        have formulaEqual : formula = ⟨1#usize, nodes⟩ := formulaContract.1
        subst formula
        dsimp only
        simp only [point, bind_tc_ok]
        obtain ⟨queryResult, queryActual, _⟩ := Intuit.Query.construct observerModel
          ⟨1#usize, nodes⟩ (if bit then 1#usize else 0#usize)
        rw [queryActual]
        simp only [bind_tc_ok]
        cases queryResult with
        | Err error =>
          exact ⟨_, rfl, frameActual, modelActual, formulaActual, queryActual, rfl⟩
        | Ok query =>
          dsimp only
          have constructed : Constructed nodes bit construction query :=
            ⟨frameActual, modelActual, formulaActual, queryActual⟩
          obtain ⟨modelValid, queryValid⟩ := constructed_valid nodes bit construction query constructed
          obtain ⟨⟨result, updated⟩, evaluationActual, evaluationContract⟩ :=
            Intuit.Evaluation.evaluate query modelValid queryValid scratch evaluation
          rw [evaluationActual]
          simp only [bind_tc_ok]
          cases result with
          | Err refusal =>
            exact ⟨_, rfl, query, constructed, evaluationActual,
              modelValid, queryValid, evaluationContract⟩
          | Ok judgement =>
            exact ⟨_, rfl, query, constructed, evaluationActual,
              modelValid, queryValid, evaluationContract⟩

theorem evaluate_bit_no_fail_or_div (bit : Bool) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits) :
    (∀ error, bounds_intuit.evaluate_bit bit observerFrame.access observerModel.values
      nodes scratch construction evaluation ≠ .fail error) ∧
    bounds_intuit.evaluate_bit bit observerFrame.access observerModel.values
      nodes scratch construction evaluation ≠ .div := by
  obtain ⟨pair, actual, _⟩ := evaluate_bit_complete bit nodes scratch construction evaluation
  rw [actual]
  exact ⟨fun _ => by simp, by simp⟩

theorem stage_accepts_iff (bit : Bool) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError × Slice Bool)
    (stages : StageOutcome bit nodes scratch construction evaluation pair) :
    (∃ judgement, pair.1 = .Ok judgement) ↔ Ready bit nodes scratch construction evaluation := by
  rcases pair with ⟨result, updated⟩
  cases result with
  | Err error =>
    constructor
    · rintro ⟨judgement, equal⟩; cases equal
    · rintro ⟨query, constructed, modelValid, queryValid, ready⟩
      cases error with
      | Frame error =>
        have impossible := stages.1.symm.trans constructed.1
        cases impossible
      | Model error =>
        have impossible := stages.2.1.symm.trans constructed.2.1
        cases impossible
      | Formula error =>
        have impossible := stages.2.2.1.symm.trans constructed.2.2.1
        cases impossible
      | Query error =>
        have impossible := stages.2.2.2.1.symm.trans constructed.2.2.2
        cases impossible
      | Evaluation refusal =>
        obtain ⟨current, currentConstructed, _, currentModelValid, currentQueryValid, outcome⟩ := stages
        have equal : current = query := core.result.Result.Ok.inj
          (Result.ok.inj (currentConstructed.2.2.2.symm.trans constructed.2.2.2))
        subst query
        exact False.elim (outcome.2 ready)
  | Ok judgement =>
    obtain ⟨query, constructed, _, modelValid, queryValid, outcome⟩ := stages
    exact ⟨fun _ => ⟨query, constructed, modelValid, queryValid, outcome.2.1⟩,
      fun _ => ⟨judgement, rfl⟩⟩

theorem evaluate_bit_accepts_iff (bit : Bool) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits) :
    (∃ judgement updated, bounds_intuit.evaluate_bit bit observerFrame.access observerModel.values
      nodes scratch construction evaluation = .ok (.Ok judgement, updated)) ↔
      Ready bit nodes scratch construction evaluation := by
  obtain ⟨⟨result, updated⟩, actual, stages⟩ :=
    evaluate_bit_complete bit nodes scratch construction evaluation
  have accepts := stage_accepts_iff bit nodes scratch construction evaluation (result, updated) stages
  constructor
  · rintro ⟨judgement, final, returned⟩
    have equal := Result.ok.inj (actual.symm.trans returned)
    exact accepts.mp ⟨judgement, congrArg Prod.fst equal⟩
  · intro ready
    obtain ⟨judgement, equal⟩ := accepts.mpr ready
    change result = .Ok judgement at equal
    refine ⟨judgement, updated, ?_⟩
    rw [equal] at actual
    exact actual

theorem stage_success (resource : Bounds) (index : U32) (nodes : Slice intuit.formula.Node)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) (updated : Slice Bool)
    (stages : StageOutcome (decide (BoundsExpansion.Member resource index)) nodes scratch
      construction evaluation (.Ok judgement, updated)) :
    SuccessOutcome resource index nodes scratch construction evaluation judgement updated := by
  obtain ⟨query, constructed, actual, modelValid, queryValid, outcome⟩ := stages
  obtain ⟨⟨modelEqual, formulaEqual, worldEqual, _⟩, _⟩ :=
    (Intuit.Query.new_eq_ok_iff _ _ _ _).mp constructed.2.2.2
  rcases query with ⟨model, formula, world, cells⟩
  dsimp at modelEqual formulaEqual worldEqual
  subst model formula world
  have formulaReady := (Intuit.Formula.new_eq_ok_iff _ _ _ _).mp constructed.2.2.1
  let valid : Intuit.Formula.Valid 1 nodes := formulaReady.2.2.2.2.1
  have nonempty : nodes.val.length ≠ 0 := formulaReady.2.2.2.1
  let checked := query_checked nodes (decide (BoundsExpansion.Member resource index))
    cells valid nonempty constructed.2.2.2
  obtain ⟨pair, selectedActual, _, classified⟩ := evaluate_selected
    (⟨resource, ()⟩ : Borrowed Bounds Unit) ⟨resource, ()⟩ resource
    (BoundsObservation.restore ⟨resource, ()⟩) index
    (decide (BoundsExpansion.Member resource index))
    (BoundsObservation.observe_exact _) (contains_index_exact resource index)
    nodes cells valid nonempty constructed.2.2.2 scratch evaluation
  have pairEqual := Result.ok.inj (selectedActual.symm.trans actual)
  subst pair
  have ready := outcome.2.1
  have successful := outcome.2.2.2
  refine ⟨cells, valid, nonempty, constructed.2.2.2, constructed, actual,
    ready, successful.1, successful.2.1, ?_, classified judgement rfl⟩
  simpa only [queryFor] using outcome.1

theorem evaluate_observed_complete (resource : Bounds) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) :
    ∃ answer updated,
      bounds_intuit.evaluate_observed resource index access values nodes scratch
        construction evaluation = .ok (answer, (accessBuffer, valuesBuffer), updated) ∧
      AnswerOutcome resource index nodes scratch construction evaluation answer updated := by
  obtain ⟨⟨result, updated⟩, actual, stages⟩ := evaluate_bit_complete
    (decide (BoundsExpansion.Member resource index)) nodes scratch construction evaluation
  have accessSlice : Array.to_slice accessBuffer = observerFrame.access := rfl
  have valuesSlice : Array.to_slice valuesBuffer = observerModel.values := rfl
  rw [bounds_intuit.evaluate_observed, contains_index_exact resource index]
  simp only [bind_tc_ok, lift]
  change ∃ (answer : bounds_intuit.BoundsAnswer) (final : Slice Bool),
    (do
      let (outcome, final) ← bounds_intuit.evaluate_bit
        (decide (BoundsExpansion.Member resource index)) (Array.to_slice accessBuffer)
        (Array.to_slice valuesBuffer) nodes scratch construction evaluation
      .ok ((⟨resource, index, outcome⟩ : bounds_intuit.BoundsAnswer),
        (accessBuffer, valuesBuffer), final)) =
      .ok (answer, (accessBuffer, valuesBuffer), final) ∧
        AnswerOutcome resource index nodes scratch construction evaluation answer final
  rw [accessSlice, valuesSlice, actual]
  simp only [bind_tc_ok]
  refine ⟨_, updated, rfl, rfl, rfl, stages, ?_⟩
  intro judgement accepted
  apply stage_success resource index nodes scratch construction evaluation judgement updated
  change result = .Ok judgement at accepted
  rw [accepted] at stages
  exact stages

theorem evaluate_observed_returned (resource : Bounds) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) (answer : bounds_intuit.BoundsAnswer)
    (buffers : Array Bool 4#usize × Array Bool 2#usize) (updated : Slice Bool)
    (returned : bounds_intuit.evaluate_observed resource index access values nodes scratch
      construction evaluation = .ok (answer, buffers, updated)) :
    buffers = (accessBuffer, valuesBuffer) ∧
      AnswerOutcome resource index nodes scratch construction evaluation answer updated := by
  obtain ⟨current, final, actual, outcome⟩ :=
    evaluate_observed_complete resource index access values nodes scratch construction evaluation
  have equal := Result.ok.inj (actual.symm.trans returned)
  have answerEqual : current = answer := congrArg Prod.fst equal
  have buffersEqual : (accessBuffer, valuesBuffer) = buffers := congrArg (fun pair => pair.2.1) equal
  have finalEqual : final = updated := congrArg (fun pair => pair.2.2) equal
  exact ⟨buffersEqual.symm, by simpa only [answerEqual, finalEqual] using outcome⟩

theorem evaluate_observed_no_fail_or_div (resource : Bounds) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) :
    (∀ error, bounds_intuit.evaluate_observed resource index access values nodes scratch
      construction evaluation ≠ .fail error) ∧
    bounds_intuit.evaluate_observed resource index access values nodes scratch
      construction evaluation ≠ .div := by
  obtain ⟨answer, updated, actual, _⟩ :=
    evaluate_observed_complete resource index access values nodes scratch construction evaluation
  rw [actual]
  exact ⟨fun _ => by simp, by simp⟩

theorem evaluate_observed_accepts_iff (resource : Bounds) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) :
    (∃ answer updated judgement,
      bounds_intuit.evaluate_observed resource index access values nodes scratch
        construction evaluation = .ok (answer, (accessBuffer, valuesBuffer), updated) ∧
      answer.outcome = .Ok judgement) ↔
      Ready (decide (BoundsExpansion.Member resource index)) nodes scratch construction evaluation := by
  obtain ⟨answer, updated, actual, outcome⟩ :=
    evaluate_observed_complete resource index access values nodes scratch construction evaluation
  have accepts := stage_accepts_iff (decide (BoundsExpansion.Member resource index)) nodes scratch
    construction evaluation (answer.outcome, updated) outcome.2.2.1
  constructor
  · rintro ⟨current, final, judgement, returned, accepted⟩
    have equal := Result.ok.inj (actual.symm.trans returned)
    have answerEqual : answer = current := congrArg Prod.fst equal
    exact accepts.mp ⟨judgement, by rw [answerEqual]; exact accepted⟩
  · intro ready
    obtain ⟨judgement, accepted⟩ := accepts.mpr ready
    exact ⟨answer, updated, judgement, actual, accepted⟩

theorem observe_evaluate_complete (owner : Borrowed Bounds Unit) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) :
    ∃ answer updated,
      bounds_intuit.observe_evaluate owner index access values nodes scratch construction evaluation =
        .ok (answer, owner, BoundsObservation.restore owner,
          (accessBuffer, valuesBuffer), updated) ∧
      AnswerOutcome owner.resource index nodes scratch construction evaluation answer updated := by
  obtain ⟨answer, updated, actual, outcome⟩ := evaluate_observed_complete owner.resource index
    access values nodes scratch construction evaluation
  rcases owner with ⟨resource, capability⟩
  cases capability
  refine ⟨answer, updated, ?_, outcome⟩
  rw [bounds_intuit.observe_evaluate, BoundsObservation.observe_exact]
  simp only [bind_tc_ok]
  change (do
    let (current, buffers, final) ← bounds_intuit.evaluate_observed resource index
      access values nodes scratch construction evaluation
    .ok (current, (⟨resource, ()⟩ : Borrowed Bounds Unit),
      (fun returned : Borrowed Bounds Unit =>
        (⟨returned.resource, ()⟩ : Borrowed Bounds Unit)), buffers, final)) = _
  erw [actual]
  simp only [bind_tc_ok]
  rfl

theorem observe_evaluate_returned (owner retained : Borrowed Bounds Unit) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) (answer : bounds_intuit.BoundsAnswer)
    (restoration : Borrowed Bounds Unit → Borrowed Bounds Unit)
    (buffers : Array Bool 4#usize × Array Bool 2#usize) (updated : Slice Bool)
    (returned : bounds_intuit.observe_evaluate owner index access values nodes scratch
      construction evaluation = .ok (answer, retained, restoration, buffers, updated)) :
    retained = owner ∧ restoration = BoundsObservation.restore owner ∧
      buffers = (accessBuffer, valuesBuffer) ∧
      AnswerOutcome owner.resource index nodes scratch construction evaluation answer updated := by
  obtain ⟨current, final, actual, outcome⟩ :=
    observe_evaluate_complete owner index access values nodes scratch construction evaluation
  have equal := Result.ok.inj (actual.symm.trans returned)
  have answerEqual : current = answer := congrArg Prod.fst equal
  have ownerEqual : owner = retained := congrArg (fun pair => pair.2.1) equal
  have restorationEqual : BoundsObservation.restore owner = restoration :=
    congrArg (fun pair => pair.2.2.1) equal
  have buffersEqual : (accessBuffer, valuesBuffer) = buffers :=
    congrArg (fun pair => pair.2.2.2.1) equal
  have finalEqual : final = updated := congrArg (fun pair => pair.2.2.2.2) equal
  exact ⟨ownerEqual.symm, restorationEqual.symm, buffersEqual.symm,
    by simpa only [answerEqual, finalEqual] using outcome⟩

theorem observe_evaluate_no_fail_or_div (owner : Borrowed Bounds Unit) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) :
    (∀ error, bounds_intuit.observe_evaluate owner index access values nodes scratch
      construction evaluation ≠ .fail error) ∧
    bounds_intuit.observe_evaluate owner index access values nodes scratch
      construction evaluation ≠ .div := by
  obtain ⟨answer, updated, actual, _⟩ :=
    observe_evaluate_complete owner index access values nodes scratch construction evaluation
  rw [actual]
  exact ⟨fun _ => by simp, by simp⟩

theorem observe_evaluate_accepts_iff (owner : Borrowed Bounds Unit) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) :
    (∃ answer updated judgement,
      bounds_intuit.observe_evaluate owner index access values nodes scratch construction evaluation =
        .ok (answer, owner, BoundsObservation.restore owner,
          (accessBuffer, valuesBuffer), updated) ∧ answer.outcome = .Ok judgement) ↔
      Ready (decide (BoundsExpansion.Member owner.resource index)) nodes scratch
        construction evaluation := by
  obtain ⟨answer, updated, actual, outcome⟩ :=
    observe_evaluate_complete owner index access values nodes scratch construction evaluation
  have accepts := stage_accepts_iff (decide (BoundsExpansion.Member owner.resource index)) nodes
    scratch construction evaluation (answer.outcome, updated) outcome.2.2.1
  constructor
  · rintro ⟨current, final, judgement, returned, accepted⟩
    have equal := Result.ok.inj (actual.symm.trans returned)
    have answerEqual : answer = current := congrArg Prod.fst equal
    exact accepts.mp ⟨judgement, by rw [answerEqual]; exact accepted⟩
  · intro ready
    obtain ⟨judgement, accepted⟩ := accepts.mpr ready
    exact ⟨answer, updated, judgement, actual, accepted⟩

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.accessBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.accessBuffer

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.valuesBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.valuesBuffer

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.Constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.Constructed

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.EvaluationOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.EvaluationOutcome

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.StageOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.StageOutcome

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.SuccessOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.SuccessOutcome

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.AnswerOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.AnswerOutcome

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.Ready

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.constructed_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.constructed_valid

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_bit_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_bit_complete

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_bit_no_fail_or_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_bit_no_fail_or_div

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.stage_accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.stage_accepts_iff

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_bit_accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_bit_accepts_iff

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.stage_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.stage_success

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_complete

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_returned

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_no_fail_or_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_no_fail_or_div

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.evaluate_observed_accepts_iff

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_complete

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_returned

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_no_fail_or_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_no_fail_or_div

/-- info: 'Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCaller.observe_evaluate_accepts_iff

end Minerva.Verification.Issy.BoundsObserverCaller
