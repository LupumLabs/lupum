import Minerva.Verification.Issy.SharedBoundsFutureCoverage
import Issy.Lifecycle.BoundsIntuit

/-! Conditional contact for a decoded native shared-policy observation return.

This leaf exposes owner-value decoding, observation/class association, canonical
inputs and complete reached-call contacts. SharedBoundsObserverGenerated derives
the latter contacts from the maintained adapter's actual generated normal returns.
None asserts the final forcing claim. The existing BoundsIntuit error carrier is
the decoded stage payload target. Native decoding fidelity, identity, loans and
execution-prefix correspondence remain separate obligations.
-/

namespace Minerva.Verification.Issy.SharedBoundsNativeObservation

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsFutureCore SharedBoundsFrame

/-- The supplied native owner decoding selects exactly this admitted generated
state. Fidelity of the native decoding operation itself remains a premise. -/
def FaithfulNativeOwnerDecoding (decodedOwner : SharedBounds) (source : State) : Prop :=
  decodedOwner = source.val

/-- Complete actual observation/getter returns and the decoded class index.
A historical class alone does not assert association with a current owner. -/
structure ObservedClassContact (decodedOwner : SharedBounds) (view : Observation)
    (value : HistoricalClass) (point : Usize) : Prop where
  observed : SharedBounds.observe decodedOwner = .ok view
  classified : Observation.historical_class view = .ok value
  point : point.val = (classWorld value).val

structure CanonicalTableContact (access values : Slice Bool) : Prop where
  access : access = observerFrame.access
  values : values = observerModel.values

/-- Contact of the supplied raw nodes with the intended typed formula. Validity
and nonemptiness are obtained from an actual successful constructor, not assumed
for error returns. Proof arguments carry no extra formula interpretation. -/
def CanonicalFormulaContact (nodes : Slice intuit.formula.Node) (formula : IFormula) : Prop :=
  ∀ (valid : Intuit.Formula.Valid 2 nodes) (nonempty : nodes.val.length ≠ 0),
    (Intuit.Formula.program nodes valid nodes.val.length le_rfl).formulas
      ⟨nodes.val.length - 1, by omega⟩ = formula

def ConstructedCalls (access values : Slice Bool) (nodes : Slice intuit.formula.Node)
    (point : Usize) (construction : intuit.error.Limits) (query : intuit.query.Query) : Prop :=
  intuit.frame.Frame.new 8#usize access construction = .ok (.Ok observerFrame) ∧
  intuit.model.Model.new observerFrame 2#usize values construction = .ok (.Ok observerModel) ∧
  intuit.formula.Formula.new 2#usize nodes construction = .ok (.Ok ⟨2#usize, nodes⟩) ∧
  intuit.query.Model.query observerModel ⟨2#usize, nodes⟩ point = .ok (.Ok query)

/-- Decoding of the complete native outcome and scratch must exhibit precisely
the calls reached in that branch. Errors keep their actual payload and stage;
constructor/query errors keep the original scratch. No semantic truth is a field.
-/
def ReachedCalls (access values : Slice Bool) (nodes : Slice intuit.formula.Node)
    (point : Usize) (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError ×
      Slice Bool) : Prop :=
  match pair.1 with
  | .Err (.Frame error) =>
    intuit.frame.Frame.new 8#usize access construction = .ok (.Err error) ∧
      pair.2 = scratch
  | .Err (.Model error) =>
    intuit.frame.Frame.new 8#usize access construction = .ok (.Ok observerFrame) ∧
    intuit.model.Model.new observerFrame 2#usize values construction = .ok (.Err error) ∧
      pair.2 = scratch
  | .Err (.Formula error) =>
    intuit.frame.Frame.new 8#usize access construction = .ok (.Ok observerFrame) ∧
    intuit.model.Model.new observerFrame 2#usize values construction = .ok (.Ok observerModel) ∧
    intuit.formula.Formula.new 2#usize nodes construction = .ok (.Err error) ∧
      pair.2 = scratch
  | .Err (.Query error) =>
    intuit.frame.Frame.new 8#usize access construction = .ok (.Ok observerFrame) ∧
    intuit.model.Model.new observerFrame 2#usize values construction = .ok (.Ok observerModel) ∧
    intuit.formula.Formula.new 2#usize nodes construction = .ok (.Ok ⟨2#usize, nodes⟩) ∧
    intuit.query.Model.query observerModel ⟨2#usize, nodes⟩ point = .ok (.Err error) ∧
      pair.2 = scratch
  | .Err (.Evaluation refusal) =>
    ∃ query, ConstructedCalls access values nodes point construction query ∧
      intuit.evaluate.Query.evaluate query scratch evaluation = .ok (.Err refusal, pair.2)
  | .Ok judgement =>
    ∃ query, ConstructedCalls access values nodes point construction query ∧
      intuit.evaluate.Query.evaluate query scratch evaluation = .ok (.Ok judgement, pair.2)

def EvaluationContract (query : intuit.query.Query) (scratch : Slice Bool)
    (evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement intuit.error.Refusal × Slice Bool) : Prop :=
  intuit.evaluate.Query.evaluate query scratch evaluation = .ok pair ∧
    ∃ (modelValid : Intuit.Model.Valid query.model) (queryValid : Intuit.Query.Valid query),
      Intuit.Evaluation.PublicOutcome query modelValid queryValid scratch evaluation pair

/-- Preserve the complete supplied branch and enrich reached evaluation returns
with the existing resource, truth, work, and scratch contract. -/
def StageOutcome (access values : Slice Bool) (nodes : Slice intuit.formula.Node)
    (point : Usize) (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError ×
      Slice Bool) : Prop :=
  ReachedCalls access values nodes point scratch construction evaluation pair ∧
    match pair.1 with
    | .Err (.Evaluation refusal) =>
      ∃ query, ConstructedCalls access values nodes point construction query ∧
        EvaluationContract query scratch evaluation (.Err refusal, pair.2)
    | .Ok judgement =>
      ∃ query, ConstructedCalls access values nodes point construction query ∧
        EvaluationContract query scratch evaluation (.Ok judgement, pair.2)
    | _ => True

def SuccessOutcome (source : State) (formula : IFormula) (access values : Slice Bool)
    (nodes : Slice intuit.formula.Node) (point : Usize) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) (judgement : intuit.evaluate.Judgement)
    (updated : Slice Bool) : Prop :=
  ∃ query, ConstructedCalls access values nodes point construction query ∧
    intuit.evaluate.Query.evaluate query scratch evaluation = .ok (.Ok judgement, updated) ∧
    ∃ (modelValid : Intuit.Model.Valid query.model) (queryValid : Intuit.Query.Valid query),
      Intuit.Evaluation.PublicOutcome query modelValid queryValid scratch evaluation
        (.Ok judgement, updated) ∧
      judgement.query = query ∧
      judgement.work.val = Intuit.Evaluation.work query modelValid queryValid ∧
      Intuit.Preserves scratch updated 0 query.cells.val ∧
      Intuit.ForcesTruth actualModel ⟨source⟩ formula judgement.truth

theorem observed_world_exact (decodedOwner : SharedBounds) (source : State)
    (decoded : FaithfulNativeOwnerDecoding decodedOwner source)
    (view : Observation) (value : HistoricalClass) (point : Usize)
    (contact : ObservedClassContact decodedOwner view value point) :
    point.val = (classify source).val := by
  have observed := contact.observed
  rw [decoded] at observed
  exact contact.point.trans (congrArg Fin.val
    (SharedBoundsFutureCoverage.observed_class_exact source view value observed contact.classified))

/-- Includes Neither and NegationForced, using exactness for both the formula and
its intuitionistic negation. No persistence of non-forcing is asserted. -/
theorem observed_truth_exact (decodedOwner : SharedBounds) (source : State)
    (decoded : FaithfulNativeOwnerDecoding decodedOwner source)
    (view : Observation) (value : HistoricalClass) (point : Usize)
    (contact : ObservedClassContact decodedOwner view value point)
    (formula : IFormula) (truth : intuit.evaluate.Truth) :
    Intuit.ForcesTruth finiteModel.semantic ⟨classWorld value⟩ formula truth ↔
      Intuit.ForcesTruth actualModel ⟨source⟩ formula truth := by
  have observed := contact.observed
  rw [decoded] at observed
  have exactForcing (target : IFormula) :
      finiteModel.semantic.Forces ⟨classWorld value⟩ target ↔
        actualModel.Forces ⟨source⟩ target :=
    (finiteModel.evaluate_iff_forces target (classWorld value)).symm.trans
      (SharedBoundsFutureCoverage.returned_class_evaluation_exact source view value
        observed contact.classified target)
  cases truth <;> simp only [Intuit.ForcesTruth]
  · exact exactForcing formula
  · exact and_congr (not_congr (exactForcing formula))
      (not_congr (exactForcing formula.neg))
  · exact exactForcing formula.neg

/-- An actual returned pair, rather than some successful pair, inherits the
public Intuit contract by equality of the complete generated return. -/
theorem reached_evaluation_contract (access values : Slice Bool)
    (tables : CanonicalTableContact access values) (nodes : Slice intuit.formula.Node)
    (point : Usize) (construction : intuit.error.Limits) (query : intuit.query.Query)
    (constructed : ConstructedCalls access values nodes point construction query)
    (scratch : Slice Bool) (evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement intuit.error.Refusal × Slice Bool)
    (returned : intuit.evaluate.Query.evaluate query scratch evaluation = .ok pair) :
    EvaluationContract query scratch evaluation pair := by
  have canonicalConstructed :
      ConstructedCalls observerFrame.access observerModel.values nodes point construction query := by
    simpa only [tables.access, tables.values] using constructed
  have formulaReady := (Intuit.Formula.new_eq_ok_iff _ _ _ _).mp canonicalConstructed.2.2.1
  have queryShape := (Intuit.Query.new_eq_ok_iff _ _ _ _).mp canonicalConstructed.2.2.2
  have modelValid : Intuit.Model.Valid query.model := by
    rw [queryShape.1.1]
    exact observerModel_valid
  let queryValid := Intuit.Query.valid_of_query observerModel ⟨2#usize, nodes⟩ point
    formulaReady.2.2.2.2.1 formulaReady.2.2.2.1 query canonicalConstructed.2.2.2
  obtain ⟨actualPair, actual, outcome⟩ :=
    Intuit.Evaluation.evaluate query modelValid queryValid scratch evaluation
  have equal := Result.ok.inj (actual.symm.trans returned)
  exact ⟨returned, modelValid, queryValid, equal ▸ outcome⟩

theorem returned_success_contact (decodedOwner : SharedBounds) (source : State)
    (decoded : FaithfulNativeOwnerDecoding decodedOwner source)
    (view : Observation) (value : HistoricalClass) (point : Usize)
    (observation : ObservedClassContact decodedOwner view value point)
    (access values : Slice Bool) (tables : CanonicalTableContact access values)
    (nodes : Slice intuit.formula.Node) (formula : IFormula)
    (formulaContact : CanonicalFormulaContact nodes formula)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) (updated : Slice Bool)
    (reached : ReachedCalls access values nodes point scratch construction evaluation
      (.Ok judgement, updated)) :
    SuccessOutcome source formula access values nodes point scratch construction evaluation
      judgement updated := by
  obtain ⟨query, constructed, actual⟩ := reached
  obtain ⟨⟨modelEqual, formulaEqual, worldEqual, _⟩, _⟩ :=
    (Intuit.Query.new_eq_ok_iff _ _ _ _).mp constructed.2.2.2
  rcases query with ⟨model, rawFormula, world, cells⟩
  dsimp at modelEqual formulaEqual worldEqual
  subst model rawFormula world
  obtain ⟨_, modelValid, queryValid, publicOutcome⟩ :=
    reached_evaluation_contract access values tables nodes point construction _ constructed
      scratch evaluation (.Ok judgement, updated) actual
  have publicCanonical : Intuit.Evaluation.PublicOutcome
      ⟨observerModel, ⟨2#usize, nodes⟩, point, cells⟩ observerModel_valid queryValid
      scratch evaluation (.Ok judgement, updated) := publicOutcome
  have successful := publicCanonical.2.2.2
  have finiteTruth : Intuit.ForcesTruth finiteModel.semantic
      ⟨⟨point.val, queryValid.subject.world⟩⟩
      (Intuit.Evaluation.rootFormula queryValid.subject) judgement.truth := successful.2.2.2
  have sameWorld :
      (⟨⟨point.val, queryValid.subject.world⟩⟩ :
        MinervaOrder.Intuitionistic.Finite.World finiteFrame) = ⟨classWorld value⟩ := by
    congr 1
    exact Fin.ext observation.point
  have sameFormula : Intuit.Evaluation.rootFormula queryValid.subject = formula :=
    formulaContact queryValid.subject.nodes queryValid.subject.nonempty
  have namedTruth : Intuit.ForcesTruth finiteModel.semantic
      ⟨⟨point.val, queryValid.subject.world⟩⟩ formula judgement.truth :=
    sameFormula ▸ finiteTruth
  have associatedTruth :
      Intuit.ForcesTruth finiteModel.semantic ⟨classWorld value⟩ formula judgement.truth :=
    sameWorld ▸ namedTruth
  exact ⟨_, constructed, actual, observerModel_valid, queryValid, publicCanonical,
    successful.1, successful.2.1, publicCanonical.1,
    (observed_truth_exact decodedOwner source decoded view value point observation
      formula judgement.truth).mp associatedTruth⟩

/-- For every supplied complete decoded return, preserve all reached stages and
exact scratch; only an actual Ok judgement transfers checked truth to the decoded
owner's fixed generated-call future relation. This is conditional native contact,
not a theorem that all native executions supply these premises. -/
theorem returned_judgement_contact (decodedOwner : SharedBounds) (source : State)
    (decoded : FaithfulNativeOwnerDecoding decodedOwner source)
    (view : Observation) (value : HistoricalClass) (point : Usize)
    (observation : ObservedClassContact decodedOwner view value point)
    (access values : Slice Bool) (tables : CanonicalTableContact access values)
    (nodes : Slice intuit.formula.Node) (formula : IFormula)
    (formulaContact : CanonicalFormulaContact nodes formula)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (pair : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError × Slice Bool)
    (reached : ReachedCalls access values nodes point scratch construction evaluation pair) :
    StageOutcome access values nodes point scratch construction evaluation pair ∧
      ∀ judgement, pair.1 = .Ok judgement →
        SuccessOutcome source formula access values nodes point scratch construction evaluation
          judgement pair.2 := by
  rcases pair with ⟨result, updated⟩
  constructor
  · refine ⟨reached, ?_⟩
    cases result with
    | Err error =>
      cases error with
      | Frame error => trivial
      | Model error => trivial
      | Formula error => trivial
      | Query error => trivial
      | Evaluation refusal =>
        obtain ⟨query, constructed, actual⟩ := reached
        exact ⟨query, constructed, reached_evaluation_contract access values tables nodes point
          construction query constructed scratch evaluation (.Err refusal, updated) actual⟩
    | Ok judgement =>
      obtain ⟨query, constructed, actual⟩ := reached
      exact ⟨query, constructed, reached_evaluation_contract access values tables nodes point
        construction query constructed scratch evaluation (.Ok judgement, updated) actual⟩
  · intro judgement accepted
    cases result with
    | Err error => cases accepted
    | Ok current =>
      have equal : current = judgement := core.result.Result.Ok.inj accepted
      subst current
      exact returned_success_contact decodedOwner source decoded view value point observation
        access values tables nodes formula formulaContact scratch construction evaluation
        judgement updated reached

end Minerva.Verification.Issy.SharedBoundsNativeObservation

/-- info: 'Minerva.Verification.Issy.SharedBoundsNativeObservation.observed_world_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsNativeObservation.observed_world_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsNativeObservation.observed_truth_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsNativeObservation.observed_truth_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsNativeObservation.reached_evaluation_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsNativeObservation.reached_evaluation_contract

/-- info: 'Minerva.Verification.Issy.SharedBoundsNativeObservation.returned_success_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsNativeObservation.returned_success_contact

/-- info: 'Minerva.Verification.Issy.SharedBoundsNativeObservation.returned_judgement_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsNativeObservation.returned_judgement_contact
