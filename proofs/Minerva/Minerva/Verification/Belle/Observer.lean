import Minerva.Verification.Belle.Contact
import Minerva.Verification.Issy.SharedBoundsObserverGenerated

/-! Actual compiler success composes with actual observation and followup returns. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula
open Minerva.Verification.Issy
open SharedBoundsFrame SharedBoundsFutureCore SharedBoundsNativeObservation
open SharedBoundsFollowup SharedBoundsFollowupJudgement SharedBoundsWeightedExecution
open SharedBoundsObserverGenerated
open issy_lifecycle bounds shared_bounds

/-- Compilation supplies the canonical formula contact required by the captured
observer, including for observation returns whose outcome is an error. -/
theorem columns_observation_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (formulaSource : belle.formula.Formula) (p q : Str) (vocabularyWork : Usize)
    (before after : Slice intuit.formula.Node) (compileLimits : intuit.error.Limits)
    (formula : Minerva.Issy.Formula (Fin 2)) (owner : belle.interpretation.Interpretation)
    (distinct : p ≠ q) (admitted : Admitted formulaSource)
    (sourceNames : decoded formulaSource = namedColumns formula)
    (pOccurrence : primitives.deref "P" = ok p) (qOccurrence : primitives.deref "Q" = ok q)
    (compiled : belle.interpretation.Subject.interpret (.Formula formulaSource)
      (columnVocabulary p q vocabularyWork) before compileLimits = ok (.Ok owner, after))
    (source : State) (access : Array Bool 64#usize) (values : Array Bool 16#usize)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (answer : shared_bounds_intuit.SharedBoundsAnswer)
    (buffers : Array Bool 64#usize × Array Bool 16#usize) (updated : Slice Bool)
    (actual : shared_bounds_intuit.observe_evaluate source.val access values owner.formula.nodes scratch
      construction evaluation = ok (answer, buffers, updated)) :
    answer.view = (⟨source.val⟩ : Observation) ∧
    answer.«class» = SharedBoundsGenerated.historicalClass source.val ∧
    SharedBounds.observe source.val = ok answer.view ∧
    Observation.historical_class answer.view = ok answer.«class» ∧
    buffers = (shared_bounds_intuit.ACCESS, shared_bounds_intuit.VALUES) ∧
    Array.to_slice buffers.1 = observerFrame.access ∧
    Array.to_slice buffers.2 = observerModel.values ∧
    StageOutcome observerFrame.access observerModel.values owner.formula.nodes (classPoint answer.«class»)
      scratch construction evaluation (decodePair (answer.outcome, updated)) ∧
    ∀ judgement, answer.outcome = .Ok judgement →
      SuccessOutcome source (Minerva.Integration.IssyIntuit.embed formula) observerFrame.access observerModel.values
        owner.formula.nodes (classPoint answer.«class») scratch construction evaluation judgement updated := by
  exact generated_observation_returned source access values owner.formula.nodes
    (Minerva.Integration.IssyIntuit.embed formula)
    (columns_formula_contact formulaSource p q vocabularyWork before after compileLimits formula owner
      distinct admitted sourceNames pOccurrence qOccurrence compiled)
    scratch construction evaluation answer buffers updated actual

/-- Decisive evidence about the compiled named formula transports along the
complete returned-owner followup while the original query contract is retained. -/
theorem columns_followup_transport [primitives : _root_.Belle.NamedFormula.Primitives]
    (formulaSource : belle.formula.Formula) (p q : Str) (vocabularyWork : Usize)
    (before after : Slice intuit.formula.Node) (compileLimits : intuit.error.Limits)
    (formula : Minerva.Issy.Formula (Fin 2)) (owner : belle.interpretation.Interpretation)
    (distinct : p ≠ q) (admitted : Admitted formulaSource)
    (sourceNames : decoded formulaSource = namedColumns formula)
    (pOccurrence : primitives.deref "P" = ok p) (qOccurrence : primitives.deref "Q" = ok q)
    (compiled : belle.interpretation.Subject.interpret (.Formula formulaSource)
      (columnVocabulary p q vocabularyWork) before compileLimits = ok (.Ok owner, after))
    (source : State) (access : Array Bool 64#usize) (values : Array Bool 16#usize)
    (scratch : Slice Bool) (construction evaluation : intuit.error.Limits)
    (answer : shared_bounds_intuit.SharedBoundsAnswer)
    (buffers : Array Bool 64#usize × Array Bool 16#usize) (updated : Slice Bool)
    (observationActual : shared_bounds_intuit.observe_evaluate source.val access values owner.formula.nodes scratch
      construction evaluation = ok (answer, buffers, updated))
    (firstRequest : Request) (returned : TwoReply)
    (followupActual : SharedBounds.invoke_with_followup source.val firstRequest = ok returned) :
    answer.view = (⟨source.val⟩ : Observation) ∧
    answer.«class» = SharedBoundsGenerated.historicalClass source.val ∧
    buffers = (shared_bounds_intuit.ACCESS, shared_bounds_intuit.VALUES) ∧
    StageOutcome observerFrame.access observerModel.values owner.formula.nodes (classPoint answer.«class»)
      scratch construction evaluation (decodePair (answer.outcome, updated)) ∧
    (followupReceipts source firstRequest).map Subtype.val =
      [(firstRequest, (⟨returned.first, (afterCall source firstRequest).val⟩ : Reply)),
        (followupRequest returned.first, (⟨returned.second, returned.owner⟩ : Reply))] ∧
    execution.calls.Path (followupReceipts source firstRequest) source
      (returnedState source firstRequest returned followupActual) ∧
    calls.Path ((followupReceipts source firstRequest).map Subtype.val) source
      (returnedState source firstRequest returned followupActual) ∧
    ∀ judgement, answer.outcome = .Ok judgement →
      SuccessOutcome source (Minerva.Integration.IssyIntuit.embed formula) observerFrame.access observerModel.values
        owner.formula.nodes (classPoint answer.«class») scratch construction evaluation judgement updated ∧
      (judgement.truth = .Forced → actualModel.Forces
        ⟨returnedState source firstRequest returned followupActual⟩ (Minerva.Integration.IssyIntuit.embed formula)) ∧
      (judgement.truth = .NegationForced → actualModel.Forces
        ⟨returnedState source firstRequest returned followupActual⟩ (Minerva.Integration.IssyIntuit.embed formula).neg) := by
  exact generated_followup_transport source access values owner.formula.nodes
    (Minerva.Integration.IssyIntuit.embed formula)
    (columns_formula_contact formulaSource p q vocabularyWork before after compileLimits formula owner
      distinct admitted sourceNames pOccurrence qOccurrence compiled)
    scratch construction evaluation answer buffers updated observationActual firstRequest returned followupActual

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.columns_observation_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.columns_observation_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.columns_followup_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.columns_followup_transport
