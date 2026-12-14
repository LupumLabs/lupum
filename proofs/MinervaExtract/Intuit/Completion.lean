import Intuit.Evaluation
import MinervaOrder.IntuitionisticPresentation

/-!
# Generated judgements over admissible completions

The presentation uses the generated model's validated frame and vocabulary.
Coverage and row provenance remain explicit premises; successful evaluation
alone establishes neither. No copied evaluator or replacement model is used.
-/

namespace Intuit.Completion

open Aeneas Aeneas.Std Result
open intuit
open MinervaOrder.Intuitionistic

abbrev Presentation (M : model.Model) (valid : Intuit.Model.Valid M) :=
  Finite.Presentation (Intuit.Frame.semantic M.frame valid.1)

abbrev exploration {M : model.Model} {valid : Intuit.Model.Valid M}
    (P : Presentation M valid) := P.exploration (Intuit.Model.semantic M valid)

theorem truth_iff {M : model.Model} {valid : Intuit.Model.Valid M}
    (P : Presentation M valid) (C : MinervaOrder.Intuitionistic.Completion (exploration P))
    {w : Fin M.frame.worlds.val} (closed : P.closedCone w = true)
    (φ : Formula (Fin M.atoms.val)) (truth : evaluate.Truth) :
    ForcesTruth C.model ⟨C.embed w⟩ φ truth ↔
      ForcesTruth (Intuit.Model.semantic M valid).semantic ⟨w⟩ φ truth := by
  cases truth with
  | Forced => exact P.completion_forces_iff _ C closed φ
  | Neither =>
    exact and_congr (not_congr (P.completion_forces_iff _ C closed φ))
      (not_congr (P.completion_forces_iff _ C closed φ.neg))
  | NegationForced => exact P.completion_forces_iff _ C closed φ.neg

theorem evaluate_closed (Q : query.Query) (valid : Intuit.Model.Valid Q.model)
    (checked : Query.Valid Q) (P : Presentation Q.model valid)
    (closed : P.closedCone ⟨Q.world.val, checked.subject.world⟩ = true)
    (scratch : Slice Bool) (limits : error.Limits) (judgement : evaluate.Judgement)
    (updated : Slice Bool)
    (evaluated : intuit.evaluate.Query.evaluate Q scratch limits = ok (.Ok judgement, updated)) :
    judgement.query = Q ∧ judgement.work.val = Evaluation.work Q valid checked ∧
      Preserves scratch updated 0 Q.cells.val ∧
      ∀ C : MinervaOrder.Intuitionistic.Completion (exploration P),
        ForcesTruth C.model ⟨C.embed ⟨Q.world.val, checked.subject.world⟩⟩
          (Evaluation.rootFormula checked.subject) judgement.truth := by
  obtain ⟨pair, execution, preserved, outcome⟩ := Evaluation.evaluate Q valid checked scratch limits
  have equal : pair = (.Ok judgement, updated) := Result.ok.inj (execution.symm.trans evaluated)
  subst pair
  obtain ⟨_, _, sameQuery, used, _, truth⟩ := outcome
  refine ⟨sameQuery, used, preserved, ?_⟩
  intro C
  exact (truth_iff P C closed (Evaluation.rootFormula checked.subject) judgement.truth).mpr truth

theorem positive_forcing (Q : query.Query) (valid : Intuit.Model.Valid Q.model)
    (checked : Query.Valid Q) (P : Presentation Q.model valid)
    (positive : (Evaluation.rootFormula checked.subject).Positive)
    (scratch : Slice Bool) (limits : error.Limits) (judgement : evaluate.Judgement)
    (updated : Slice Bool)
    (evaluated : intuit.evaluate.Query.evaluate Q scratch limits = ok (.Ok judgement, updated))
    (C : MinervaOrder.Intuitionistic.Completion (exploration P)) :
    judgement.truth = .Forced ↔
      C.Forces ⟨Q.world.val, checked.subject.world⟩ (Evaluation.rootFormula checked.subject) := by
  obtain ⟨pair, execution, _, outcome⟩ := Evaluation.evaluate Q valid checked scratch limits
  have equal : pair = (.Ok judgement, updated) := Result.ok.inj (execution.symm.trans evaluated)
  subst pair
  obtain ⟨_, _, _, _, _, truth⟩ := outcome
  have transfer := (C.forces_positive_iff positive ⟨Q.world.val, checked.subject.world⟩).trans
    (P.forces_iff _ ⟨Q.world.val, checked.subject.world⟩ (Evaluation.rootFormula checked.subject))
  rw [transfer]
  cases ht : judgement.truth with
  | Forced =>
    simp only [ht, ForcesTruth] at truth
    exact ⟨fun _ => truth, fun _ => rfl⟩
  | Neither =>
    simp only [ht, ForcesTruth] at truth
    simp [truth.1]
  | NegationForced =>
    simp only [ht, ForcesTruth] at truth
    have absent : ¬(Intuit.Model.semantic Q.model valid).semantic.Forces
        ⟨⟨Q.world.val, checked.subject.world⟩⟩ (Evaluation.rootFormula checked.subject) :=
      fun forced => truth _ le_rfl forced
    simp [absent]

end Intuit.Completion

/-- info: 'Intuit.Completion.truth_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Completion.truth_iff
/-- info: 'Intuit.Completion.evaluate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Completion.evaluate_closed
/-- info: 'Intuit.Completion.positive_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Completion.positive_forcing
