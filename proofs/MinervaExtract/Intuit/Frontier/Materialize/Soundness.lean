import Intuit.Frontier.Materialize.Content
import Intuit.Refutation

/-! Materialized borrows compose with the existing independently budgeted validators. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result intuit

theorem Returned.presentation {witness : frontier.FrontierWitness}
    {layout : frontier.materialize.FrontierLayout} {before after : Buffers}
    {tables : frontier.materialize.FrontierTables} (result : Returned witness layout before after tables)
    (storage updated : Slice Bool) (reachabilityLimits : error.Limits)
    (closure : reachability.Reachability)
    (reached : reachability.Rows.reachability tables.rows storage reachabilityLimits = ok (.Ok closure, updated))
    (valuationLimits : error.Limits) (candidate : presentation.Presentation)
    (valued : presentation.Reachability.with_valuation closure witness.subject.observation.atoms
      tables.valuation valuationLimits = ok (.Ok candidate)) :
    Presentation.Valid candidate ∧ candidate.reachability.rows = tables.rows ∧
      candidate.atoms = witness.subject.observation.atoms ∧ candidate.values = tables.valuation := by
  have built := Reachability.Construction.built_of_success tables.rows result.valid storage reachabilityLimits closure updated reached
  obtain ⟨validRows, normalized⟩ := Presentation.built_self built
  obtain ⟨answer, run, outcome⟩ := Presentation.construct closure validRows normalized
    witness.subject.observation.atoms tables.valuation valuationLimits
  have same : answer = .Ok candidate := Result.ok.inj (run.symm.trans valued)
  subst answer
  obtain ⟨identity, valid, _⟩ := outcome
  exact ⟨valid, by rw [identity]; exact built.rows, by rw [identity], by rw [identity]⟩

theorem Returned.sound {witness : frontier.FrontierWitness}
    {layout : frontier.materialize.FrontierLayout} {before after : Buffers}
    {tables : frontier.materialize.FrontierTables} (result : Returned witness layout before after tables)
    (valid : Query.Valid witness.subject)
    (storage access : Slice Bool) (reachabilityLimits : error.Limits) (closure : reachability.Reachability)
    (reached : reachability.Rows.reachability tables.rows storage reachabilityLimits = ok (.Ok closure, access))
    (valuationLimits : error.Limits) (candidate : presentation.Presentation)
    (valued : presentation.Reachability.with_valuation closure witness.subject.observation.atoms
      tables.valuation valuationLimits = ok (.Ok candidate))
    (constructionLimits : error.Limits) (C : completion.Completion)
    (constructed : completion.Completion.new witness.subject.observation candidate tables.embedding constructionLimits = ok (.Ok C))
    (Q : completion.query.CompletionQuery)
    (queried : completion.query.Completion.query C witness.subject.query.formula witness.subject.query.world = ok (.Ok Q))
    (scratch updated : Slice Bool) (evaluationLimits : error.Limits) (counter : completion.query.Refutation)
    (refuted : completion.query.CompletionQuery.refute Q .NegationForced scratch evaluationLimits = ok (.Ok (some counter), updated)) :
    ∃ (checked : CompletionQuery.Valid Q) (admitted : Countercompletion.Valid Q.completion),
      Preserves scratch updated 0 Q.query.cells.val ∧
      Evaluation.Ready Q.query (Refutation.model_valid Q checked admitted) checked.query scratch evaluationLimits ∧
      counter.subject = Q ∧ counter.claim = .NegationForced ∧ counter.judgement.query = Q.query ∧
      counter.judgement.work.val = Evaluation.work Q.query (Refutation.model_valid Q checked admitted) checked.query ∧
      ¬∀ completion : MinervaOrder.Intuitionistic.Completion (Countercompletion.exploration Q.completion admitted),
        (Refutation.claim .NegationForced).Holds completion.model
          ⟨completion.embed (Refutation.world Q checked admitted)⟩ (Refutation.formula Q checked) := by
  have proposed := (result.presentation storage access reachabilityLimits closure reached valuationLimits candidate valued).1
  apply Refutation.sound_of_construction witness.subject.observation candidate tables.embedding
    valid.observation proposed constructionLimits C constructed witness.subject.query.formula
    witness.subject.query.world _ valid.query.subject.nonempty Q queried .NegationForced
    scratch updated evaluationLimits counter refuted
  simpa only [valid.query.subject.vocabulary] using valid.query.subject.nodes

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.Returned.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned.presentation

/-- info: 'Intuit.Frontier.Materialize.Returned.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Returned.sound
