import Intuit.CompletionQuery
import Intuit.Countercompletion.Construction
import Intuit.Evaluation
import MinervaOrder.IntuitionisticAdmissibility

namespace Intuit.Refutation

open Aeneas Aeneas.Std Result intuit

def claim : completion.query.Claim → MinervaOrder.Intuitionistic.Claim
  | .Forced => .forced
  | .NotForced => .notForced
  | .NegationForced => .negationForced

def holds : completion.query.Claim → evaluate.Truth → Bool
  | .Forced, .Forced | .NotForced, .Neither | .NotForced, .NegationForced
  | .NegationForced, .NegationForced => true
  | _, _ => false

theorem holds_eq (request : completion.query.Claim) (truth : evaluate.Truth) :
    completion.query.Claim.holds request truth = ok (holds request truth) := by
  cases request <;> cases truth <;> rfl

theorem holds_iff {W Atom : Type} [Preorder W]
    (M : MinervaOrder.Intuitionistic.Model W Atom) (w : W)
    (formula : MinervaOrder.Intuitionistic.Formula Atom)
    (request : completion.query.Claim) (truth : evaluate.Truth)
    (classified : ForcesTruth M w formula truth) :
    holds request truth = true ↔ (claim request).Holds M w formula := by
  have incompatible : ¬(M.Forces w formula ∧ M.Forces w formula.neg) :=
    fun both => both.2 w le_rfl both.1
  cases request <;> cases truth <;>
    simp_all [holds, claim, ForcesTruth, MinervaOrder.Intuitionistic.Claim.Holds]

def finish (Q : completion.query.CompletionQuery) (request : completion.query.Claim) :
    core.result.Result evaluate.Judgement error.Refusal →
      core.result.Result (Option completion.query.Refutation) error.Refusal
  | .Err refusal => .Err refusal
  | .Ok judgement =>
      if holds request judgement.truth then .Ok none
      else .Ok (some ⟨Q, request, judgement⟩)

/-- The complete result retains the evaluator's returned scratch, including on refusal. -/
theorem refute_eq (Q : completion.query.CompletionQuery) (request : completion.query.Claim)
    (scratch : Slice Bool) (limits : error.Limits) :
    completion.query.CompletionQuery.refute Q request scratch limits = (do
      let (result, updated) ← evaluate.Query.evaluate Q.query scratch limits
      ok (finish Q request result, updated)) := by
  simp only [completion.query.CompletionQuery.refute,
    completion.query.CompletionQuery.candidate_query, bind_tc_ok]
  cases execution : evaluate.Query.evaluate Q.query scratch limits with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, updated⟩
    cases result <;> simp [finish, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, evaluate.Judgement.impl.truth, holds_eq]
    split <;> rfl

def CandidateHolds (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) : Prop :=
  (claim request).Holds (Intuit.Model.semantic Q.query.model valid).semantic
    ⟨⟨Q.query.world.val, checked.subject.world⟩⟩ (Evaluation.rootFormula checked.subject)

def Outcome (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result (Option completion.query.Refutation) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 Q.query.cells.val ∧
    match pair.1 with
    | .Err _ => ¬Evaluation.Ready Q.query valid checked scratch limits
    | .Ok none => Evaluation.Ready Q.query valid checked scratch limits ∧
        CandidateHolds Q valid checked request
    | .Ok (some counter) => Evaluation.Ready Q.query valid checked scratch limits ∧
        counter.subject = Q ∧ counter.claim = request ∧ counter.judgement.query = Q.query ∧
        counter.judgement.work.val = Evaluation.work Q.query valid checked ∧
        ¬CandidateHolds Q valid checked request

theorem refute (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, completion.query.CompletionQuery.refute Q request scratch limits = ok pair ∧
      Outcome Q valid checked request scratch limits pair := by
  obtain ⟨⟨result, updated⟩, returned, preserved, outcome⟩ :=
    Evaluation.evaluate Q.query valid checked scratch limits
  rw [refute_eq, returned]
  simp only [bind_tc_ok]
  refine ⟨_, rfl, preserved, ?_⟩
  cases result with
  | Err _ => exact outcome
  | Ok judgement =>
    obtain ⟨ready, _, same, work, _, truth⟩ := outcome
    have semantic := holds_iff _ _ _ request judgement.truth truth
    change holds request judgement.truth = true ↔ CandidateHolds Q valid checked request at semantic
    by_cases accepted : holds request judgement.truth = true
    · simp only [finish, accepted, ite_true]
      exact ⟨ready, semantic.mp accepted⟩
    · simp only [finish, accepted]
      exact ⟨ready, rfl, rfl, same, work, fun holds => accepted (semantic.mpr holds)⟩

theorem returned (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) (scratch updated : Slice Bool) (limits : error.Limits)
    (counter : completion.query.Refutation)
    (execution : completion.query.CompletionQuery.refute Q request scratch limits =
      ok (.Ok (some counter), updated)) :
    Preserves scratch updated 0 Q.query.cells.val ∧
      Evaluation.Ready Q.query valid checked scratch limits ∧
      counter.subject = Q ∧ counter.claim = request ∧ counter.judgement.query = Q.query ∧
      counter.judgement.work.val = Evaluation.work Q.query valid checked ∧
      ¬CandidateHolds Q valid checked request := by
  obtain ⟨pair, returned, outcome⟩ := refute Q valid checked request scratch limits
  have same := Result.ok.inj (returned.symm.trans execution)
  subst pair
  exact outcome

theorem refutes_iff (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) (scratch : Slice Bool) (limits : error.Limits) :
    (∃ counter updated, completion.query.CompletionQuery.refute Q request scratch limits =
      ok (.Ok (some counter), updated)) ↔
        Evaluation.Ready Q.query valid checked scratch limits ∧ ¬CandidateHolds Q valid checked request := by
  obtain ⟨⟨result, updated⟩, execution, _, outcome⟩ := refute Q valid checked request scratch limits
  rw [execution]
  cases result with
  | Err _ =>
    constructor
    · rintro ⟨_, _, impossible⟩; cases impossible
    · intro accepted; exact False.elim (outcome accepted.1)
  | Ok value =>
    cases value with
    | none =>
      constructor
      · rintro ⟨_, _, impossible⟩; cases impossible
      · intro accepted; exact False.elim (accepted.2 outcome.2)
    | some counter =>
      exact ⟨fun _ => ⟨outcome.1, outcome.2.2.2.2.2⟩, fun _ => ⟨counter, updated, rfl⟩⟩

/-- A non-refuting candidate establishes only its own claim, never the universal. -/
theorem no_refutation_iff (Q : completion.query.CompletionQuery)
    (valid : Intuit.Model.Valid Q.query.model) (checked : Query.Valid Q.query)
    (request : completion.query.Claim) (scratch : Slice Bool) (limits : error.Limits) :
    (∃ updated, completion.query.CompletionQuery.refute Q request scratch limits = ok (.Ok none, updated)) ↔
      Evaluation.Ready Q.query valid checked scratch limits ∧ CandidateHolds Q valid checked request := by
  obtain ⟨⟨result, updated⟩, execution, _, outcome⟩ := refute Q valid checked request scratch limits
  rw [execution]
  cases result with
  | Err _ =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro accepted; exact False.elim (outcome accepted.1)
  | Ok value =>
    cases value with
    | none => exact ⟨fun _ => outcome, fun _ => ⟨updated, rfl⟩⟩
    | some counter =>
      constructor
      · rintro ⟨_, impossible⟩; cases impossible
      · intro accepted; exact False.elim (outcome.2.2.2.2.2 accepted.2)

theorem returned_evaluation (Q : completion.query.CompletionQuery) (request : completion.query.Claim)
    (scratch updated : Slice Bool) (limits : error.Limits) (counter : completion.query.Refutation)
    (execution : completion.query.CompletionQuery.refute Q request scratch limits =
      ok (.Ok (some counter), updated)) :
    evaluate.Query.evaluate Q.query scratch limits = ok (.Ok counter.judgement, updated) ∧
      counter.subject = Q ∧ counter.claim = request ∧ holds request counter.judgement.truth = false := by
  rw [refute_eq] at execution
  cases evaluated : evaluate.Query.evaluate Q.query scratch limits with
  | fail _ => simp [evaluated] at execution
  | div => simp [evaluated] at execution
  | ok pair =>
    rcases pair with ⟨result, storage⟩
    cases result with
    | Err _ => simp [evaluated, finish] at execution
    | Ok judgement =>
      by_cases accepted : holds request judgement.truth = true
      · simp [evaluated, finish, accepted] at execution
      · simp [evaluated, finish, accepted] at execution
        rcases execution with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, by simpa using accepted⟩

theorem model_valid (Q : completion.query.CompletionQuery) (checked : CompletionQuery.Valid Q)
    (admitted : Countercompletion.Valid Q.completion) : Intuit.Model.Valid Q.query.model := by
  rw [checked.model]
  exact admitted.candidate.model

def world (Q : completion.query.CompletionQuery) (checked : CompletionQuery.Valid Q)
    (admitted : Countercompletion.Valid Q.completion) :
    Fin Q.completion.observation.reachability.frame.worlds.val :=
  ⟨Q.world.val, by rw [← admitted.size]; exact checked.world⟩

def formula (Q : completion.query.CompletionQuery) (checked : CompletionQuery.Valid Q) :
    MinervaOrder.Intuitionistic.Formula (Fin Q.completion.candidate.atoms.val) :=
  cast (congrArg (fun M : model.Model => MinervaOrder.Intuitionistic.Formula (Fin M.atoms.val))
    checked.model) (Evaluation.rootFormula checked.query.subject)

theorem candidateHolds_iff (Q : completion.query.CompletionQuery) (checked : CompletionQuery.Valid Q)
    (admitted : Countercompletion.Valid Q.completion) (request : completion.query.Claim) :
    CandidateHolds Q (model_valid Q checked admitted) checked.query request ↔
      (claim request).Holds
        (Intuit.Model.semantic (Presentation.rawModel Q.completion.candidate) admitted.candidate.model).semantic
        ⟨(Countercompletion.semantic Q.completion admitted).embed (world Q checked admitted)⟩
        (formula Q checked) := by
  rcases Q with ⟨C, ⟨M, F, image, cells⟩, point⟩
  have same := checked.model
  change M = Presentation.rawModel C.candidate at same
  subst M
  have mapped : (Countercompletion.semantic C admitted).embed (world _ checked admitted) =
      ⟨image.val, checked.query.subject.world⟩ := by
    apply Fin.ext
    change Countercompletion.mapped C point.val = image.val
    have inside := checked.world
    have position := checked.image
    change image = C.embedding.val[point.val] at position
    rw [position]
    simp [Countercompletion.mapped, inside]
  rw [mapped]
  rfl

/-- Refutation authority names the retained observation, candidate, formula, world, and claim. -/
theorem sound (Q : completion.query.CompletionQuery) (checked : CompletionQuery.Valid Q)
    (admitted : Countercompletion.Valid Q.completion) (request : completion.query.Claim)
    (scratch updated : Slice Bool) (limits : error.Limits) (counter : completion.query.Refutation)
    (execution : completion.query.CompletionQuery.refute Q request scratch limits =
      ok (.Ok (some counter), updated)) :
    Preserves scratch updated 0 Q.query.cells.val ∧
      Evaluation.Ready Q.query (model_valid Q checked admitted) checked.query scratch limits ∧
      counter.subject = Q ∧ counter.claim = request ∧ counter.judgement.query = Q.query ∧
      counter.judgement.work.val = Evaluation.work Q.query (model_valid Q checked admitted) checked.query ∧
      ¬∀ C : MinervaOrder.Intuitionistic.Completion (Countercompletion.exploration Q.completion admitted),
        (claim request).Holds C.model ⟨C.embed (world Q checked admitted)⟩ (formula Q checked) := by
  obtain ⟨preserved, ready, subject, requestEq, query, work, failure⟩ :=
    returned Q (model_valid Q checked admitted) checked.query request scratch updated limits counter execution
  refine ⟨preserved, ready, subject, requestEq, query, work,
    (Countercompletion.semantic Q.completion admitted).refutes
    (world Q checked admitted) (formula Q checked) (claim request) ?_⟩
  exact fun holds => failure ((candidateHolds_iff Q checked admitted request).mpr holds)

theorem sound_of_construction (observation candidate : presentation.Presentation)
    (embedding : Slice Std.Usize) (observed : Presentation.Valid observation)
    (proposed : Presentation.Valid candidate) (constructionLimits : error.Limits)
    (C : completion.Completion)
    (constructed : completion.Completion.new observation candidate embedding constructionLimits = ok (.Ok C))
    (F : formula.Formula) (point : Std.Usize)
    (nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (nonempty : F.nodes.val.length ≠ 0)
    (Q : completion.query.CompletionQuery)
    (queried : completion.query.Completion.query C F point = ok (.Ok Q))
    (request : completion.query.Claim) (scratch updated : Slice Bool) (evaluationLimits : error.Limits)
    (counter : completion.query.Refutation)
    (execution : completion.query.CompletionQuery.refute Q request scratch evaluationLimits =
      ok (.Ok (some counter), updated)) :
    ∃ (checked : CompletionQuery.Valid Q) (admitted : Countercompletion.Valid Q.completion),
      Preserves scratch updated 0 Q.query.cells.val ∧
      Evaluation.Ready Q.query (model_valid Q checked admitted) checked.query scratch evaluationLimits ∧
      counter.subject = Q ∧ counter.claim = request ∧ counter.judgement.query = Q.query ∧
      counter.judgement.work.val = Evaluation.work Q.query (model_valid Q checked admitted) checked.query ∧
      ¬∀ completion : MinervaOrder.Intuitionistic.Completion (Countercompletion.exploration Q.completion admitted),
        (claim request).Holds completion.model ⟨completion.embed (world Q checked admitted)⟩ (formula Q checked) := by
  have admitted := Countercompletion.valid_of_new observation candidate embedding observed proposed
    constructionLimits C constructed
  have same := ((CompletionQuery.query_eq_ok_iff C F point Q).mp queried).1.1
  have retained : Countercompletion.Valid Q.completion := by rwa [same]
  have checked := CompletionQuery.valid_of_query C F point nodes nonempty Q queried
  exact ⟨checked, retained, sound Q checked retained request scratch updated evaluationLimits counter execution⟩

end Intuit.Refutation

/-- info: 'Intuit.Refutation.claim' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Refutation.claim

/-- info: 'Intuit.Refutation.holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Refutation.holds

/-- info: 'Intuit.Refutation.holds_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Refutation.holds_eq

/-- info: 'Intuit.Refutation.holds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.holds_iff

/-- info: 'Intuit.Refutation.finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Refutation.finish

/-- info: 'Intuit.Refutation.refute_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.refute_eq

/-- info: 'Intuit.Refutation.CandidateHolds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.CandidateHolds

/-- info: 'Intuit.Refutation.Outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.Outcome

/-- info: 'Intuit.Refutation.refute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.refute

/-- info: 'Intuit.Refutation.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.returned

/-- info: 'Intuit.Refutation.refutes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.refutes_iff

/-- info: 'Intuit.Refutation.no_refutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.no_refutation_iff

/-- info: 'Intuit.Refutation.returned_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.returned_evaluation

/-- info: 'Intuit.Refutation.model_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.model_valid

/-- info: 'Intuit.Refutation.world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.world

/-- info: 'Intuit.Refutation.formula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.formula

/-- info: 'Intuit.Refutation.candidateHolds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.candidateHolds_iff

/-- info: 'Intuit.Refutation.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.sound

/-- info: 'Intuit.Refutation.sound_of_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Refutation.sound_of_construction
