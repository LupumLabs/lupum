import Intuit.Frontier.Mapped.Coverage
import Intuit.Frontier.Map.Public
import Intuit.Frontier.Negation.Preflight

/-! Public results retain the exact question and carry universal or counterexample semantics. -/

namespace Intuit.Frontier.Mapped

open Aeneas Aeneas.Std Result intuit Intuit.Frontier.Negation

def PublicPost (encoding : cnf.Cnf) (P : presentation.Presentation) (world : Std.Usize) (mapping : Map.Table)
    (proofs : frontier.negation.FrontierProofs) (scratch : frontier.negation.NegationScratch)
    (limits : error.Limits) (result : core.result.Result frontier.negation.NegationOutcome frontier.negation.NegationError)
    (afterAssignments afterTrail afterEvaluation : frontier.negation.NegationScratch) : Prop :=
  Intuit.Rup.Frame none scratch.assignments afterAssignments.assignments encoding.«variables».val ∧
  Intuit.Rup.Frame 0#usize scratch.trail afterTrail.trail encoding.«variables».val ∧
  Preserves scratch.evaluation afterEvaluation.evaluation 0 encoding.formula.nodes.val.length ∧
  match result with
  | .Err _ => True
  | .Ok (.Proven proof) => ∃ valid : Query.Valid proof.subject,
      proof.subject.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) encoding.formula world proof.subject.query ∧
      proof.work.val ≤ limits.work.val ∧
      (exploration valid.observation).Forces (root proof.subject valid)
        (Evaluation.rootFormula (sourceSubject proof.subject valid)).neg ∧
      consumedSources proofs proofs.entries.val.length =
        selectedBefore mapping proof.subject.observation.reachability.frame.worlds.val
  | .Ok (.Witness witness) => ∃ valid : Query.Valid witness.subject,
      witness.subject.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) encoding.formula world witness.subject.query ∧
      witness.work.val ≤ limits.work.val ∧
      ∃ inside : witness.source.val < witness.subject.observation.reachability.frame.worlds.val,
        Rup.SourceAssumptions witness.subject.observation ⟨witness.source.val, inside⟩ witness.values ∧
        Encoding.Sealed witness.subject.observation (root witness.subject valid) ⟨witness.source.val, inside⟩ ∧
        ¬(exploration valid.observation).Forces (root witness.subject valid)
          (Evaluation.rootFormula (sourceSubject witness.subject valid)).neg

variable {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits} {F : formula.Formula}
  {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
  {encodingLimits : error.Limits} {encoding : cnf.Cnf}

theorem public_run (P : presentation.Presentation) (valid : Presentation.Valid P)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (world : Std.Usize) (mapping : Map.Table) (coverLimits : error.Limits)
    (cover : frontier.cover.FrontierCover)
    (coverReturned : intuit_cover_extraction_root P world mapping coverLimits = ok (.Ok cover))
    (proofs : frontier.negation.FrontierProofs)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits) :
    ∃ result afterAssignments afterTrail afterEvaluation,
      intuit_covered_negation_extraction_root encoding cover proofs scratch limits =
        ok (result, afterAssignments, afterTrail, afterEvaluation) ∧
      PublicPost encoding P world mapping proofs scratch limits result afterAssignments afterTrail afterEvaluation := by
  obtain ⟨coverObservation, coverWorld, coverMapping, ⟨mapCapacity, mapAdmitted, _⟩, _⟩ :=
    Map.public_returned valid coverReturned
  obtain ⟨built, builtRun, construction⟩ :=
    Cnf.constructed_formula atoms nodes formulaLimits F formed ends baseLiterals encodingLimits
  rw [encoded] at builtRun
  cases Result.ok.inj builtRun
  have sameFormula := construction.1.formula
  have formedFormula := (Formula.new_eq_ok_iff atoms nodes formulaLimits F).mp formed
  have formulaValid : Intuit.Formula.Valid F.atoms.val F.nodes := by
    rw [formedFormula.1]
    exact formedFormula.2.2.2.2.1
  have formulaNonempty : F.nodes.val.length ≠ 0 := by
    rw [formedFormula.1]
    exact formedFormula.2.2.2.1
  obtain ⟨queryResult, queryRun, queryOutcome⟩ := Query.construct P valid F formulaValid formulaNonempty world
  rw [intuit_covered_negation_extraction_root, frontier.negation.mapped.Cnf.check_covered_negation]
  simp only [frontier.cover.FrontierCover.impl.observation, frontier.cover.FrontierCover.impl.world,
    coverObservation, coverWorld, cnf.Cnf.impl.formula, sameFormula, bind_tc_ok, queryRun, core.result.Result.Insts.CoreOpsTry.branch]
  cases queryResult with
  | Err failure =>
    cases failure <;>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        frontier.negation.NegationError.Insts.CoreConvertFromError.from, bind_tc_ok]
    all_goals exact ⟨_, _, _, _, rfl, Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., preserves_refl .., trivial⟩
  | Ok Q =>
    simp only [bind_tc_ok]
    obtain ⟨observation, matched, queryValid⟩ := queryOutcome
    have mapped : Map.Admitted Q.observation (root Q queryValid) mapping := by
      have sameRoot := matched.2.2.1
      cases observation
      simpa only [root, sameRoot] using mapAdmitted
    have formedQ : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula) := by
      rw [matched.2.1]
      exact formed
    have encodedQ : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
        ok (.Ok encoding, afterEnds, afterLiterals) := by rw [matched.2.1]; exact encoded
    have formulaMatch : encoding.formula = Q.query.formula := sameFormula.trans matched.2.1.symm
    have retained : Intuit.Query.Matches (Presentation.rawModel P) encoding.formula world Q.query := by
      rw [sameFormula]
      exact matched
    obtain ⟨admitted, preflightRun, capacity⟩ := Negation.preflight encoding Q proofs (Slice.len scratch.assignments)
      (Slice.len scratch.trail) scratch.evaluation limits
    rw [preflightRun]
    simp only [bind_tc_ok]
    cases admitted with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, _, _, _, rfl, Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., preserves_refl .., trivial⟩
    | Ok accepted =>
      cases accepted
      simp only [bind_tc_ok]
      simp only [frontier.cover.FrontierCover.impl.mapping, coverMapping, bind_tc_ok, error.bound]
      by_cases exceeds : Slice.len mapping > limits.cells
      · simp only [exceeds, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from]
        exact ⟨_, _, _, _, rfl, Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., preserves_refl .., trivial⟩
      · simp only [exceeds, ite_false, bind_tc_ok]
        obtain ⟨result, assignments, trail, evaluation, traversed, covered⟩ :=
          coverage_run Q queryValid formedQ encodedQ mapping mapped proofs scratch limits
        rw [traversed]
        simp only [bind_tc_ok, uncurry_apply_pair]
        have assignmentFrame := covered.1.1
        have trailFrame := covered.1.2.1
        have evaluationFrame : Preserves scratch.evaluation evaluation.evaluation 0 encoding.formula.nodes.val.length := by
          rw [formulaMatch]
          exact covered.1.2.2
        cases result with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, _, _, _, rfl, assignmentFrame, trailFrame, evaluationFrame, trivial⟩
        | Ok result =>
          simp only [bind_tc_ok]
          cases result with
          | Complete used =>
            obtain ⟨bounded, obligations, named⟩ := covered.2
            exact ⟨_, _, _, _, rfl, assignmentFrame, trailFrame, evaluationFrame,
              queryValid, observation, retained, bounded,
              (Encoding.negation_iff queryValid.observation (sourceSubject Q queryValid)).mpr obligations, named⟩
          | Witness source used =>
            obtain ⟨bounded, inside, sealed, truth⟩ := covered.2
            obtain ⟨start, stop, values, multiplied, added, sliced, assumptions⟩ :=
              source_values Q.observation queryValid.observation.model.2.1 source inside
            rw [queryValid.model]
            simp only [multiplied, bind_tc_ok, added, sliced]
            refine ⟨_, _, _, _, rfl, assignmentFrame, trailFrame, evaluationFrame,
              queryValid, observation, retained, bounded, inside, assumptions, sealed, ?_⟩
            intro universal
            have obligations := (Encoding.negation_iff queryValid.observation (sourceSubject Q queryValid)).mp universal
            exact Bool.false_ne_true ((obligations.2 ⟨source.val, inside⟩ sealed).symm.trans truth)

theorem preflight_preserves (encoding : cnf.Cnf) (cover : frontier.cover.FrontierCover)
    (Q : frontier.FrontierQuery) (proofs : frontier.negation.FrontierProofs)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (failure : frontier.negation.NegationError)
    (constructed : frontier.Presentation.frontier_query cover.observation encoding.formula cover.world = ok (.Ok Q))
    (refused : frontier.negation.preflight encoding Q proofs (Slice.len scratch.assignments)
      (Slice.len scratch.trail) scratch.evaluation limits = ok (.Err failure)) :
    intuit_covered_negation_extraction_root encoding cover proofs scratch limits =
      ok (.Err failure, scratch, scratch, scratch) := by
  simp only [intuit_covered_negation_extraction_root, frontier.negation.mapped.Cnf.check_covered_negation,
    frontier.cover.FrontierCover.impl.observation, frontier.cover.FrontierCover.impl.world,
    cnf.Cnf.impl.formula, bind_tc_ok, constructed, core.result.Result.Insts.CoreOpsTry.branch,
    refused, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]

theorem public_returned (P : presentation.Presentation) (valid : Presentation.Valid P)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (world : Std.Usize) (mapping : Map.Table) (coverLimits : error.Limits)
    (cover : frontier.cover.FrontierCover)
    (coverReturned : intuit_cover_extraction_root P world mapping coverLimits = ok (.Ok cover))
    (proofs : frontier.negation.FrontierProofs)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (result : core.result.Result frontier.negation.NegationOutcome frontier.negation.NegationError)
    (afterAssignments afterTrail afterEvaluation : frontier.negation.NegationScratch)
    (returned : intuit_covered_negation_extraction_root encoding cover proofs scratch limits =
      ok (result, afterAssignments, afterTrail, afterEvaluation)) :
    PublicPost encoding P world mapping proofs scratch limits result afterAssignments afterTrail afterEvaluation := by
  obtain ⟨actualResult, assignments, trail, evaluation, actual, outcome⟩ :=
    public_run P valid formed encoded world mapping coverLimits cover coverReturned proofs scratch limits
  rw [returned] at actual
  cases Result.ok.inj actual
  exact outcome

end Intuit.Frontier.Mapped

/-- info: 'Intuit.Frontier.Mapped.public_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.public_run
/-- info: 'Intuit.Frontier.Mapped.preflight_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.preflight_preserves
/-- info: 'Intuit.Frontier.Mapped.public_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.public_returned
