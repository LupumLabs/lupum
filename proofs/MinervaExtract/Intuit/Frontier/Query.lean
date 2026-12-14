import Intuit.Frontier

/-! Frontier queries retain the observation used to construct their model. -/

namespace Intuit.Frontier.Query

open Aeneas Aeneas.Std Result intuit

structure Valid (Q : frontier.FrontierQuery) : Prop where
  observation : Presentation.Valid Q.observation
  query : Intuit.Query.Valid Q.query
  model : Q.query.model = Presentation.rawModel Q.observation

theorem construct (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) :
    ∃ r, frontier.Presentation.frontier_query P F world = ok r ∧
      match r with
      | .Err _ => ¬Intuit.Query.Ready (Presentation.rawModel P) F world
      | .Ok Q => Q.observation = P ∧
          Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧ Valid Q := by
  obtain ⟨result, run, outcome⟩ := Intuit.Query.construct (Presentation.rawModel P) F world
  rw [frontier.Presentation.frontier_query, presentation.Presentation.model]
  simp only [reachability.Reachability.impl.frame, bind_tc_ok]
  rw [run]
  cases result with
  | Err e =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, outcome⟩
  | Ok q =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_, rfl, rfl, outcome.1,
      ⟨valid, Intuit.Query.valid_of_query _ F world nodes nonempty q run, outcome.1.1⟩⟩

theorem valid_of_construction (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (success : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) :
    Q.observation = P ∧ Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧ Valid Q := by
  obtain ⟨result, run, outcome⟩ := construct P valid F nodes nonempty world
  have same : result = .Ok Q := Result.ok.inj (run.symm.trans success)
  subst result
  exact outcome

end Intuit.Frontier.Query

/-- info: 'Intuit.Frontier.Query.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Query.Valid

/-- info: 'Intuit.Frontier.Query.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Query.construct

/-- info: 'Intuit.Frontier.Query.valid_of_construction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Query.valid_of_construction
