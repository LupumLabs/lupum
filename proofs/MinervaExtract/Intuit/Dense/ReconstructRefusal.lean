import Intuit.Dense.ReconstructAccess

/-! Refusals identify the first failed bound before storage or reconstruction work. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result intuit

def inputFailure (subject : frontier.FrontierQuery) (limits : error.Limits) : Option error.Refusal :=
  if Slice.len subject.observation.reachability.rows.prefixes > limits.worlds then some (.Budget .Worlds)
  else if subject.query.formula.atoms > limits.atoms then some (.Budget .Atoms)
  else if Slice.len subject.query.formula.nodes > limits.nodes then some (.Budget .Nodes)
  else if Slice.len subject.query.model.frame.access > limits.cells then some (.Budget .Cells)
  else if Slice.len subject.query.model.values > limits.cells then some (.Budget .Cells)
  else if Slice.len subject.observation.reachability.rows.entries > limits.cells then some (.Budget .Cells)
  else if Slice.len subject.query.formula.nodes > limits.cells then some (.Budget .Cells)
  else none

set_option maxHeartbeats 800000 in
theorem preflight_first (subject : frontier.FrontierQuery) (limits : error.Limits) :
    dense.preflight subject limits = ok (match inputFailure subject limits with
      | some refusal => .Err refusal
      | none => .Ok ()) := by
  simp only [dense.preflight, inputFailure,
    frontier.FrontierQuery.impl.query, query.Query.impl.model,
    query.Query.impl.formula, frontier.FrontierQuery.impl.observation,
    presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
    rows.Rows.worlds, formula.Formula.impl.atoms, formula.Formula.impl.nodes,
    model.Model.impl.frame, frame.Frame.accessibility,
    model.Model.valuation, rows.Rows.impl.entries, bind_tc_ok, error.bound]
  split_ifs <;> simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

def firstFailure (selected : dense.access.DenseAssignment) (scratch : Slice Bool)
    (limits : error.Limits) : Option error.Refusal :=
  match inputFailure selected.layout.subject limits with
  | some refusal => some refusal
  | none =>
    if required selected > limits.cells then some (.Budget .Cells)
    else if Slice.len scratch < required selected then some (.Storage (required selected) (Slice.len scratch))
    else if limits.work.val < work selected then some workRefusal
    else none

theorem refused (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (limits : error.Limits) (refusal : error.Refusal)
    (failed : intuit_dense_reconstruct_extraction_root selected scratch limits = ok (.Err refusal, after)) :
    firstFailure selected scratch limits = some refusal := by
  rw [extraction_root] at failed
  simp only [dense.reconstruct.DenseAssignment.reconstruct, dense.access.DenseAssignment.impl.layout,
    dense.DenseLayout.impl.subject, bind_tc_ok, preflight_first] at failed
  cases input : inputFailure selected.layout.subject limits with
  | some cause =>
    simp only [input, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at failed
    cases failed
    simp only [firstFailure, input]
  | none =>
    simp only [input, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      frontier.FrontierQuery.impl.query, query.Query.required_cells, error.bound] at failed
    by_cases cells : required selected > limits.cells
    · simp only [cells, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at failed
      cases failed
      simp only [firstFailure, input, cells, ite_true]
    · simp only [cells, ite_false, bind_tc_ok] at failed
      obtain ⟨⟨result, updated⟩, actual, _, outcome⟩ := budget_run selected valid checked scratch ⟨limits.work⟩
      rw [actual] at failed
      cases result with
      | Ok pair =>
        rcases pair with ⟨rows, rest⟩
        simp only [bind_tc_ok] at failed
        cases failed
      | Err cause =>
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from] at failed
        cases failed
        simp only [firstFailure, input, cells, ite_false]
        rcases outcome with storage | insufficient
        · have short : Slice.len scratch < required selected := storage.1
          simp only [short, ite_true, storage.2.2]
        · have fits : ¬Slice.len scratch < required selected := by exact not_lt_of_ge insufficient.1
          simp only [fits, ite_false, insufficient.2.1, ite_true, insufficient.2.2]

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.inputFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.inputFailure

/-- info: 'Intuit.Dense.Reconstruct.preflight_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.preflight_first

/-- info: 'Intuit.Dense.Reconstruct.firstFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.firstFailure

/-- info: 'Intuit.Dense.Reconstruct.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.refused
