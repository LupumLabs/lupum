import Intuit.Dense.SaturationProduce
import Intuit.Dense.ReconstructRefusal

/-! The first failed input or storage bound returns before either mutable buffer changes. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open Exclusions

def firstFailure (layout : dense.DenseLayout) (storage : Admission.Exclusions) (scratch : Slice Bool)
    (limits : error.Limits) : Option error.Refusal :=
  match Reconstruct.inputFailure layout.subject limits with
  | some refusal => some refusal
  | none =>
    if layout.signatures > limits.cells then some (.Budget .Cells)
    else if Slice.len storage < layout.signatures then some (.Storage layout.signatures (Slice.len storage))
    else if Slice.len scratch < Slice.len layout.subject.query.formula.nodes then
      some (.Storage (Slice.len layout.subject.query.formula.nodes) (Slice.len scratch))
    else none

theorem first_ready (layout : dense.DenseLayout) (storage : Admission.Exclusions) (scratch : Slice Bool)
    (limits : error.Limits) (absent : firstFailure layout storage scratch limits = none) :
    InputsReady layout.subject limits ∧ layout.signatures.val ≤ limits.cells.val ∧
      layout.signatures.val ≤ storage.val.length ∧ layout.subject.query.formula.nodes.val.length ≤ scratch.val.length := by
  have inputs : Reconstruct.inputFailure layout.subject limits = none := by
    cases found : Reconstruct.inputFailure layout.subject limits with
    | none => rfl
    | some refusal => simp only [firstFailure, found] at absent; cases absent
  obtain ⟨result, actual, ready⟩ := preflight layout.subject limits
  rw [Reconstruct.preflight_first, inputs] at actual
  cases actual
  simp only [firstFailure, inputs] at absent
  split_ifs at absent with large short scratchShort
  exact ⟨ready, le_of_not_gt large, le_of_not_gt short, le_of_not_gt scratchShort⟩

theorem refuse_first (layout : dense.DenseLayout) (storage : Admission.Exclusions) (scratch : Slice Bool)
    (limits : error.Limits) (refusal : error.Refusal) (failed : firstFailure layout storage scratch limits = some refusal) :
    intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Err refusal, storage, scratch) := by
  simp only [intuit_dense_saturate_extraction_root, dense.saturation.DenseLayout.saturate,
    dense.DenseLayout.impl.subject, Reconstruct.preflight_first, bind_tc_ok]
  cases inputs : Reconstruct.inputFailure layout.subject limits with
  | some inputRefusal =>
    simp only [firstFailure, inputs] at failed
    cases failed
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | none =>
    simp only [firstFailure, inputs] at failed
    split_ifs at failed with large short scratchShort <;> cases failed
    all_goals simp_all only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      dense.DenseLayout.impl.signatures, error.bound, dense.saturation.capacity,
      frontier.FrontierQuery.impl.query, query.Query.impl.formula, formula.Formula.impl.nodes,
      ite_true, ite_false, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

theorem producer_run {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, intuit_dense_saturate_extraction_root layout storage scratch limits = ok pair ∧
      match firstFailure layout storage scratch limits with
      | some refusal => pair = (.Err refusal, storage, scratch)
      | none => Production basis storage scratch limits pair := by
  cases failed : firstFailure layout storage scratch limits with
  | some refusal => exact ⟨_, refuse_first layout storage scratch limits refusal failed, rfl⟩
  | none =>
    obtain ⟨ready, cells, capacity, scratchCapacity⟩ := first_ready layout storage scratch limits failed
    exact produce_ready basis storage scratch limits ready cells capacity scratchCapacity

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.first_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.first_ready

/-- info: 'Intuit.Dense.Saturation.refuse_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.refuse_first

/-- info: 'Intuit.Dense.Saturation.producer_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.producer_run
