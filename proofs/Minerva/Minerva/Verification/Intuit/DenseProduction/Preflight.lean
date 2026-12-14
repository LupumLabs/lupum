import Intuit.Dense.ReconstructRefusal

/-! Exact ordered preflight for the captured native dense case producer.

The successful boundary exposes the original generated scan and finish block.
It neither assumes scan termination nor replaces checked machine subtraction.
-/

namespace Minerva.Verification.Intuit.DenseProduction.Preflight

open Aeneas Aeneas.Std Result intuit

/-- The seven input bounds checked by `dense.preflight`, with machine comparisons. -/
def InputBounds (subject : frontier.FrontierQuery) (limits : error.Limits) : Prop :=
  Slice.len subject.observation.reachability.rows.prefixes ≤ limits.worlds ∧
  subject.query.formula.atoms ≤ limits.atoms ∧
  Slice.len subject.query.formula.nodes ≤ limits.nodes ∧
  Slice.len subject.query.model.frame.access ≤ limits.cells ∧
  Slice.len subject.query.model.values ≤ limits.cells ∧
  Slice.len subject.observation.reachability.rows.entries ≤ limits.cells ∧
  Slice.len subject.query.formula.nodes ≤ limits.cells

/-- All input, layout and storage checks pass; no work allowance is consumed here. -/
def Ready (self : dense.saturation.DenseSaturation)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) : Prop :=
  InputBounds self.layout.subject limits ∧
  self.layout.signatures ≤ limits.cells ∧
  self.layout.cases ≤ limits.cells ∧
  self.layout.subject.query.cells ≤ limits.cells ∧
  self.layout.cases ≤ Slice.len reasons ∧
  self.layout.subject.query.cells ≤ Slice.len reconstruction ∧
  Slice.len self.layout.subject.query.formula.nodes ≤ Slice.len scratch

/-- The first refusal in the generated input, cell and storage check order. -/
def firstFailure (self : dense.saturation.DenseSaturation)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) : Option error.Refusal :=
  match Intuit.Dense.Reconstruct.inputFailure self.layout.subject limits with
  | some refusal => some refusal
  | none =>
    if self.layout.signatures > limits.cells then some (.Budget .Cells)
    else if self.layout.cases > limits.cells then some (.Budget .Cells)
    else if self.layout.subject.query.cells > limits.cells then some (.Budget .Cells)
    else if Slice.len reasons < self.layout.cases then
      some (.Storage self.layout.cases (Slice.len reasons))
    else if Slice.len reconstruction < self.layout.subject.query.cells then
      some (.Storage self.layout.subject.query.cells (Slice.len reconstruction))
    else if Slice.len scratch < Slice.len self.layout.subject.query.formula.nodes then
      some (.Storage (Slice.len self.layout.subject.query.formula.nodes) (Slice.len scratch))
    else none

/-- A proof decomposition of the generated continuation after the last storage check. -/
def scanFinish (self : dense.saturation.DenseSaturation)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits) :
    Result ((core.result.Result dense.production.DenseCaseOutcome error.Refusal) ×
      Slice dense.certificate.DenseReason × Slice Bool × Slice Bool) := do
  let (r, reasons1, reconstruction1, scratch1) ←
    dense.production.scan self.layout self.exclusions claim reasons reconstruction scratch
      { remaining := limits.work }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (covered, budget) := val
    let work ← limits.work - budget.remaining
    let assignment ← dense.access.DenseLayout.assignment self.layout covered
    match assignment with
    | none =>
      let retained ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice dense.certificate.DenseReason)
        reasons1 { «end» := self.layout.cases }
      ok (.Ok (.Covered { saturation := self, reasons := retained, claim, work }),
        reasons1, reconstruction1, scratch1)
    | some selected =>
      ok (.Ok (.Counterassignment
        { saturation := self, assignment := selected, claim, work }),
        reasons1, reconstruction1, scratch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let refused ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dense.production.DenseCaseOutcome (core.convert.FromSame error.Refusal) residual
    ok (refused, reasons1, reconstruction1, scratch1)

theorem inputFailure_none_iff (subject : frontier.FrontierQuery) (limits : error.Limits) :
    Intuit.Dense.Reconstruct.inputFailure subject limits = none ↔ InputBounds subject limits := by
  simp [Intuit.Dense.Reconstruct.inputFailure, InputBounds]
  split_ifs <;> simp_all

/-- The concrete input bounds characterize the actual generated preflight success. -/
theorem preflight_ok_iff (subject : frontier.FrontierQuery) (limits : error.Limits) :
    dense.preflight subject limits = ok (.Ok ()) ↔ InputBounds subject limits := by
  rw [Intuit.Dense.Reconstruct.preflight_first]
  cases input : Intuit.Dense.Reconstruct.inputFailure subject limits with
  | some refusal =>
    have bounds : ¬InputBounds subject limits := by
      rw [← inputFailure_none_iff, input]
      simp
    simp [bounds]
  | none =>
    have bounds := (inputFailure_none_iff subject limits).mp input
    simp [bounds]

theorem firstFailure_none_iff (self : dense.saturation.DenseSaturation)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) :
    firstFailure self reasons reconstruction scratch limits = none ↔
      Ready self reasons reconstruction scratch limits := by
  unfold firstFailure Ready
  cases input : Intuit.Dense.Reconstruct.inputFailure self.layout.subject limits with
  | some refusal =>
    have bounds : ¬InputBounds self.layout.subject limits := by
      rw [← inputFailure_none_iff, input]
      simp
    simp [bounds]
  | none =>
    have bounds := (inputFailure_none_iff self.layout.subject limits).mp input
    simp [bounds]
    split_ifs <;> simp_all

/-- An input refusal takes priority over every later cell and storage condition. -/
theorem firstFailure_input (self : dense.saturation.DenseSaturation)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) (refusal : error.Refusal)
    (failed : Intuit.Dense.Reconstruct.inputFailure self.layout.subject limits = some refusal) :
    firstFailure self reasons reconstruction scratch limits = some refusal := by
  simp only [firstFailure, failed]

/-- Work is deliberately outside preflight; changing it cannot alter the first refusal. -/
theorem firstFailure_work_irrelevant (self : dense.saturation.DenseSaturation)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) (work : Std.Usize) :
    firstFailure self reasons reconstruction scratch { limits with work := work } =
      firstFailure self reasons reconstruction scratch limits := rfl

theorem ready_work_irrelevant (self : dense.saturation.DenseSaturation)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) (work : Std.Usize) :
    Ready self reasons reconstruction scratch { limits with work := work } ↔
      Ready self reasons reconstruction scratch limits := Iff.rfl

set_option maxHeartbeats 800000 in
/-- The actual extraction root is precisely the refusal or the unchanged continuation. -/
theorem root_equation (self : dense.saturation.DenseSaturation)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits) :
    intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits =
      match firstFailure self reasons reconstruction scratch limits with
      | some refusal => ok (.Err refusal, reasons, reconstruction, scratch)
      | none => scanFinish self claim reasons reconstruction scratch limits := by
  simp only [intuit_dense_produce_cases_extraction_root,
    dense.production.DenseSaturation.produce_cases,
    dense.saturation.DenseSaturation.impl.layout, dense.DenseLayout.impl.subject,
    Intuit.Dense.Reconstruct.preflight_first, bind_tc_ok]
  cases input : Intuit.Dense.Reconstruct.inputFailure self.layout.subject limits with
  | some refusal =>
    simp only [firstFailure, input, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | none =>
    simp only [firstFailure, input, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      dense.DenseLayout.impl.signatures, dense.DenseLayout.impl.cases,
      frontier.FrontierQuery.impl.query, query.Query.required_cells, query.Query.impl.formula,
      formula.Formula.impl.nodes, error.bound, dense.production.capacity]
    split_ifs <;> simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, dense.saturation.DenseSaturation.impl.exclusions, scanFinish]
    rfl

/-- A preflight refusal returns all three original buffers, independently of work. -/
theorem root_refusal (self : dense.saturation.DenseSaturation)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits) (refusal : error.Refusal)
    (failed : firstFailure self reasons reconstruction scratch limits = some refusal) :
    intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits =
      ok (.Err refusal, reasons, reconstruction, scratch) := by
  rw [root_equation, failed]

/-- Passing exactly the preflight bounds exposes the original scan and checked finish. -/
theorem ready_prefix (self : dense.saturation.DenseSaturation)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits)
    (ready : Ready self reasons reconstruction scratch limits) :
    intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits =
      scanFinish self claim reasons reconstruction scratch limits := by
  rw [root_equation, (firstFailure_none_iff self reasons reconstruction scratch limits).mpr ready]

end Minerva.Verification.Intuit.DenseProduction.Preflight

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.InputBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.InputBounds

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.Ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.Ready

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.scanFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.scanFinish

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.inputFailure_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.inputFailure_none_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.preflight_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.preflight_ok_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure_none_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure_input

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure_work_irrelevant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.firstFailure_work_irrelevant

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.ready_work_irrelevant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.ready_work_irrelevant

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.root_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.root_equation

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.root_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.root_refusal

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Preflight.ready_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Preflight.ready_prefix
