import Minerva.Verification.Intuit.SymbolicForcing.Admission
import Minerva.Verification.Intuit.SymbolicForcing.Demands

/-! Preparation derives representation invariants from ordered native admission. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Prepare

open Aeneas Aeneas.Std Result WP intuit
open Representation

def Inputs (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) : Prop :=
  Admission.InputBounds program weights demands candidate limits ∧
    weights.val.length = program.atoms.val ∧ demands.val ≠ []

def Scanned (weights demands : Slice Std.Usize) (initial afterWeights : error.Budget)
    (modulus : Std.Usize) (afterDemands : error.Budget) : Prop :=
  Admission.WeightsOutcome weights initial (.Ok afterWeights) ∧
    Demands.Outcome demands afterWeights (.Ok (modulus, afterDemands))

def work (program : formula.Formula) (weights demands : Slice Std.Usize) : Nat :=
  weights.val.length + Demands.work demands demands.val.length + program.atoms.val

def Retained (layout : symbolic.check.Layout) (program : formula.Formula)
    (weights demands : Slice Std.Usize) (candidate : symbolic.SymbolicCandidate) : Prop :=
  layout.formula = program ∧ layout.weights = weights ∧ layout.demands = demands ∧
    layout.phase = candidate.phase

def LayoutFacts (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) (initial : error.Budget)
    (pair : symbolic.check.Layout × error.Budget) : Prop :=
  Retained pair.1 program weights demands candidate ∧ Prepared pair.1 ∧
    Inputs program weights demands candidate limits ∧ pair.1.cells.val ≤ limits.cells.val ∧
    pair.2.remaining.val + work program weights demands = initial.remaining.val

def tableFailure (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate) :
    Option symbolic.error.SymbolicRejection :=
  if layout.delta ≠ Slice.len candidate.minima then
    some (.Length .Minima layout.delta (Slice.len candidate.minima))
  else if layout.delta ≠ Slice.len candidate.parents then
    some (.Length .Parents layout.delta (Slice.len candidate.parents))
  else if layout.cells ≠ Slice.len candidate.cutoffs then
    some (.Length .Cutoffs layout.cells (Slice.len candidate.cutoffs))
  else none

theorem tableFailure_none_iff (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (associated : candidate.phase = layout.phase) :
    tableFailure layout candidate = none ↔ Tables layout candidate := by
  have shape : Tables layout candidate ↔ candidate.phase = layout.phase ∧
      candidate.minima.val.length = layout.delta.val ∧
      candidate.parents.val.length = layout.delta.val ∧
      candidate.cutoffs.val.length = layout.cells.val := by
    constructor
    · intro tables
      exact ⟨tables.phaseEq, tables.minimaLength, tables.parentsLength, tables.cutoffsLength⟩
    · rintro ⟨phase, minima, parents, cutoffs⟩
      exact ⟨phase, minima, parents, cutoffs⟩
  rw [shape]
  simp [tableFailure, associated]
  split_ifs <;> simp_all <;> omega

theorem tables (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (budget : error.Budget) :
    (do
      let minima ← symbolic.check.length .Minima layout.delta (Slice.len candidate.minima)
      let minimaFlow ← core.result.Result.Insts.CoreOpsTry.branch minima
      match minimaFlow with
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (symbolic.check.Layout × error.Budget) (core.convert.FromSame symbolic.error.SymbolicError) residual
      | core.ops.control_flow.ControlFlow.Continue _ => do
        let parents ← symbolic.check.length .Parents layout.delta (Slice.len candidate.parents)
        let parentsFlow ← core.result.Result.Insts.CoreOpsTry.branch parents
        match parentsFlow with
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (symbolic.check.Layout × error.Budget) (core.convert.FromSame symbolic.error.SymbolicError) residual
        | core.ops.control_flow.ControlFlow.Continue _ => do
          let cutoffs ← symbolic.check.length .Cutoffs layout.cells (Slice.len candidate.cutoffs)
          let cutoffsFlow ← core.result.Result.Insts.CoreOpsTry.branch cutoffs
          match cutoffsFlow with
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (symbolic.check.Layout × error.Budget) (core.convert.FromSame symbolic.error.SymbolicError) residual
          | core.ops.control_flow.ControlFlow.Continue _ => ok (.Ok (layout, budget))) =
      ok (match tableFailure layout candidate with
        | none => .Ok (layout, budget)
        | some rejection => .Err (.Rejected rejection)) := by
  simp only [Admission.length, tableFailure]
  split_ifs <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

inductive Failure (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) (initial : error.Budget) :
    symbolic.error.SymbolicError → Prop where
  | input (refusal : error.Refusal)
      (failed : Admission.inputFailure program weights demands candidate limits = some refusal) :
      Failure program weights demands candidate limits initial (.Refused refusal)
  | weightsLength (bounds : Admission.InputBounds program weights demands candidate limits)
      (unequal : program.atoms ≠ Slice.len weights) :
      Failure program weights demands candidate limits initial
        (.Rejected (.Length .Weights program.atoms (Slice.len weights)))
  | empty (bounds : Admission.InputBounds program weights demands candidate limits)
      (length : weights.val.length = program.atoms.val) (empty : demands.val = []) :
      Failure program weights demands candidate limits initial (.Rejected .EmptyMenu)
  | weights {failure : symbolic.error.SymbolicError}
      (inputs : Inputs program weights demands candidate limits)
      (outcome : Admission.WeightsOutcome weights initial (.Err failure)) :
      Failure program weights demands candidate limits initial failure
  | demands {failure : symbolic.error.SymbolicError}
      (inputs : Inputs program weights demands candidate limits) (afterWeights : error.Budget)
      (weightsPassed : Admission.WeightsOutcome weights initial (.Ok afterWeights))
      (outcome : Demands.Outcome demands afterWeights (.Err failure)) :
      Failure program weights demands candidate limits initial failure
  | masks {refusal : error.Refusal} (inputs : Inputs program weights demands candidate limits)
      (afterWeights : error.Budget) (modulus : Std.Usize) (afterDemands : error.Budget)
      (scanned : Scanned weights demands initial afterWeights modulus afterDemands)
      (outcome : Admission.MasksOutcome program.atoms limits.cells afterDemands (.Err refusal)) :
      Failure program weights demands candidate limits initial (.Refused refusal)
  | width {refusal : error.Refusal} (inputs : Inputs program weights demands candidate limits)
      (afterWeights : error.Budget) (modulus : Std.Usize) (afterDemands : error.Budget)
      (scanned : Scanned weights demands initial afterWeights modulus afterDemands)
      (delta masks : Std.Usize) (afterMasks : error.Budget)
      (deltaExact : delta.val = (demands.val.headD (0#usize)).val / modulus.val)
      (masksPassed : Admission.MasksOutcome program.atoms limits.cells afterDemands (.Ok (masks, afterMasks)))
      (outcome : Admission.ProductOutcome masks delta limits.cells (.Err refusal)) :
      Failure program weights demands candidate limits initial (.Refused refusal)
  | cells {refusal : error.Refusal} (inputs : Inputs program weights demands candidate limits)
      (afterWeights : error.Budget) (modulus : Std.Usize) (afterDemands : error.Budget)
      (scanned : Scanned weights demands initial afterWeights modulus afterDemands)
      (delta masks : Std.Usize) (afterMasks : error.Budget)
      (deltaExact : delta.val = (demands.val.headD (0#usize)).val / modulus.val)
      (masksPassed : Admission.MasksOutcome program.atoms limits.cells afterDemands (.Ok (masks, afterMasks)))
      (width : Std.Usize) (widthPassed : Admission.ProductOutcome masks delta limits.cells (.Ok width))
      (outcome : Admission.ProductOutcome (Slice.len program.nodes) width limits.cells (.Err refusal)) :
      Failure program weights demands candidate limits initial (.Refused refusal)
  | tables {rejection : symbolic.error.SymbolicRejection} (pair : symbolic.check.Layout × error.Budget)
      (layoutFacts : LayoutFacts program weights demands candidate limits initial pair)
      (failed : tableFailure pair.1 candidate = some rejection) :
      Failure program weights demands candidate limits initial (.Rejected rejection)

def Outcome (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) (initial : error.Budget)
    (result : core.result.Result (symbolic.check.Layout × error.Budget) symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok pair => LayoutFacts program weights demands candidate limits initial pair ∧ Tables pair.1 candidate
  | .Err failure => Failure program weights demands candidate limits initial failure

def layout (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (modulus delta masks cells : Std.Usize) :
    symbolic.check.Layout :=
  ⟨program, weights, demands, candidate.phase, modulus, delta, masks, cells⟩

theorem modulus_positive (demands : Slice Std.Usize) (nonempty : demands.val ≠ [])
    (positive : ∀ demand ∈ demands.val, 0 < demand.val) (modulus : Std.Usize)
    (modulusExact : modulus.val = (demands.val.map (fun demand => demand.val)).toFinset.gcd id) :
    0 < modulus.val ∧ 0 < (demands.val.headD (0#usize)).val / modulus.val := by
  cases values : demands.val with
  | nil => exact False.elim (nonempty values)
  | cons first tail =>
    have present : first ∈ demands.val := by simp [values]
    have firstPositive := positive first present
    have divides : modulus.val ∣ first.val := by
      rw [modulusExact]
      apply Finset.gcd_dvd
      simp [values]
    have modulusPositive : 0 < modulus.val := by
      by_contra absent
      have zero : modulus.val = 0 := by omega
      have firstZero : first.val = 0 := by simpa [zero] using divides
      omega
    refine ⟨modulusPositive, ?_⟩
    simp only [List.headD_cons]
    exact Nat.div_pos (Nat.le_of_dvd firstPositive divides) modulusPositive

theorem prepared_layout (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits)
    (initial afterWeights : error.Budget) (modulus : Std.Usize) (afterDemands : error.Budget)
    (delta masks : Std.Usize) (afterMasks : error.Budget) (width cells : Std.Usize)
    (valid : Intuit.Formula.Valid program.atoms.val program.nodes)
    (nonemptyCode : program.nodes.val.length ≠ 0)
    (inputs : Inputs program weights demands candidate limits)
    (scanned : Scanned weights demands initial afterWeights modulus afterDemands)
    (deltaExact : delta.val = (demands.val.headD (0#usize)).val / modulus.val)
    (masksPassed : Admission.MasksOutcome program.atoms limits.cells afterDemands (.Ok (masks, afterMasks)))
    (widthPassed : Admission.ProductOutcome masks delta limits.cells (.Ok width))
    (cellsPassed : Admission.ProductOutcome (Slice.len program.nodes) width limits.cells (.Ok cells)) :
    Prepared (layout program weights demands candidate modulus delta masks cells) := by
  rcases scanned with ⟨weightOutcome, demandOutcome⟩
  simp only [Admission.WeightsOutcome, Admission.WeightPrefix, Admission.weightSum,
    List.take_length] at weightOutcome
  simp only [Demands.Outcome] at demandOutcome
  obtain ⟨demandPositive, demandOrdered⟩ := Demands.prefix_properties demands demandOutcome.1
  have modulusExact : modulus.val = (demands.val.map (fun demand => demand.val)).toFinset.gcd id := by
    simpa only [Demands.modulus, List.take_length] using demandOutcome.2.1
  have modulusFacts := modulus_positive demands inputs.2.2 demandPositive modulus modulusExact
  have weightPositive : ∀ weight ∈ weights.val, 0 < weight.val := by
    intro weight member
    obtain ⟨index, bound, atIndex⟩ := List.mem_iff_getElem.mp member
    have positive := weightOutcome.1.1 ⟨index, bound⟩ bound
    simpa [List.getD, bound, atIndex] using positive
  refine ⟨valid, nonemptyCode, inputs.2.1, weightPositive, weightOutcome.1.2,
    inputs.2.2, demandPositive, demandOrdered, modulusExact, modulusFacts.1,
    deltaExact, ?_, masksPassed.1, ?_⟩
  · dsimp [layout]
    rw [deltaExact]
    exact modulusFacts.2
  · change cells.val = program.nodes.val.length * masks.val * delta.val
    simp only [Admission.ProductOutcome] at widthPassed cellsPassed
    rw [cellsPassed.1, widthPassed.1]
    simp only [Slice.len_val, Nat.mul_assoc]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
theorem check (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) (initial : error.Budget)
    (valid : Intuit.Formula.Valid program.atoms.val program.nodes)
    (nonemptyCode : program.nodes.val.length ≠ 0) :
    ∃ result, symbolic.check.prepare program weights demands candidate limits initial = ok result ∧
      Outcome program weights demands candidate limits initial result := by
  rw [symbolic.check.prepare, Admission.limits]
  cases inputFailure : Admission.inputFailure program weights demands candidate limits with
  | some refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    exact ⟨_, rfl, Failure.input refusal inputFailure⟩
  | none =>
    have inputBounds := (Admission.inputFailure_none_iff program weights demands candidate limits).mp inputFailure
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, formula.Formula.impl.atoms]
    rw [Admission.length]
    by_cases weightLength : program.atoms = Slice.len weights
    · simp only [if_pos weightLength, bind_tc_ok, core.slice.Slice.is_empty, Slice.length]
      have exactLength : weights.val.length = program.atoms.val := by scalar_tac
      by_cases empty : demands.val.length = 0
      · simp only [empty, decide_true, ite_true]
        exact ⟨_, rfl, Failure.empty inputBounds exactLength (List.length_eq_zero_iff.mp empty)⟩
      · simp only [empty, decide_false, Bool.false_eq_true, ite_false]
        have nonemptyDemands : demands.val ≠ [] := by
          intro nil
          apply empty
          rw [nil]
          rfl
        have inputs : Inputs program weights demands candidate limits :=
          ⟨inputBounds, exactLength, nonemptyDemands⟩
        obtain ⟨weightResult, weightRun, weightOutcome⟩ := Admission.weights weights initial
        rw [weightRun]
        simp only [bind_tc_ok]
        cases weightResult with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, Failure.weights inputs weightOutcome⟩
        | Ok afterWeights =>
          simp only [bind_tc_ok]
          obtain ⟨demandResult, demandRun, demandOutcome⟩ := Demands.check demands afterWeights
          rw [demandRun]
          simp only [bind_tc_ok]
          cases demandResult with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            exact ⟨_, rfl, Failure.demands inputs afterWeights weightOutcome demandOutcome⟩
          | Ok pair =>
            rcases pair with ⟨modulus, afterDemands⟩
            simp only [bind_tc_ok, Std.uncurry]
            have scanned : Scanned weights demands initial afterWeights modulus afterDemands :=
              ⟨weightOutcome, demandOutcome⟩
            obtain ⟨demandPositive, _, modulusExact, _⟩ := Demands.success demandRun
            have modulusFacts := modulus_positive demands nonemptyDemands demandPositive modulus modulusExact
            rw [Intuit.slice_index demands (0#usize) (0#usize) (by
              simpa using Nat.pos_of_ne_zero empty)]
            have zeroValue : (0#usize).val = 0 := by simp
            simp only [bind_tc_ok, zeroValue]
            obtain ⟨delta, deltaRun, deltaValue⟩ := spec_imp_exists
              (Std.Usize.div_spec (demands.val.getD 0 (0#usize)) (by omega : modulus.val ≠ 0))
            rw [deltaRun]
            simp only [bind_tc_ok]
            have headExact : demands.val.getD 0 (0#usize) = demands.val.headD (0#usize) := by
              cases demands.val <;> rfl
            have deltaExact : delta.val = (demands.val.headD (0#usize)).val / modulus.val := by
              simpa only [headExact] using deltaValue
            obtain ⟨maskResult, maskRun, maskOutcome⟩ := Admission.masks program.atoms limits.cells afterDemands
            rw [maskRun]
            simp only [bind_tc_ok]
            cases maskResult with
            | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
              exact ⟨_, rfl, Failure.masks inputs afterWeights modulus afterDemands scanned maskOutcome⟩
            | Ok pair =>
              rcases pair with ⟨masks, afterMasks⟩
              simp only [bind_tc_ok]
              obtain ⟨widthResult, widthRun, widthOutcome⟩ := Admission.product masks delta limits.cells
              rw [widthRun]
              simp only [bind_tc_ok]
              cases widthResult with
              | Err refusal =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
                exact ⟨_, rfl, Failure.width inputs afterWeights modulus afterDemands scanned
                  delta masks afterMasks deltaExact maskOutcome widthOutcome⟩
              | Ok width =>
                simp only [bind_tc_ok, formula.Formula.impl.nodes]
                obtain ⟨cellResult, cellRun, cellOutcome⟩ := Admission.product (Slice.len program.nodes) width limits.cells
                rw [cellRun]
                simp only [bind_tc_ok]
                cases cellResult with
                | Err refusal =>
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
                  exact ⟨_, rfl, Failure.cells inputs afterWeights modulus afterDemands scanned
                    delta masks afterMasks deltaExact maskOutcome width widthOutcome cellOutcome⟩
                | Ok cells =>
                  simp only [bind_tc_ok]
                  let retained := layout program weights demands candidate modulus delta masks cells
                  have prepared : Prepared retained := prepared_layout program weights demands candidate limits
                    initial afterWeights modulus afterDemands delta masks afterMasks width cells valid
                    nonemptyCode inputs scanned deltaExact maskOutcome widthOutcome cellOutcome
                  have facts : LayoutFacts program weights demands candidate limits initial (retained, afterMasks) := by
                    refine ⟨⟨rfl, rfl, rfl, rfl⟩, prepared, inputs, cellOutcome.2, ?_⟩
                    simp only [Admission.WeightsOutcome] at weightOutcome
                    simp only [Demands.Outcome] at demandOutcome
                    simp only [Admission.MasksOutcome] at maskOutcome
                    dsimp [work]
                    omega
                  rw [Admission.length]
                  by_cases minimaLength : delta = Slice.len candidate.minima
                  · simp only [if_pos minimaLength, bind_tc_ok]
                    have minimaExact : candidate.minima.val.length = delta.val := by
                      have equal := congrArg (fun value : Std.Usize => value.val) minimaLength
                      simpa only [Slice.len_val] using equal.symm
                    rw [Admission.length]
                    by_cases parentsLength : delta = Slice.len candidate.parents
                    · simp only [if_pos parentsLength, bind_tc_ok]
                      have parentsExact : candidate.parents.val.length = delta.val := by
                        have equal := congrArg (fun value : Std.Usize => value.val) parentsLength
                        simpa only [Slice.len_val] using equal.symm
                      rw [Admission.length]
                      by_cases cutoffsLength : cells = Slice.len candidate.cutoffs
                      · simp only [if_pos cutoffsLength, bind_tc_ok]
                        have cutoffsExact : candidate.cutoffs.val.length = cells.val := by
                          have equal := congrArg (fun value : Std.Usize => value.val) cutoffsLength
                          simpa only [Slice.len_val] using equal.symm
                        exact ⟨_, rfl, facts, ⟨rfl, minimaExact, parentsExact, cutoffsExact⟩⟩
                      · simp only [if_neg cutoffsLength, bind_tc_ok,
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                          core.convert.FromSame.from]
                        exact ⟨_, rfl, Failure.tables (retained, afterMasks) facts (by
                          simp only [tableFailure, retained, layout,
                            if_neg (not_ne_iff.mpr minimaLength), if_neg (not_ne_iff.mpr parentsLength),
                            if_pos cutoffsLength])⟩
                    · simp only [if_neg parentsLength, bind_tc_ok,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        core.convert.FromSame.from]
                      exact ⟨_, rfl, Failure.tables (retained, afterMasks) facts (by
                        simp only [tableFailure, retained, layout, if_neg (not_ne_iff.mpr minimaLength),
                          if_pos parentsLength])⟩
                  · simp only [if_neg minimaLength, bind_tc_ok,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                      core.convert.FromSame.from]
                    exact ⟨_, rfl, Failure.tables (retained, afterMasks) facts (by
                      simp only [tableFailure, retained, layout, if_pos minimaLength])⟩
    · simp only [if_neg weightLength, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, Failure.weightsLength inputBounds weightLength⟩

end Minerva.Verification.Intuit.SymbolicForcing.Prepare

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.Inputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.Inputs

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.Scanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.Scanned

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.Retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.Retained

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.LayoutFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.LayoutFacts

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.tableFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.tableFailure

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.tableFailure_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.tableFailure_none_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.tables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.tables

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.Failure

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.Outcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.layout' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.layout

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.modulus_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.modulus_positive

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.prepared_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.prepared_layout

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Prepare.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Prepare.check
