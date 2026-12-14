import Minerva.Verification.Intuit.SymbolicForcing.Contract

/-! Actual constructor/query controls retain the native singleton-four fixture. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.ContractExamples

open Aeneas Aeneas.Std Result intuit

private def nodes : Slice formula.Node :=
  ⟨[.Atom 0#usize, .Bottom, .Imp 0#usize 1#usize], by simp; scalar_tac⟩
private def weights : Slice Std.Usize := ⟨[1#usize], by simp; scalar_tac⟩
private def demands : Slice Std.Usize := ⟨[4#usize], by simp; scalar_tac⟩
private def candidate : symbolic.SymbolicCandidate where
  phase := ⟨1#usize, 3#usize⟩
  minima := ⟨[0#usize], by simp; scalar_tac⟩
  parents := ⟨[none], by simp; scalar_tac⟩
  cutoffs := ⟨[.Finite 0#usize, .Infinity, .Finite 0#usize, .Finite 0#usize,
    .Finite 0#usize, .Finite 0#usize], by simp; scalar_tac⟩
private def layout : symbolic.check.Layout where
  formula := ⟨1#usize, nodes⟩
  weights := weights
  demands := demands
  phase := candidate.phase
  modulus := 4#usize
  delta := 1#usize
  masks := 2#usize
  cells := 6#usize
private def limits : error.Limits where
  worlds := 1#usize
  atoms := 1#usize
  nodes := 3#usize
  cells := 6#usize
  work := 43#usize
private def artifact : symbolic.SymbolicArtifact := ⟨layout, candidate, 43#usize⟩

private theorem prepared : Representation.Prepared layout := by
  constructor
  · intro index
    have bound : index.val < 3 := index.isLt
    have choices : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
    rcases choices with zero | one | two <;>
      simp [Intuit.Formula.NodeValid, layout, nodes, *]
  all_goals simp [layout, nodes, weights, demands, candidate, Representation.demandValues] <;> scalar_tac

private theorem tables : Representation.Tables layout candidate := by constructor <;> rfl

private theorem checks : Contract.Checks layout candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro mask inside
    have choices : mask.val = 0 ∨ mask.val = 1 := by have bound : mask.val < 2 := inside; omega
    rcases choices with clear | full <;>
      simp [Phase.sameLevel, Phase.weightPrefix, layout, weights, candidate, *]
  · refine ⟨by decide, rfl, ?_, ?_, ?_⟩
    · intro residue inside
      have zero : residue = 0 := by have bound : residue < 1 := inside; omega
      simp [Neutral.value, candidate, layout, zero]
    · intro residue inside nonzero
      have bound : residue < 1 := inside
      omega
    · intro residue inside demand demandBound
      have zero : residue = 0 := by have bound : residue < 1 := inside; omega
      have first : demand = 0 := by have bound : demand < 1 := demandBound; omega
      simp [Neutral.EdgeGood, Neutral.available, Neutral.value, Neutral.normalized, Neutral.edgeTarget,
        layout, candidate, demands, zero, first]
      scalar_tac
  · intro position inside
    have choices : position = 0 ∨ position = 1 ∨ position = 2 ∨ position = 3 ∨ position = 4 ∨ position = 5 := by
      have bound : position < 6 := inside
      omega
    rcases choices with zero | one | two | three | four | five <;>
      simp [Rows.PayloadValid, layout, candidate, *]
  · intro node inside mask maskBound residue residueBound
    have residueZero : residue = 0 := by have bound : residue < 1 := residueBound; omega
    have maskChoices : mask.val = 0 ∨ mask.val = 1 := by have bound : mask.val < 2 := maskBound; omega
    have nodeChoices : node = 0 ∨ node = 1 ∨ node = 2 := by have bound : node < 3 := inside; omega
    rcases nodeChoices with zero | one | two <;> rcases maskChoices with clear | full <;>
      simp [Rows.CellGood, Rows.equationSafe, Rows.equationValue, layout, candidate, nodes, weights,
        Representation.cutoff, Phase.weightPrefix, Predecessors.neutralPrefix, Predecessors.neutralCandidate,
        Predecessors.seedLift, Predecessors.acquisitionPrefix, Predecessors.acquisitionCandidate,
        Predecessors.acquisitionCost, Predecessors.shifted, Predecessors.Fits, Arithmetic.decodeCutoff,
        WithTop.recTopCoe, *]

private theorem work43 : Contract.work layout.formula weights demands layout = 43 := by
  change Contract.work layout.formula layout.weights layout.demands layout = 43
  rw [Contract.work_eq_closed _ _ _ candidate layout prepared ⟨rfl, rfl, rfl, rfl⟩]
  have count : Gcd.steps 0 4 = 1 := by
    rw [Gcd.steps_succ 0 4 (by decide)]
    simp [Gcd.steps_zero]
  simp [Contract.closedWork, Contract.gcdWork, Contract.implications, Contract.implicationBit,
    layout, nodes, weights, demands, Demands.modulus, Demands.value, count, Finset.sum_range_succ]

private theorem ready : Contract.Ready layout.formula weights demands candidate limits := by
  refine ⟨layout, prepared, tables, ⟨rfl, rfl, rfl, rfl⟩, ?_, by decide, checks, ?_⟩
  · simp [Prepare.Inputs, Admission.InputBounds, layout, nodes, weights, demands, candidate, limits]
  · rw [work43]
    decide

private theorem formulaRun : formula.Formula.new 1#usize nodes limits = ok (.Ok layout.formula) := by
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  refine ⟨rfl, by decide, by decide, by decide, prepared.formulaValid, by decide⟩

private theorem constructorRun : intuit_symbolic_check_extraction_root layout.formula weights demands candidate limits =
    ok (.Ok artifact) := by
  obtain ⟨actual, run⟩ := (Contract.success_iff _ _ _ _ _ prepared.formulaValid prepared.codeNonempty).mpr ready
  have passed := Contract.success _ _ _ _ _ prepared.formulaValid prepared.codeNonempty actual run
  rcases passed with ⟨evidenceEq, actualPrepared, _, retained, _, _, _, _, exactWork, _⟩
  have layoutEq : actual.layout = layout := Readiness.layout_unique _ _ actualPrepared prepared
    retained.1 retained.2.1 retained.2.2.1 retained.2.2.2
  have workEq : actual.work = 43#usize := UScalar.eq_of_val_eq (by rw [exactWork, layoutEq, work43]; rfl)
  have equal : actual = artifact := by
    cases actual
    dsimp only at layoutEq evidenceEq workEq
    cases layoutEq
    cases evidenceEq
    cases workEq
    rfl
  simpa only [equal] using run

theorem native_singleton_work43 :
    formula.Formula.new 1#usize nodes limits = ok (.Ok layout.formula) ∧
      intuit_symbolic_check_extraction_root layout.formula weights demands candidate limits = ok (.Ok artifact) ∧
      artifact.work.val = 43 := ⟨formulaRun, constructorRun, rfl⟩

theorem native_query_true :
    intuit_symbolic_check_extraction_root layout.formula weights demands candidate limits = ok (.Ok artifact) ∧
      ∃ answer, intuit_symbolic_query_extraction_root artifact 0#usize 1#usize 0#usize limits = ok (.Ok answer) ∧
        answer.forced = true ∧ answer.work.val = 2 ∧ answer.artifact = artifact := by
  refine ⟨constructorRun, ?_⟩
  obtain ⟨answer, run⟩ := (Query.success_iff artifact prepared tables 0#usize 1#usize 0#usize limits).mpr
    ⟨by simp [Query.admitted, Admission.InputBounds, artifact, layout, nodes, weights, demands, candidate, limits],
      by simp [Query.coordinates, artifact, layout, nodes],
      by simp [Query.InPhase, Query.phaseValue, Phase.weightPrefix, artifact, layout, weights, candidate], by decide⟩
  rcases Query.success artifact prepared tables _ _ _ limits answer run with ⟨_, _, _, identity, _, _, _, forced, work, _⟩
  exact ⟨answer, run, forced.trans (by decide), work, identity⟩

theorem native_query_false :
    intuit_symbolic_check_extraction_root layout.formula weights demands candidate limits = ok (.Ok artifact) ∧
      ∃ answer, intuit_symbolic_query_extraction_root artifact 0#usize 0#usize 1#usize limits = ok (.Ok answer) ∧
        answer.forced = false ∧ answer.work.val = 2 ∧ answer.artifact = artifact := by
  refine ⟨constructorRun, ?_⟩
  obtain ⟨answer, run⟩ := (Query.success_iff artifact prepared tables 0#usize 0#usize 1#usize limits).mpr
    ⟨by simp [Query.admitted, Admission.InputBounds, artifact, layout, nodes, weights, demands, candidate, limits],
      by simp [Query.coordinates, artifact, layout, nodes],
      by simp [Query.InPhase, Query.phaseValue, Phase.weightPrefix, artifact, layout, weights, candidate], by decide⟩
  rcases Query.success artifact prepared tables _ _ _ limits answer run with ⟨_, _, _, identity, _, _, _, forced, work, _⟩
  exact ⟨answer, run, forced.trans (by decide), work, identity⟩

private def badCandidate : symbolic.SymbolicCandidate := { candidate with phase := ⟨3#usize, 3#usize⟩ }
private def badLayout : symbolic.check.Layout := { layout with phase := badCandidate.phase }
private def shortLimits : error.Limits := { limits with work := 0#usize }

private theorem badPrepared : Representation.Prepared badLayout :=
  ⟨prepared.formulaValid, prepared.codeNonempty, prepared.weightsLength, prepared.weightsPositive,
    prepared.weightsFit, prepared.demandsNonempty, prepared.demandsPositive, prepared.demandsIncreasing,
    prepared.modulusEq, prepared.modulusPositive, prepared.deltaEq, prepared.deltaPositive,
    prepared.masksEq, prepared.cellsEq⟩

private theorem badTables : Representation.Tables badLayout badCandidate := by constructor <;> rfl

theorem constructor_phase_rejected :
    formula.Formula.new 1#usize nodes limits = ok (.Ok layout.formula) ∧
      intuit_symbolic_check_extraction_root layout.formula weights demands badCandidate limits =
        ok (.Err (.Rejected (.PhaseInterval 3#usize 3#usize 4#usize))) := by
  refine ⟨formulaRun, ?_⟩
  obtain ⟨remaining, preparation, _⟩ := Readiness.prepare badLayout badPrepared badCandidate badTables limits
    (by simp [Prepare.Inputs, Admission.InputBounds, badLayout, badCandidate, layout, nodes, weights, demands, candidate, limits])
    rfl (by decide) ⟨limits.work⟩ (by
      have exactWork := work43
      unfold Contract.work at exactWork
      change Prepare.work layout.formula weights demands ≤ 43
      omega)
  have phaseFailure : symbolic.check.phase badLayout remaining =
      ok (.Err (.Rejected (.PhaseInterval 3#usize 3#usize 4#usize))) := by rfl
  change intuit_symbolic_check_extraction_root badLayout.formula badLayout.weights badLayout.demands badCandidate limits = _
  rw [intuit_symbolic_check_extraction_root, symbolic.Formula.check_symbolic, preparation]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry]
  rw [phaseFailure]
  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

private theorem zeroWeightWork : symbolic.check.weights weights ⟨0#usize⟩ =
    ok (.Err (.Refused Intuit.workRefusal)) := by
  obtain ⟨result, run, outcome⟩ := Admission.weights weights ⟨0#usize⟩
  cases result with
  | Ok remaining =>
    have account := outcome.2
    have short : (0#usize).val < weights.val.length := by decide
    dsimp only at account
    omega
  | Err failure =>
    cases failure with
    | Refused refusal =>
      cases refusal with
      | Budget kind =>
        cases kind <;> simp only [Admission.WeightsOutcome] at outcome
        exact run
      | Storage => exact False.elim outcome
      | Overflow =>
        rcases outcome with ⟨index, _, _, _, bound⟩
        dsimp only at bound
        have zero : (0#usize).val = 0 := rfl
        omega
    | Rejected rejection =>
      cases rejection <;> simp only [Admission.WeightsOutcome] at outcome
      rcases outcome with ⟨_, _, _, bound⟩
      have zero : (0#usize).val = 0 := rfl
      omega

theorem constructor_work_refused :
    formula.Formula.new 1#usize nodes limits = ok (.Ok layout.formula) ∧
      intuit_symbolic_check_extraction_root layout.formula weights demands candidate shortLimits =
        ok (.Err (.Refused Intuit.workRefusal)) := by
  refine ⟨formulaRun, ?_⟩
  have noInputFailure : Admission.inputFailure layout.formula weights demands candidate shortLimits = none := by decide
  have lengthEq : layout.formula.atoms = Slice.len weights := by rfl
  have nonempty : demands.val.length ≠ 0 := by decide
  rw [intuit_symbolic_check_extraction_root, symbolic.Formula.check_symbolic, symbolic.check.prepare, Admission.limits]
  simp only [noInputFailure, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, formula.Formula.impl.atoms]
  rw [Admission.length]
  simp only [if_pos lengthEq, bind_tc_ok, core.slice.Slice.is_empty, Slice.length,
    nonempty, decide_false, Bool.false_eq_true, ite_false]
  rw [show shortLimits.work = 0#usize from rfl, zeroWeightWork]
  simp only [bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

end Minerva.Verification.Intuit.SymbolicForcing.ContractExamples

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.native_singleton_work43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.native_singleton_work43

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.native_query_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.native_query_true

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.native_query_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.native_query_false

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.constructor_phase_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.constructor_phase_rejected

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.constructor_work_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.ContractExamples.constructor_work_refused
