import Minerva.Verification.Intuit.SymbolicForcing.Access
import Minerva.Verification.Intuit.SymbolicForcing.Admission
import Minerva.Verification.Intuit.SymbolicForcing.Phase

/-! Query outcomes preserve retained identity, ordered admission and exact lookup meaning. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Query

open Aeneas Aeneas.Std Result WP intuit
open Representation Minerva.Intuit.SymbolicForcing

def phaseValue (artifact : symbolic.SymbolicArtifact) (mask credit : Std.Usize) : Nat :=
  (credit.val + Phase.weightPrefix artifact.layout.weights mask artifact.layout.weights.val.length) %
    artifact.layout.modulus.val

def InPhase (artifact : symbolic.SymbolicArtifact) (mask credit : Std.Usize) : Prop :=
  artifact.layout.phase.lo.val ≤ phaseValue artifact mask credit ∧
    phaseValue artifact mask credit < artifact.layout.phase.hi.val

def admitted (artifact : symbolic.SymbolicArtifact) (limits : error.Limits) : Prop :=
  Admission.InputBounds artifact.layout.formula artifact.layout.weights artifact.layout.demands
    artifact.evidence limits ∧ artifact.layout.cells.val ≤ limits.cells.val

def coordinates (artifact : symbolic.SymbolicArtifact) (node mask : Std.Usize) : Prop :=
  node.val < artifact.layout.formula.nodes.val.length ∧ mask.val < artifact.layout.masks.val

def forcedValue (artifact : symbolic.SymbolicArtifact) (node mask credit : Std.Usize) : Bool :=
  decide (finiteCut (credit.val / artifact.layout.modulus.val) <
    Arithmetic.decodeCutoff (cutoff artifact.layout artifact.evidence node.val mask.val
      (credit.val / artifact.layout.modulus.val % artifact.layout.delta.val)))

theorem inPhase_iff_scope (artifact : symbolic.SymbolicArtifact) (prepared : Prepared artifact.layout)
    (mask credit : Std.Usize) (maskBound : mask.val < artifact.layout.masks.val) :
    InPhase artifact mask credit ↔
      (Representation.phase artifact.layout).InScope (cost prepared) (menu prepared)
        (Encoding.decodeMask ⟨mask.val, by rw [← prepared.masksEq]; exact maskBound⟩) credit.val := by
  simp only [InPhase, phaseValue, Minerva.Intuit.SymbolicForcing.Phase.InScope,
    Minerva.Intuit.SymbolicForcing.phase, Minerva.Intuit.WeightedObserver.Principal.potential,
    Representation.phase, Phase.weightPrefix_cost prepared mask maskBound, ← modulus_eq prepared]

theorem forcedValue_eq (artifact : symbolic.SymbolicArtifact) (prepared : Prepared artifact.layout)
    (tables : Tables artifact.layout artifact.evidence) (node mask credit : Std.Usize)
    (nodeBound : node.val < artifact.layout.formula.nodes.val.length)
    (maskBound : mask.val < artifact.layout.masks.val) :
    forcedValue artifact node mask credit =
      (Representation.artifact prepared tables).query (cost prepared) (menu prepared)
        (menu_nonempty prepared) ⟨node.val, nodeBound⟩
        (Encoding.decodeMask ⟨mask.val, by rw [← prepared.masksEq]; exact maskBound⟩) credit.val := by
  simp only [Artifact.query, Representation.artifact, Representation.row, Encoding.encode_decode,
    residue_val, ← modulus_eq prepared, ← delta_eq prepared, forcedValue]

def Outcome (artifact : symbolic.SymbolicArtifact) (node mask credit : Std.Usize)
    (limits : error.Limits)
    (result : core.result.Result symbolic.query.SymbolicAnswer symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok answer => admitted artifact limits ∧ coordinates artifact node mask ∧
      InPhase artifact mask credit ∧ answer.artifact = artifact ∧ answer.node = node ∧
      answer.mask = mask ∧ answer.credit = credit ∧ answer.forced = forcedValue artifact node mask credit ∧
      answer.work.val = artifact.layout.weights.val.length + 1 ∧
      artifact.layout.weights.val.length + 1 ≤ limits.work.val
  | .Err (.Refused refusal) =>
      Admission.inputFailure artifact.layout.formula artifact.layout.weights artifact.layout.demands
          artifact.evidence limits = some refusal ∨
        Admission.InputBounds artifact.layout.formula artifact.layout.weights artifact.layout.demands
          artifact.evidence limits ∧
          ((refusal = .Budget .Cells ∧ limits.cells.val < artifact.layout.cells.val) ∨
            admitted artifact limits ∧ coordinates artifact node mask ∧ refusal = .Budget .Work ∧
              (limits.work.val < artifact.layout.weights.val.length ∨
                InPhase artifact mask credit ∧ limits.work.val = artifact.layout.weights.val.length))
  | .Err (.Rejected (.Node rejected)) => admitted artifact limits ∧ rejected = node ∧
      artifact.layout.formula.nodes.val.length ≤ node.val
  | .Err (.Rejected (.Mask rejected)) => admitted artifact limits ∧ rejected = mask ∧
      node.val < artifact.layout.formula.nodes.val.length ∧ artifact.layout.masks.val ≤ mask.val
  | .Err (.Rejected (.QueryPhase rejected lo hi)) => admitted artifact limits ∧
      coordinates artifact node mask ∧ artifact.layout.weights.val.length ≤ limits.work.val ∧
      rejected.val = phaseValue artifact mask credit ∧ lo = artifact.layout.phase.lo ∧
      hi = artifact.layout.phase.hi ∧ ¬ InPhase artifact mask credit
  | .Err _ => False

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem query (artifact : symbolic.SymbolicArtifact) (prepared : Prepared artifact.layout)
    (tables : Tables artifact.layout artifact.evidence) (node mask credit : Std.Usize)
    (limits : error.Limits) :
    ∃ result, symbolic.query.SymbolicArtifact.query artifact node mask credit limits = ok result ∧
      Outcome artifact node mask credit limits result := by
  have modulusPositive := prepared.modulusPositive
  have deltaPositive := prepared.deltaPositive
  rw [symbolic.query.SymbolicArtifact.query, Admission.limits]
  cases failure : Admission.inputFailure artifact.layout.formula artifact.layout.weights
      artifact.layout.demands artifact.evidence limits with
  | some refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    exact ⟨_, rfl, Or.inl failure⟩
  | none =>
    have inputBounds := (Admission.inputFailure_none_iff artifact.layout.formula artifact.layout.weights
      artifact.layout.demands artifact.evidence limits).mp failure
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, error.bound]
    by_cases tooManyCells : artifact.layout.cells > limits.cells
    · simp only [tooManyCells, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from]
      exact ⟨_, rfl, Or.inr ⟨inputBounds, Or.inl ⟨rfl, by scalar_tac⟩⟩⟩
    · have admittedInputs : admitted artifact limits := ⟨inputBounds, by scalar_tac⟩
      simp only [tooManyCells, ite_false, bind_tc_ok, formula.Formula.impl.nodes]
      by_cases badNode : node >= Slice.len artifact.layout.formula.nodes
      · simp only [badNode, ite_true]
        exact ⟨_, rfl, admittedInputs, rfl, by scalar_tac⟩
      · simp only [badNode, ite_false]
        have nodeBound : node.val < artifact.layout.formula.nodes.val.length := by scalar_tac
        by_cases badMask : mask >= artifact.layout.masks
        · simp only [badMask, ite_true]
          exact ⟨_, rfl, admittedInputs, rfl, nodeBound, by scalar_tac⟩
        · simp only [badMask, ite_false]
          have maskBound : mask.val < artifact.layout.masks.val := by scalar_tac
          have coordinateBounds : coordinates artifact node mask := ⟨nodeBound, maskBound⟩
          obtain ⟨weightResult, weightRun, weightOutcome⟩ := Phase.weight artifact.layout.weights mask
            ⟨limits.work⟩ (by rw [prepared.weightsLength]; exact Intuit.Dense.Access.power_width _ prepared.masksEq)
            (le_trans (Phase.weightPrefix_le_sum artifact.layout.weights mask) prepared.weightsFit)
          rw [weightRun]
          simp only [bind_tc_ok]
          cases weightResult with
          | Err refusal =>
            simp only [Phase.WeightOutcome] at weightOutcome
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
            refine ⟨_, rfl, Or.inr ⟨inputBounds, Or.inr ?_⟩⟩
            exact ⟨admittedInputs, coordinateBounds, weightOutcome.1,
              Or.inl weightOutcome.2⟩
          | Ok pair =>
            rcases pair with ⟨weight, current⟩
            dsimp only at weightOutcome ⊢
            simp only [Phase.WeightOutcome] at weightOutcome
            simp only [bind_tc_ok, Std.uncurry]
            obtain ⟨creditResidue, creditResidueRun, creditResidueValue⟩ := spec_imp_exists
              (Std.Usize.rem_spec credit (by omega : artifact.layout.modulus.val ≠ 0))
            rw [creditResidueRun]
            simp only [bind_tc_ok]
            obtain ⟨weightResidue, weightResidueRun, weightResidueValue⟩ := spec_imp_exists
              (Std.Usize.rem_spec weight (by omega : artifact.layout.modulus.val ≠ 0))
            rw [weightResidueRun]
            simp only [bind_tc_ok]
            obtain ⟨phase, phaseRun, phaseValueExact⟩ := Arithmetic.residue_add creditResidue
              weightResidue artifact.layout.modulus prepared.modulusPositive
              (by rw [creditResidueValue]; exact Nat.mod_lt _ prepared.modulusPositive)
              (by rw [weightResidueValue]; exact Nat.mod_lt _ prepared.modulusPositive)
            rw [phaseRun]
            simp only [bind_tc_ok]
            have phaseExact : phase.val = phaseValue artifact mask credit := by
              rw [phaseValueExact, creditResidueValue, weightResidueValue, weightOutcome.1]
              exact (Nat.add_mod _ _ _).symm
            by_cases tooLow : phase < artifact.layout.phase.lo
            · simp only [tooLow, ite_true]
              exact ⟨_, rfl, admittedInputs, coordinateBounds, by omega,
                phaseExact, rfl, rfl, by dsimp [InPhase]; scalar_tac⟩
            · simp only [tooLow, ite_false]
              by_cases tooHigh : phase >= artifact.layout.phase.hi
              · simp only [tooHigh, ite_true]
                exact ⟨_, rfl, admittedInputs, coordinateBounds, by omega,
                  phaseExact, rfl, rfl, by dsimp [InPhase]; scalar_tac⟩
              · simp only [tooHigh, ite_false]
                have inPhase : InPhase artifact mask credit := by dsimp [InPhase]; scalar_tac
                obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
                rw [spendRun]
                simp only [bind_tc_ok]
                cases spent with
                | Err refusal =>
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
                  refine ⟨_, rfl, Or.inr ⟨inputBounds, Or.inr ?_⟩⟩
                  exact ⟨admittedInputs, coordinateBounds, spendOutcome.1,
                    Or.inr ⟨inPhase, by omega⟩⟩
                | Ok remaining =>
                  simp only [bind_tc_ok]
                  obtain ⟨normalized, normalizedRun, normalizedValue⟩ := spec_imp_exists
                    (Std.Usize.div_spec credit (by omega : artifact.layout.modulus.val ≠ 0))
                  rw [normalizedRun]
                  simp only [bind_tc_ok]
                  obtain ⟨residue, residueRun, residueValue⟩ := spec_imp_exists
                    (Std.Usize.rem_spec normalized (by omega : artifact.layout.delta.val ≠ 0))
                  rw [residueRun]
                  simp only [bind_tc_ok]
                  have residueBound : residue.val < artifact.layout.delta.val := by
                    rw [residueValue]; exact Nat.mod_lt _ prepared.deltaPositive
                  obtain ⟨position, positionRun, positionValue, _⟩ := Access.index prepared node mask residue
                    nodeBound maskBound residueBound
                  rw [positionRun]
                  simp only [bind_tc_ok]
                  rw [Access.cutoff_index prepared tables node mask residue position
                    nodeBound maskBound residueBound positionValue]
                  simp only [bind_tc_ok]
                  rw [Arithmetic.less]
                  simp only [bind_tc_ok]
                  obtain ⟨work, workRun, workValue⟩ := spec_imp_exists
                    (Std.Usize.sub_spec (x := limits.work) (y := remaining.remaining) (by
                      scalar_tac))
                  rw [workRun]
                  simp only [bind_tc_ok]
                  refine ⟨_, rfl, admittedInputs, coordinateBounds, inPhase, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
                  · simp only [forcedValue, Arithmetic.decodeCutoff, finiteCut, normalizedValue,
                      residueValue]
                    rfl
                  · scalar_tac
                  · scalar_tac

theorem root (artifact : symbolic.SymbolicArtifact) (prepared : Prepared artifact.layout)
    (tables : Tables artifact.layout artifact.evidence) (node mask credit : Std.Usize)
    (limits : error.Limits) :
    ∃ result, intuit_symbolic_query_extraction_root artifact node mask credit limits = ok result ∧
      Outcome artifact node mask credit limits result :=
  query artifact prepared tables node mask credit limits

theorem success (artifact : symbolic.SymbolicArtifact) (prepared : Prepared artifact.layout)
    (tables : Tables artifact.layout artifact.evidence) (node mask credit : Std.Usize)
    (limits : error.Limits) (answer : symbolic.query.SymbolicAnswer)
    (returned : intuit_symbolic_query_extraction_root artifact node mask credit limits = ok (.Ok answer)) :
    admitted artifact limits ∧ coordinates artifact node mask ∧ InPhase artifact mask credit ∧
      answer.artifact = artifact ∧ answer.node = node ∧ answer.mask = mask ∧ answer.credit = credit ∧
      answer.forced = forcedValue artifact node mask credit ∧
      answer.work.val = artifact.layout.weights.val.length + 1 ∧
      artifact.layout.weights.val.length + 1 ≤ limits.work.val := by
  obtain ⟨result, run, outcome⟩ := root artifact prepared tables node mask credit limits
  rw [returned] at run
  cases run
  exact outcome

theorem success_iff (artifact : symbolic.SymbolicArtifact) (prepared : Prepared artifact.layout)
    (tables : Tables artifact.layout artifact.evidence) (node mask credit : Std.Usize)
    (limits : error.Limits) :
    (∃ answer, intuit_symbolic_query_extraction_root artifact node mask credit limits = ok (.Ok answer)) ↔
      admitted artifact limits ∧ coordinates artifact node mask ∧ InPhase artifact mask credit ∧
        artifact.layout.weights.val.length + 1 ≤ limits.work.val := by
  obtain ⟨result, run, outcome⟩ := root artifact prepared tables node mask credit limits
  constructor
  · rintro ⟨answer, returned⟩
    rw [returned] at run
    cases run
    exact ⟨outcome.1, outcome.2.1, outcome.2.2.1, outcome.2.2.2.2.2.2.2.2.2⟩
  · rintro ⟨admission, bounds, phase, enough⟩
    cases result with
    | Ok answer => exact ⟨answer, run⟩
    | Err failure =>
      exfalso
      cases failure with
      | Refused refusal =>
        rcases outcome with first | ⟨_, cells | work⟩
        · have none := (Admission.inputFailure_none_iff artifact.layout.formula artifact.layout.weights
            artifact.layout.demands artifact.evidence limits).mpr admission.1
          rw [none] at first
          cases first
        · have := admission.2
          omega
        · rcases work with ⟨_, _, _, short | ⟨_, short⟩⟩ <;> omega
      | Rejected rejection =>
        cases rejection <;> simp only [Outcome] at outcome
        all_goals first | contradiction | exact outcome.2.2.2.2.2.2 phase | (dsimp [coordinates] at bounds; omega)

end Minerva.Verification.Intuit.SymbolicForcing.Query

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.phaseValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.phaseValue

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.InPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.InPhase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.admitted

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.coordinates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.coordinates

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.forcedValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.forcedValue

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.inPhase_iff_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.inPhase_iff_scope

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.forcedValue_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.forcedValue_eq

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.Outcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.query

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.root

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Query.success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Query.success_iff
