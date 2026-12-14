import Minerva.Verification.Intuit.SymbolicForcing.Prepare
import Minerva.Verification.Intuit.SymbolicForcing.Neutral
import Minerva.Verification.Intuit.SymbolicForcing.Rows

/-! Independent presentation and finite arithmetic conditions characterize successful checks. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Readiness

open Aeneas Aeneas.Std Result WP intuit
open Representation

theorem demands_prefix {layout : symbolic.check.Layout} (prepared : Prepared layout) :
    Demands.Prefix layout.demands layout.demands.val.length := by
  have ordered := prepared.demandsIncreasing
  rw [List.pairwise_iff_getElem] at ordered
  intro index _
  constructor
  · simpa [Demands.value, List.getD, index.isLt] using
      prepared.demandsPositive layout.demands.val[index.val] (List.getElem_mem index.isLt)
  · intro earlier before
    simpa [Demands.value, List.getD, index.isLt, earlier.isLt] using
      ordered earlier.val index.val earlier.isLt index.isLt before

theorem demands_work_mono (demands : Slice Std.Usize) {first last : Nat} (bound : first ≤ last) :
    Demands.work demands first ≤ Demands.work demands last := by
  induction bound with
  | refl => exact le_rfl
  | @step last _ ih =>
    exact le_trans ih (by simp only [Demands.work]; omega)

theorem demands_work_strict (demands : Slice Std.Usize) {first last : Nat} (bound : first < last) :
    Demands.work demands first < Demands.work demands last := by
  have next : Demands.work demands first < Demands.work demands (first + 1) := by
    simp only [Demands.work]
    omega
  exact lt_of_lt_of_le next (demands_work_mono demands bound)

theorem layout_unique (first second : symbolic.check.Layout)
    (preparedFirst : Prepared first) (preparedSecond : Prepared second)
    (sameFormula : first.formula = second.formula) (sameWeights : first.weights = second.weights)
    (sameDemands : first.demands = second.demands) (samePhase : first.phase = second.phase) : first = second := by
  have modulus : first.modulus = second.modulus := UScalar.eq_of_val_eq (by
    rw [preparedFirst.modulusEq, preparedSecond.modulusEq]
    simp only [demandValues, sameDemands])
  have delta : first.delta = second.delta := UScalar.eq_of_val_eq (by
    rw [preparedFirst.deltaEq, preparedSecond.deltaEq, sameDemands, modulus])
  have masks : first.masks = second.masks := UScalar.eq_of_val_eq (by
    rw [preparedFirst.masksEq, preparedSecond.masksEq, sameFormula])
  have cells : first.cells = second.cells := UScalar.eq_of_val_eq (by
    rw [preparedFirst.cellsEq, preparedSecond.cellsEq, sameFormula, masks, delta])
  cases first
  cases second
  simp_all

theorem demands_success_iff (demands : Slice Std.Usize) (budget : error.Budget) :
    (∃ modulus remaining, symbolic.check.demands demands budget = ok (.Ok (modulus, remaining))) ↔
      Demands.Prefix demands demands.val.length ∧
        Demands.work demands demands.val.length ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := Demands.check demands budget
  constructor
  · rintro ⟨modulus, remaining, returned⟩
    rw [returned] at run
    cases run
    simp only [Demands.Outcome] at outcome
    exact ⟨outcome.1, by omega⟩
  · rintro ⟨valid, enough⟩
    cases result with
    | Ok pair => exact ⟨pair.1, pair.2, run⟩
    | Err failure =>
      exfalso
      cases failure with
      | Refused refusal =>
        cases refusal with
        | Budget kind =>
          cases kind <;> simp only [Demands.Outcome] at outcome
          rcases outcome with ⟨index, _, before | ⟨_, _, during⟩⟩
          · have := demands_work_strict demands index.isLt
            omega
          · have := demands_work_mono demands (by omega : index.val + 1 ≤ demands.val.length)
            omega
        | Overflow => exact outcome
        | Storage => exact outcome
      | Rejected rejection =>
        cases rejection <;> simp only [Demands.Outcome] at outcome
        case ZeroDemand index =>
          rcases outcome with ⟨bound, _, zero, _⟩
          have positive := (valid ⟨index.val, bound⟩ bound).1
          dsimp only at positive
          omega
        case DemandOrder index =>
          rcases outcome with ⟨bound, _, _, nonzero, wrong, _⟩
          have ordered := (valid ⟨index.val, bound⟩ bound).2 ⟨index.val - 1, by omega⟩ (by dsimp only; omega)
          dsimp only at ordered
          omega

theorem masks_success_iff (atoms maximum : Std.Usize) (budget : error.Budget) :
    (∃ masks remaining, symbolic.arithmetic.masks atoms maximum budget = ok (.Ok (masks, remaining))) ↔
      2 ^ atoms.val ≤ Usize.max ∧ 2 ^ atoms.val ≤ maximum.val ∧ atoms.val ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := Admission.masks atoms maximum budget
  constructor
  · rintro ⟨masks, remaining, returned⟩
    rw [returned] at run
    cases run
    simp only [Admission.MasksOutcome] at outcome
    refine ⟨?_, by rw [← outcome.1]; exact outcome.2.1, by omega⟩
    rw [← outcome.1]
    scalar_tac
  · rintro ⟨fits, within, enough⟩
    cases result with
    | Ok pair => exact ⟨pair.1, pair.2, run⟩
    | Err refusal =>
      exfalso
      cases refusal with
      | Budget kind =>
        cases kind <;> simp only [Admission.MasksOutcome] at outcome
        case Work => rcases outcome with ⟨_, _, _, _⟩; omega
        case Cells =>
          rcases outcome with initial | ⟨stop, bound, _, _, overflow, _⟩
          · have positive := Nat.two_pow_pos atoms.val
            omega
          · have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stop + 1 ≤ atoms.val)
            omega
      | Storage => exact outcome
      | Overflow =>
        rcases outcome with ⟨stop, bound, _, overflow, _⟩
        have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stop + 1 ≤ atoms.val)
        omega


private theorem weights_no_error {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (budget : error.Budget) (enough : layout.weights.val.length ≤ budget.remaining.val)
    (failure : symbolic.error.SymbolicError)
    (outcome : Admission.WeightsOutcome layout.weights budget (.Err failure)) : False := by
  have positive (index : Nat) (bound : index < layout.weights.val.length) :
      0 < (layout.weights.val.getD index (0#usize)).val := by
    simpa [List.getD, bound] using
      prepared.weightsPositive layout.weights.val[index] (List.getElem_mem bound)
  cases failure with
  | Refused refusal =>
    cases refusal with
    | Budget kind => cases kind <;> simp only [Admission.WeightsOutcome] at outcome; omega
    | Storage => exact outcome
    | Overflow =>
      rcases outcome with ⟨index, _, _, overflow, _⟩
      have prefixBound := Admission.weightSum_le_total layout.weights (index.val + 1)
      have fits := prepared.weightsFit
      omega
  | Rejected rejection =>
    cases rejection <;> simp only [Admission.WeightsOutcome] at outcome
    rcases outcome with ⟨bound, zero, _, _⟩
    have := positive _ bound
    rw [zero] at this
    scalar_tac

private theorem demands_no_error (demands : Slice Std.Usize) (budget : error.Budget)
    (prefixProof : Demands.Prefix demands demands.val.length)
    (enough : Demands.work demands demands.val.length ≤ budget.remaining.val)
    (failure : symbolic.error.SymbolicError) (outcome : Demands.Outcome demands budget (.Err failure)) : False := by
  cases failure with
  | Refused refusal =>
    cases refusal with
    | Budget kind =>
      cases kind <;> simp only [Demands.Outcome] at outcome
      rcases outcome with ⟨index, _, before | ⟨_, _, during⟩⟩
      · have := demands_work_strict demands index.isLt
        omega
      · have := demands_work_mono demands (by omega : index.val + 1 ≤ demands.val.length)
        omega
    | Overflow => exact outcome
    | Storage => exact outcome
  | Rejected rejection =>
    cases rejection <;> simp only [Demands.Outcome] at outcome
    case ZeroDemand index =>
      rcases outcome with ⟨bound, _, zero, _⟩
      have positive := (prefixProof ⟨index.val, bound⟩ bound).1
      dsimp only at positive
      omega
    case DemandOrder index =>
      rcases outcome with ⟨bound, _, _, nonzero, wrong, _⟩
      have ordered := (prefixProof ⟨index.val, bound⟩ bound).2 ⟨index.val - 1, by omega⟩ (by dsimp only; omega)
      dsimp only at ordered
      omega

private theorem masks_no_error (atoms maximum : Std.Usize) (budget : error.Budget)
    (fits : 2 ^ atoms.val ≤ Usize.max) (within : 2 ^ atoms.val ≤ maximum.val)
    (enough : atoms.val ≤ budget.remaining.val) (refusal : error.Refusal)
    (outcome : Admission.MasksOutcome atoms maximum budget (.Err refusal)) : False := by
  cases refusal with
  | Budget kind =>
    cases kind <;> simp only [Admission.MasksOutcome] at outcome
    case Work => rcases outcome with ⟨_, _, _, _⟩; omega
    case Cells =>
      rcases outcome with initial | ⟨stop, bound, _, _, overflow, _⟩
      · have positive := Nat.two_pow_pos atoms.val
        omega
      · have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stop + 1 ≤ atoms.val)
        omega
  | Storage => exact outcome
  | Overflow =>
    rcases outcome with ⟨stop, bound, _, overflow, _⟩
    have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : stop + 1 ≤ atoms.val)
    omega

private theorem product_no_error (left right maximum : Std.Usize)
    (fits : left.val * right.val ≤ Usize.max) (within : left.val * right.val ≤ maximum.val)
    (refusal : error.Refusal) (outcome : Admission.ProductOutcome left right maximum (.Err refusal)) : False := by
  cases refusal with
  | Budget kind => cases kind <;> simp only [Admission.ProductOutcome] at outcome; omega
  | Storage => exact outcome
  | Overflow => change Usize.max < left.val * right.val at outcome; omega

set_option maxHeartbeats 800000 in
theorem prepare_no_error (layout : symbolic.check.Layout) (prepared : Prepared layout)
    (candidate : symbolic.SymbolicCandidate) (tables : Tables layout candidate)
    (limits : error.Limits) (inputs : Prepare.Inputs layout.formula layout.weights layout.demands candidate limits)
    (phaseEq : layout.phase = candidate.phase) (cellsBound : layout.cells.val ≤ limits.cells.val)
    (initial : error.Budget)
    (enough : Prepare.work layout.formula layout.weights layout.demands ≤ initial.remaining.val)
    (failure : symbolic.error.SymbolicError)
    (failed : Prepare.Failure layout.formula layout.weights layout.demands candidate limits initial failure) : False := by
  have weightsPositive (index : Fin layout.weights.val.length) :
      0 < (layout.weights.val.getD index.val (0#usize)).val := by
    simpa [List.getD, index.isLt] using
      prepared.weightsPositive layout.weights.val[index.val] (List.getElem_mem index.isLt)
  have demandsPrefix := demands_prefix prepared
  have masksPositive : 0 < layout.masks.val := by rw [prepared.masksEq]; exact Nat.two_pow_pos _
  have masksBelowCells : layout.masks.val ≤ layout.cells.val := by
    rw [prepared.cellsEq]
    have nodesPositive : 1 ≤ layout.formula.nodes.val.length := by have := prepared.codeNonempty; omega
    calc
      layout.masks.val = 1 * layout.masks.val * 1 := by omega
      _ ≤ layout.formula.nodes.val.length * layout.masks.val * layout.delta.val :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ nodesPositive) prepared.deltaPositive
  have widthBelowCells : layout.masks.val * layout.delta.val ≤ layout.cells.val := by
    rw [prepared.cellsEq, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by have := prepared.codeNonempty; omega)
  have modulusEq : Demands.modulus layout.demands layout.demands.val.length = layout.modulus.val := by
    simpa only [Demands.modulus, List.take_length, demandValues] using prepared.modulusEq.symm
  have scannedFacts (afterWeights : error.Budget) (modulus : Std.Usize) (afterDemands : error.Budget)
      (scanned : Prepare.Scanned layout.weights layout.demands initial afterWeights modulus afterDemands) :
      modulus = layout.modulus ∧
        afterDemands.remaining.val + layout.weights.val.length +
          Demands.work layout.demands layout.demands.val.length = initial.remaining.val := by
    rcases scanned with ⟨weights, demands⟩
    simp only [Admission.WeightsOutcome] at weights
    simp only [Demands.Outcome] at demands
    exact ⟨UScalar.eq_of_val_eq (demands.2.1.trans modulusEq), by omega⟩
  cases failed with
  | input refusal first =>
    have none := (Admission.inputFailure_none_iff _ _ _ _ _).mpr inputs.1
    rw [none] at first
    cases first
  | weightsLength _ unequal =>
    apply unequal
    apply UScalar.eq_of_val_eq
    simpa only [Slice.len_val] using prepared.weightsLength.symm
  | empty _ _ empty => exact prepared.demandsNonempty empty
  | weights _ outcome =>
    apply weights_no_error prepared initial (by unfold Prepare.work at enough; omega) failure outcome
  | demands _ afterWeights weightsPassed outcome =>
    simp only [Admission.WeightsOutcome] at weightsPassed
    apply demands_no_error layout.demands afterWeights demandsPrefix
      (by unfold Prepare.work at enough; omega) failure outcome
  | masks _ afterWeights modulus afterDemands scanned outcome =>
    have facts := scannedFacts afterWeights modulus afterDemands scanned
    apply masks_no_error _ _ _
      (by rw [← prepared.masksEq]; scalar_tac)
      (by rw [← prepared.masksEq]; omega)
      (by unfold Prepare.work at enough; omega) _ outcome
  | width _ afterWeights modulus afterDemands scanned delta masks afterMasks deltaExact maskPassed outcome =>
    have facts := scannedFacts afterWeights modulus afterDemands scanned
    have deltaEq : delta = layout.delta := UScalar.eq_of_val_eq (by rw [deltaExact, facts.1, prepared.deltaEq])
    have masksEq : masks = layout.masks := UScalar.eq_of_val_eq (by exact maskPassed.1.trans prepared.masksEq.symm)
    subst delta masks
    exact product_no_error _ _ _ (by scalar_tac) (by omega) _ outcome
  | cells _ afterWeights modulus afterDemands scanned delta masks afterMasks deltaExact maskPassed
      width widthPassed outcome =>
    have facts := scannedFacts afterWeights modulus afterDemands scanned
    have deltaEq : delta = layout.delta := UScalar.eq_of_val_eq (by rw [deltaExact, facts.1, prepared.deltaEq])
    have masksEq : masks = layout.masks := UScalar.eq_of_val_eq (by exact maskPassed.1.trans prepared.masksEq.symm)
    have cellEq : (Slice.len layout.formula.nodes).val * width.val = layout.cells.val := by
      rw [Slice.len_val, widthPassed.1, deltaEq, masksEq, prepared.cellsEq]
      change layout.formula.nodes.val.length * (layout.masks.val * layout.delta.val) =
        layout.formula.nodes.val.length * layout.masks.val * layout.delta.val
      exact (Nat.mul_assoc _ _ _).symm
    exact product_no_error _ _ _ (by rw [cellEq]; scalar_tac) (by rw [cellEq]; exact cellsBound) _ outcome
  | tables pair facts first =>
    have equal : pair.1 = layout := layout_unique _ _ facts.2.1 prepared
      facts.1.1 facts.1.2.1 facts.1.2.2.1 (facts.1.2.2.2.trans phaseEq.symm)
    have none := (Prepare.tableFailure_none_iff layout candidate tables.phaseEq).mpr tables
    rw [equal, none] at first
    cases first

theorem prepare (layout : symbolic.check.Layout) (prepared : Prepared layout)
    (candidate : symbolic.SymbolicCandidate) (tables : Tables layout candidate)
    (limits : error.Limits) (inputs : Prepare.Inputs layout.formula layout.weights layout.demands candidate limits)
    (phaseEq : layout.phase = candidate.phase) (cellsBound : layout.cells.val ≤ limits.cells.val)
    (initial : error.Budget)
    (enough : Prepare.work layout.formula layout.weights layout.demands ≤ initial.remaining.val) :
    ∃ remaining, symbolic.check.prepare layout.formula layout.weights layout.demands candidate limits initial =
      ok (.Ok (layout, remaining)) ∧
      remaining.remaining.val + Prepare.work layout.formula layout.weights layout.demands = initial.remaining.val := by
  obtain ⟨result, run, outcome⟩ := Prepare.check layout.formula layout.weights layout.demands candidate
    limits initial prepared.formulaValid prepared.codeNonempty
  cases result with
  | Err failure => exact False.elim (prepare_no_error layout prepared candidate tables limits inputs
      phaseEq cellsBound initial enough failure outcome)
  | Ok pair =>
    rcases pair with ⟨actual, remaining⟩
    rcases outcome with ⟨facts, _⟩
    have equal : actual = layout := layout_unique _ _ facts.2.1 prepared
      facts.1.1 facts.1.2.1 facts.1.2.2.1 (facts.1.2.2.2.trans phaseEq.symm)
    subst actual
    exact ⟨remaining, run, facts.2.2.2.2⟩

def PhaseGood (layout : symbolic.check.Layout) : Prop :=
  layout.phase.lo.val < layout.phase.hi.val ∧ layout.phase.hi.val ≤ layout.modulus.val ∧
    ∀ mask : Std.Usize, mask.val < layout.masks.val →
      Phase.sameLevel layout.weights layout.phase layout.modulus mask

theorem phase_good {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (valid : (Representation.phase layout).Valid (cost prepared) (menu prepared)) : PhaseGood layout := by
  refine ⟨valid.1, by simpa only [Representation.phase, ← modulus_eq prepared] using valid.2.1, ?_⟩
  intro mask bound
  have checked := valid.2.2
    (Encoding.decodeMask ⟨mask.val, by rw [← prepared.masksEq]; exact bound⟩)
  simpa only [Phase.sameLevel, Phase.weightPrefix_cost prepared mask bound,
    Minerva.Intuit.SymbolicForcing.level, Minerva.Intuit.WeightedObserver.Principal.boundary,
    Representation.phase, ← modulus_eq prepared] using checked

theorem phase_no_error {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (budget : error.Budget) (good : PhaseGood layout)
    (enough : layout.masks.val * (1 + layout.weights.val.length) ≤ budget.remaining.val)
    (failure : symbolic.error.SymbolicError) (outcome : Phase.Outcome prepared budget (.Err failure)) : False := by
  rcases good with ⟨interval, ceiling, levels⟩
  rcases outcome with ⟨_, wrong | wrong⟩ | ⟨_, _, mask, bound, _, _, failed⟩
  · omega
  · omega
  · rcases failed with ⟨_, short⟩ | ⟨lower, upper, _, lowerEq, upperEq, unequal, _⟩
    · have costBound := Nat.mul_le_mul_right (1 + layout.weights.val.length) (by omega : mask.val + 1 ≤ layout.masks.val)
      omega
    · have same := levels mask bound
      apply unequal
      apply UScalar.eq_of_val_eq
      unfold Phase.sameLevel at same
      omega

theorem phase {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (budget : error.Budget) (good : PhaseGood layout)
    (enough : layout.masks.val * (1 + layout.weights.val.length) ≤ budget.remaining.val) :
    ∃ remaining, symbolic.check.phase layout budget = ok (.Ok remaining) ∧
      Phase.Outcome prepared budget (.Ok remaining) := by
  obtain ⟨result, run, outcome⟩ := Phase.phase prepared budget
  cases result with
  | Ok remaining => exact ⟨remaining, run, outcome⟩
  | Err failure => exact False.elim (phase_no_error prepared budget good enough failure outcome)

def NeutralGood (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate) : Prop :=
  (Neutral.value candidate.minima 0).val = 0 ∧ candidate.parents.val.getD 0 none = none ∧
    Neutral.MinimaPrefix layout.delta candidate.minima layout.delta.val ∧
    Neutral.ParentsPrefix layout candidate layout.delta.val ∧
    Neutral.EdgesPrefix layout candidate.minima layout.delta.val

set_option maxHeartbeats 600000 in
theorem neutral_good {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate) (budget remaining : error.Budget)
    (returned : symbolic.neutral.check layout candidate budget = ok (.Ok remaining)) :
    NeutralGood layout candidate := by
  have zeroIndex : (0#usize).val = 0 := by simp
  rw [symbolic.neutral.check,
    Intuit.slice_index candidate.minima (0#usize) (0#usize)
      (by rw [tables.minimaLength]; exact prepared.deltaPositive)] at returned
  simp only [bind_tc_ok, bne_iff_ne, zeroIndex] at returned
  by_cases zero : candidate.minima.val.getD 0 (0#usize) = 0#usize
  · simp only [if_neg (not_ne_iff.mpr zero)] at returned
    have zeroVal : (Neutral.value candidate.minima 0).val = 0 := by
      simp only [Neutral.value, zero]
      scalar_tac
    rw [Intuit.slice_index candidate.parents (0#usize) none
      (by rw [tables.parentsLength]; exact prepared.deltaPositive)] at returned
    simp only [bind_tc_ok, zeroIndex] at returned
    cases root : candidate.parents.val.getD 0 none with
    | some selected => simp only [root, core.option.Option.is_some] at returned; cases returned
    | none =>
      simp only [root, core.option.Option.is_some] at returned
      obtain ⟨minimaResult, minimaRun, minimaOutcome⟩ := Neutral.minima layout candidate.minima budget
        prepared.deltaPositive tables.minimaLength
      rw [minimaRun] at returned
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at returned
      cases minimaResult with
      | Err failure =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at returned
        cases returned
      | Ok afterMinima =>
        simp only [bind_tc_ok] at returned
        obtain ⟨parentsResult, parentsRun, parentsOutcome⟩ := Neutral.parents prepared tables afterMinima
        rw [parentsRun] at returned
        simp only [bind_tc_ok] at returned
        cases parentsResult with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok] at returned
          cases returned
        | Ok afterParents =>
          simp only [bind_tc_ok] at returned
          obtain ⟨edgesResult, edgesRun, edgesOutcome⟩ := Neutral.edges prepared candidate.minima
            tables.minimaLength afterParents
          rw [edgesRun] at returned
          cases returned
          exact ⟨zeroVal, root, minimaOutcome.1, parentsOutcome.1, edgesOutcome.1⟩
  · simp only [if_pos zero] at returned
    cases returned

private theorem parent_no_failure (layout : symbolic.check.Layout) (candidate : symbolic.SymbolicCandidate)
    (residue : Std.Usize) (good : Neutral.ParentGood layout candidate residue.val)
    (failure : symbolic.error.SymbolicError) (failed : Neutral.ParentFailure layout candidate residue failure) : False := by
  rcases good with ⟨selected, chosen, previousBound, demandBound, target, distance⟩
  rcases failed with ⟨missing, _⟩ | ⟨other, found, coordinate | ⟨_, _, wrong⟩⟩
  · rw [chosen] at missing
    cases missing
  · have equal : selected = other := Option.some.inj (chosen.symm.trans found)
    subst other
    rcases coordinate.1 with bad | bad <;> omega
  · have equal : selected = other := Option.some.inj (chosen.symm.trans found)
    subst other
    rcases wrong with ⟨actual, actualEq, unequal, _⟩ | ⟨_, overflow | ⟨expected, expectedEq, unequal, _⟩⟩
    · omega
    · have fits : Neutral.parentDistance layout candidate.minima selected ≤ Usize.max := by
        rw [← distance]
        scalar_tac
      omega
    · omega

private theorem edge_no_failure (layout : symbolic.check.Layout) (values : Slice Std.Usize)
    (residue demand : Std.Usize) (good : Neutral.EdgeGood layout values residue.val demand.val)
    (failure : symbolic.error.SymbolicError) (failed : Neutral.EdgeFailure layout values residue demand failure) : False := by
  rcases failed with ⟨overflow, _⟩ | ⟨_, target, targetEq, wrong, _⟩
  · have := good.1
    omega
  · have := good.2
    rw [targetEq] at wrong
    omega

set_option maxHeartbeats 600000 in
theorem neutral_no_error {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate) (budget : error.Budget)
    (good : NeutralGood layout candidate) (enough : Neutral.work layout ≤ budget.remaining.val)
    (failure : symbolic.error.SymbolicError) (outcome : Neutral.Outcome prepared tables budget (.Err failure)) : False := by
  have workEq : Neutral.work layout = layout.delta.val + layout.delta.val +
      layout.delta.val * (1 + layout.demands.val.length) := by unfold Neutral.work; ring
  have minimaCapacity : layout.delta.val ≤ budget.remaining.val := by rw [workEq] at enough; omega
  rcases outcome with zero | root | ⟨_, _, minima | ⟨_, afterMinima, minimaAccount, parents | ⟨_, afterParents, parentsAccount, edges⟩⟩⟩
  · exact zero.1 good.1
  · exact root.2.1 good.2.1
  · rcases minima with ⟨residue, bound, _, work | ⟨_, wrong, _⟩⟩
    · omega
    · exact wrong (good.2.2.1 residue.val bound)
  · have parentsCapacity : layout.delta.val ≤ afterMinima.remaining.val := by rw [workEq] at enough; omega
    rcases parents with ⟨residue, bound, _, work | ⟨nonzero, failed, _⟩⟩
    · omega
    · exact parent_no_failure _ _ _ (good.2.2.2.1 residue.val bound nonzero) failure failed
  · have edgesCapacity : layout.delta.val * (1 + layout.demands.val.length) ≤ afterParents.remaining.val := by
      rw [workEq] at enough
      omega
    rcases edges with ⟨residue, bound, _, work | ⟨inner, account, row⟩⟩
    · have strict := Nat.mul_lt_mul_of_pos_right bound (by omega : 0 < 1 + layout.demands.val.length)
      omega
    · have costBound := Nat.mul_le_mul_right (1 + layout.demands.val.length) (by omega : residue.val + 1 ≤ layout.delta.val)
      have expand : (residue.val + 1) * (1 + layout.demands.val.length) =
          residue.val * (1 + layout.demands.val.length) + 1 + layout.demands.val.length := by ring
      have innerCapacity : layout.demands.val.length ≤ inner.remaining.val := by rw [expand] at costBound; omega
      rcases row with ⟨demand, demandBound, _, work | ⟨failed, _⟩⟩
      · omega
      · exact edge_no_failure _ _ _ _ (good.2.2.2.2 residue.val bound demand.val demandBound) failure failed

theorem neutral {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate) (budget : error.Budget)
    (good : NeutralGood layout candidate) (enough : Neutral.work layout ≤ budget.remaining.val) :
    ∃ remaining, symbolic.neutral.check layout candidate budget = ok (.Ok remaining) ∧
      Neutral.Outcome prepared tables budget (.Ok remaining) := by
  obtain ⟨result, run, outcome⟩ := Neutral.check prepared tables budget
  cases result with
  | Ok remaining => exact ⟨remaining, run, outcome⟩
  | Err failure => exact False.elim (neutral_no_error prepared tables budget good enough failure outcome)

end Minerva.Verification.Intuit.SymbolicForcing.Readiness

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_prefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_work_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_work_mono

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_work_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_work_strict

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.layout_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.layout_unique

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.demands_success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.masks_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.masks_success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.prepare_no_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.prepare_no_error

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.prepare

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.PhaseGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.PhaseGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.phase_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.phase_good

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.phase_no_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.phase_no_error

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.phase

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.NeutralGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.NeutralGood

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.neutral_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.neutral_good

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.neutral_no_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.neutral_no_error

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Readiness.neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Readiness.neutral
