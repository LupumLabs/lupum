import Minerva.Verification.Intuit.SymbolicForcing.Representation
import Minerva.Verification.Intuit.SymbolicForcing.Gcd

/-! Ordered admission preserves structural rejection and resource refusal. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Admission

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open Representation

def InputBounds (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) : Prop :=
  program.atoms ≤ limits.atoms ∧ Slice.len program.nodes ≤ limits.nodes ∧
    Slice.len weights ≤ limits.cells ∧ Slice.len demands ≤ limits.cells ∧
    Slice.len candidate.minima ≤ limits.cells ∧ Slice.len candidate.parents ≤ limits.cells ∧
    Slice.len candidate.cutoffs ≤ limits.cells

def inputFailure (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) : Option error.Refusal :=
  if program.atoms > limits.atoms then some (.Budget .Atoms)
  else if Slice.len program.nodes > limits.nodes then some (.Budget .Nodes)
  else if Slice.len weights > limits.cells then some (.Budget .Cells)
  else if Slice.len demands > limits.cells then some (.Budget .Cells)
  else if Slice.len candidate.minima > limits.cells then some (.Budget .Cells)
  else if Slice.len candidate.parents > limits.cells then some (.Budget .Cells)
  else if Slice.len candidate.cutoffs > limits.cells then some (.Budget .Cells)
  else none

theorem inputFailure_none_iff (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) :
    inputFailure program weights demands candidate limits = none ↔
      InputBounds program weights demands candidate limits := by
  simp [inputFailure, InputBounds]
  split_ifs <;> simp_all

set_option maxHeartbeats 1200000 in
theorem limits (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) :
    symbolic.check.limits program weights demands candidate limits = ok
      (match inputFailure program weights demands candidate limits with
        | none => .Ok ()
        | some refusal => .Err refusal) := by
  simp only [symbolic.check.limits, formula.Formula.impl.atoms, formula.Formula.impl.nodes,
    error.bound, inputFailure, bind_tc_ok]
  split_ifs <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem limits_success_iff (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) :
    symbolic.check.limits program weights demands candidate limits = ok (.Ok ()) ↔
      InputBounds program weights demands candidate limits := by
  rw [Admission.limits]
  cases run : inputFailure program weights demands candidate limits with
  | none => simpa [run] using inputFailure_none_iff program weights demands candidate limits
  | some refusal =>
    have failed : ¬ InputBounds program weights demands candidate limits := by
      rw [← inputFailure_none_iff, run]
      simp
    simp [failed]

theorem length (table : symbolic.error.SymbolicTable) (expected actual : Std.Usize) :
    symbolic.check.length table expected actual = ok
      (if expected = actual then .Ok () else
        .Err (.Rejected (.Length table expected actual))) := by
  simp only [symbolic.check.length, bne_iff_ne]
  split_ifs <;> simp_all

theorem inputFailure_work_irrelevant (program : formula.Formula) (weights demands : Slice Std.Usize)
    (candidate : symbolic.SymbolicCandidate) (limits : error.Limits) (work : Std.Usize) :
    inputFailure program weights demands candidate { limits with work := work } =
      inputFailure program weights demands candidate limits := rfl

def weightSum (weights : Slice Std.Usize) (stop : Nat) : Nat :=
  ((weights.val.take stop).map (fun value => value.val)).sum

def WeightPrefix (weights : Slice Std.Usize) (stop : Nat) : Prop :=
  (∀ index : Fin weights.val.length, index.val < stop →
    0 < (weights.val.getD index.val (0#usize)).val) ∧ weightSum weights stop ≤ Usize.max

def WeightsOutcome (weights : Slice Std.Usize) (budget : error.Budget)
    (result : core.result.Result error.Budget symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok remaining => WeightPrefix weights weights.val.length ∧
      remaining.remaining.val + weights.val.length = budget.remaining.val
  | .Err (.Refused (.Budget .Work)) => budget.remaining.val < weights.val.length ∧
      WeightPrefix weights budget.remaining.val
  | .Err (.Rejected (.ZeroWeight atom)) => atom.val < weights.val.length ∧
      weights.val.getD atom.val (0#usize) = 0#usize ∧ WeightPrefix weights atom.val ∧
      atom.val + 1 ≤ budget.remaining.val
  | .Err (.Refused .Overflow) => ∃ atom : Fin weights.val.length,
      WeightPrefix weights atom.val ∧ 0 < (weights.val.getD atom.val (0#usize)).val ∧
      Usize.max < weightSum weights (atom.val + 1) ∧ atom.val + 1 ≤ budget.remaining.val
  | .Err _ => False

private theorem weightSum_succ (weights : Slice Std.Usize) (position : Nat)
    (inside : position < weights.val.length) :
    weightSum weights (position + 1) = weightSum weights position +
      (weights.val.getD position (0#usize)).val := by
  simp only [weightSum, List.take_succ_eq_append_getElem inside, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  simp [List.getD, inside]

set_option maxHeartbeats 600000 in
theorem weights (values : Slice Std.Usize) (budget : error.Budget) :
    ∃ result, symbolic.check.weights values budget = ok result ∧ WeightsOutcome values budget result := by
  let inv := fun state : error.Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ values.val.length ∧ state.2.1.val = weightSum values state.2.2.val ∧
      WeightPrefix values state.2.2.val ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  unfold symbolic.check.weights symbolic.check.weights_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => values.val.length - state.2.2.val)
  · rintro ⟨current, sum, atom⟩ ⟨bound, sumValue, prior, account⟩
    dsimp at bound sumValue account ⊢
    rw [symbolic.check.weights_loop.body]
    by_cases inside : atom < Slice.len values
    · have atomBound : atom.val < values.val.length := by scalar_tac
      simp only [inside, ite_true]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        have stopped : atom.val = budget.remaining.val := by omega
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
          spendOutcome.1, Intuit.workRefusal, spec_ok, WeightsOutcome]
        simpa only [← stopped] using And.intro atomBound prior
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Intuit.slice_index values atom (0#usize) atomBound]
        simp only [bind_tc_ok]
        by_cases zero : values.val.getD atom.val (0#usize) = 0#usize
        · simp only [zero, ite_true, spec_ok, WeightsOutcome]
          exact ⟨atomBound, trivial, prior, by omega⟩
        · simp only [zero, ite_false]
          have positive : 0 < (values.val.getD atom.val (0#usize)).val := by scalar_tac
          obtain ⟨addition, additionRun, additionOutcome⟩ :=
            Arithmetic.add sum (values.val.getD atom.val (0#usize))
          rw [additionRun]
          simp only [bind_tc_ok]
          have nextSum := weightSum_succ values atom.val atomBound
          cases addition with
          | Err refusal =>
            simp only [Arithmetic.AddOutcome] at additionOutcome
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
              additionOutcome.1, spec_ok, WeightsOutcome]
            refine ⟨⟨atom.val, atomBound⟩, prior, positive, ?_, ?_⟩
            · change Usize.max < weightSum values (atom.val + 1)
              omega
            · change atom.val + 1 ≤ budget.remaining.val
              omega
          | Ok next =>
            simp only [Arithmetic.AddOutcome] at additionOutcome
            simp only [bind_tc_ok]
            obtain ⟨successor, successorRun, successorValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := atom) (y := 1#usize) (by
                have lengthBound := Slice.length_ineq values
                scalar_tac))
            rw [successorRun]
            simp only [bind_tc_ok, spec_ok]
            have successorExact : successor.val = atom.val + 1 := by simpa using successorValue
            have nextExact : next.val = weightSum values successor.val := by
              rw [successorExact, nextSum]
              omega
            have validPrefix : WeightPrefix values successor.val := by
              refine ⟨?_, ?_⟩
              · intro index before
                by_cases old : index.val < atom.val
                · exact prior.1 index old
                · have same : index.val = atom.val := by omega
                  simpa only [same] using positive
              · rw [← nextExact]
                scalar_tac
            dsimp [inv]
            exact ⟨⟨by omega, nextExact, validPrefix, by omega⟩, by omega⟩
    · have ended : atom.val = values.val.length := by scalar_tac
      simp only [inside, ite_false, spec_ok, WeightsOutcome]
      exact ⟨by simpa only [← ended] using prior, by omega⟩
  · simp [inv, WeightPrefix, weightSum]

theorem weights_success {values : Slice Std.Usize} {budget remaining : error.Budget}
    (returned : symbolic.check.weights values budget = ok (.Ok remaining)) :
    (∀ value ∈ values.val, 0 < value.val) ∧
      (values.val.map (fun value => value.val)).sum ≤ Usize.max ∧
      remaining.remaining.val + values.val.length = budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := weights values budget
  rw [returned] at run
  cases run
  simp only [WeightsOutcome, WeightPrefix, weightSum, List.take_length] at outcome
  refine ⟨?_, outcome.1.2, outcome.2⟩
  intro value member
  obtain ⟨index, bound, atIndex⟩ := List.mem_iff_getElem.mp member
  have positive := outcome.1.1 ⟨index, bound⟩ bound
  simpa [List.getD, bound, atIndex] using positive

theorem weightSum_le_total (values : Slice Std.Usize) (stop : Nat) :
    weightSum values stop ≤ (values.val.map (fun value => value.val)).sum := by
  have joined := congrArg (fun list : List Std.Usize => (list.map (fun value => value.val)).sum)
    (List.take_append_drop stop values.val)
  simp only [List.map_append, List.sum_append] at joined
  dsimp [weightSum]
  omega

theorem weights_success_iff (values : Slice Std.Usize) (budget : error.Budget) :
    (∃ remaining, symbolic.check.weights values budget = ok (.Ok remaining)) ↔
      (∀ value ∈ values.val, 0 < value.val) ∧
        (values.val.map (fun value => value.val)).sum ≤ Usize.max ∧
        values.val.length ≤ budget.remaining.val := by
  constructor
  · rintro ⟨remaining, returned⟩
    obtain ⟨positive, fits, account⟩ := weights_success returned
    exact ⟨positive, fits, by omega⟩
  · rintro ⟨positive, fits, enough⟩
    obtain ⟨result, run, outcome⟩ := weights values budget
    cases result with
    | Ok remaining => exact ⟨remaining, run⟩
    | Err failure =>
      cases failure with
      | Rejected rejection =>
        cases rejection <;> simp only [WeightsOutcome] at outcome
        rename_i atom
        rcases outcome with ⟨bound, zero, _, _⟩
        have entryPositive := positive (values.val.getD atom.val (0#usize)) (by
          simp only [List.getD, List.getElem?_eq_getElem bound, Option.getD_some]
          exact List.getElem_mem bound)
        rw [zero] at entryPositive
        simp at entryPositive
      | Refused refusal =>
        cases refusal with
        | Overflow =>
          obtain ⟨atom, _, _, overflow, _⟩ := outcome
          have prefixFit := weightSum_le_total values (atom.val + 1)
          omega
        | Budget kind =>
          cases kind <;> simp only [WeightsOutcome] at outcome
          omega
        | Storage => simp only [WeightsOutcome] at outcome

def ProductOutcome (left right maximum : Std.Usize)
    (result : core.result.Result Std.Usize error.Refusal) : Prop :=
  match result with
  | .Ok value => value.val = left.val * right.val ∧ value.val ≤ maximum.val
  | .Err .Overflow => Usize.max < left.val * right.val
  | .Err (.Budget .Cells) => left.val * right.val ≤ Usize.max ∧
      maximum.val < left.val * right.val
  | .Err _ => False

theorem product (left right maximum : Std.Usize) :
    ∃ result, error.product left right maximum = ok result ∧ ProductOutcome left right maximum result := by
  rw [error.product]
  have multiplication := Usize.checked_mul_bv_spec left right
  cases run : Usize.checked_mul left right with
  | none =>
    simp only [run] at multiplication
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, multiplication⟩
  | some value =>
    simp only [run] at multiplication
    simp only [lift, bind_tc_ok, error.bound]
    by_cases exceeds : value > maximum
    · simp only [exceeds, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, by scalar_tac, by scalar_tac⟩
    · simp only [exceeds, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨_, rfl, multiplication.2.1, by scalar_tac⟩

def MasksOutcome (atoms maximum : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Std.Usize × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Ok pair => pair.1.val = 2 ^ atoms.val ∧ pair.1.val ≤ maximum.val ∧
      pair.2.remaining.val + atoms.val = budget.remaining.val
  | .Err (.Budget .Work) => ∃ stop : Nat, stop < atoms.val ∧
      2 ^ stop ≤ maximum.val ∧ stop = budget.remaining.val
  | .Err .Overflow => ∃ stop : Nat, stop < atoms.val ∧ 2 ^ stop ≤ maximum.val ∧
      Usize.max < 2 ^ (stop + 1) ∧ stop + 1 ≤ budget.remaining.val
  | .Err (.Budget .Cells) => maximum.val < 1 ∨ ∃ stop : Nat, stop < atoms.val ∧
      2 ^ stop ≤ maximum.val ∧ 2 ^ (stop + 1) ≤ Usize.max ∧
      maximum.val < 2 ^ (stop + 1) ∧ stop + 1 ≤ budget.remaining.val
  | .Err _ => False

set_option maxHeartbeats 600000 in
theorem masks (atoms maximum : Std.Usize) (budget : error.Budget) :
    ∃ result, symbolic.arithmetic.masks atoms maximum budget = ok result ∧
      MasksOutcome atoms maximum budget result := by
  rw [symbolic.arithmetic.masks, error.bound]
  by_cases initial : 1#usize > maximum
  · simp only [initial, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, Or.inl (by scalar_tac)⟩
  · simp only [initial, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    let inv := fun state : error.Budget × Std.Usize × Std.Usize =>
      state.2.2.val ≤ atoms.val ∧ state.2.1.val = 2 ^ state.2.2.val ∧
        state.2.1.val ≤ maximum.val ∧
        state.1.remaining.val + state.2.2.val = budget.remaining.val
    unfold symbolic.arithmetic.masks_loop symbolic.arithmetic.masks_loop_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := inv) (measure := fun state => atoms.val - state.2.2.val)
    · rintro ⟨current, value, atom⟩ ⟨bound, valueEq, within, account⟩
      dsimp at bound valueEq within account ⊢
      rw [symbolic.arithmetic.masks_loop_loop.body]
      by_cases inside : atom < atoms
      · simp only [inside, ite_true]
        obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
        rw [spendRun]
        simp only [bind_tc_ok]
        cases spent with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spendOutcome.1, Intuit.workRefusal,
            spec_ok, MasksOutcome]
          exact ⟨atom.val, by scalar_tac, by omega, by omega⟩
        | Ok remaining =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          have multiplication := Usize.checked_mul_bv_spec value (2#usize)
          have nextPower : 2 ^ (atom.val + 1) = value.val * 2 := by rw [pow_succ, valueEq]
          cases productRun : Usize.checked_mul value (2#usize) with
          | none =>
            simp only [productRun] at multiplication
            simp only [lift, bind_tc_ok, spec_ok, MasksOutcome]
            exact ⟨atom.val, by scalar_tac, by omega, by scalar_tac, by omega⟩
          | some next =>
            simp only [productRun] at multiplication
            have nextValue : next.val = 2 ^ (atom.val + 1) := by scalar_tac
            simp only [lift, bind_tc_ok, error.bound]
            by_cases exceeds : next > maximum
            · simp only [exceeds, ite_true, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, spec_ok, MasksOutcome]
              exact Or.inr ⟨atom.val, by scalar_tac, by omega, by scalar_tac,
                by scalar_tac, by omega⟩
            · simp only [exceeds, ite_false, bind_tc_ok]
              obtain ⟨successor, successorRun, successorValue⟩ := spec_imp_exists
                (Std.Usize.add_spec (x := atom) (y := 1#usize) (by scalar_tac))
              rw [successorRun]
              simp only [bind_tc_ok, spec_ok]
              have successorExact : successor.val = atom.val + 1 := by simpa using successorValue
              dsimp [inv]
              exact ⟨⟨by scalar_tac, by simpa only [successorExact] using nextValue,
                by scalar_tac, by omega⟩, by scalar_tac⟩
      · have ended : atom.val = atoms.val := by scalar_tac
        simp only [inside, ite_false, spec_ok, MasksOutcome]
        exact ⟨by simpa only [ended] using valueEq, within, by omega⟩
    · simp only [inv]
      exact ⟨by simp, by simp, by scalar_tac, by simp⟩

end Minerva.Verification.Intuit.SymbolicForcing.Admission

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.InputBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.InputBounds

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.inputFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.inputFailure

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.inputFailure_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.inputFailure_none_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.limits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.limits

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.limits_success_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.limits_success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.length

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.inputFailure_work_irrelevant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.inputFailure_work_irrelevant

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.weightSum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.weightSum

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.WeightPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.WeightPrefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.WeightsOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.WeightsOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.weights

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.weights_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.weights_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.weightSum_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.weightSum_le_total

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.weights_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.weights_success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.ProductOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.ProductOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.product

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.MasksOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.MasksOutcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Admission.masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Admission.masks
