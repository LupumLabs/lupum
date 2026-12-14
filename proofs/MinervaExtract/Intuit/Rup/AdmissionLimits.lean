import Intuit.Rup.Lookup

/-! Preflight checks admit dimensions and storage without touching caller buffers. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit

structure Dimensions (encoding : cnf.Cnf) (stepCount literalCount hintCount : Std.Usize) (limits : error.Limits) : Prop where
  atoms : encoding.formula.atoms.val ≤ limits.atoms.val
  nodes : encoding.formula.nodes.val.length ≤ limits.nodes.val
  count : encoding.«variables».val ≤ limits.cells.val
  baseEnds : encoding.ends.val.length ≤ limits.cells.val
  baseLiterals : encoding.literals.val.length ≤ limits.cells.val
  steps : stepCount.val ≤ limits.cells.val
  literals : literalCount.val ≤ limits.cells.val
  hints : hintCount.val ≤ limits.cells.val
  clauses : encoding.ends.val.length + stepCount.val ≤ limits.cells.val

theorem dimensions_run (encoding : cnf.Cnf) (steps literals hints : Std.Usize) (limits : error.Limits) :
    ∃ result, rup.admit.dimensions encoding steps literals hints limits = ok result ∧
      match result with
      | .Err _ => ¬Dimensions encoding steps literals hints limits
      | .Ok _ => Dimensions encoding steps literals hints limits := by
  simp only [rup.admit.dimensions, cnf.Cnf.impl.formula, formula.Formula.impl.atoms,
    formula.Formula.impl.nodes, cnf.Cnf.impl.variables, cnf.Cnf.impl.ends, cnf.Cnf.impl.literals,
    error.bound, bind_tc_ok]
  by_cases atoms : encoding.formula.atoms > limits.atoms
  · simp only [if_pos atoms, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, fun valid => (not_le_of_gt atoms) valid.atoms⟩
  · simp only [if_neg atoms, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases nodes : Slice.len encoding.formula.nodes > limits.nodes
    · simp only [if_pos nodes, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, fun valid => (not_le_of_gt nodes) valid.nodes⟩
    · simp only [if_neg nodes, bind_tc_ok]
      by_cases count : encoding.«variables» > limits.cells
      · simp only [if_pos count, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, fun valid => (not_le_of_gt count) valid.count⟩
      · simp only [if_neg count, bind_tc_ok]
        by_cases baseEnds : Slice.len encoding.ends > limits.cells
        · simp only [if_pos baseEnds, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨_, rfl, fun valid => (not_le_of_gt baseEnds) valid.baseEnds⟩
        · simp only [if_neg baseEnds, bind_tc_ok]
          by_cases baseLiterals : Slice.len encoding.literals > limits.cells
          · simp only [if_pos baseLiterals, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
            exact ⟨_, rfl, fun valid => (not_le_of_gt baseLiterals) valid.baseLiterals⟩
          · simp only [if_neg baseLiterals, bind_tc_ok]
            by_cases stepsBound : steps > limits.cells
            · simp only [if_pos stepsBound, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
              exact ⟨_, rfl, fun valid => (not_le_of_gt stepsBound) valid.steps⟩
            · simp only [if_neg stepsBound, bind_tc_ok]
              by_cases literalsBound : literals > limits.cells
              · simp only [if_pos literalsBound, bind_tc_ok,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from]
                exact ⟨_, rfl, fun valid => (not_le_of_gt literalsBound) valid.literals⟩
              · simp only [if_neg literalsBound, bind_tc_ok]
                by_cases hintsBound : hints > limits.cells
                · simp only [if_pos hintsBound, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from]
                  exact ⟨_, rfl, fun valid => (not_le_of_gt hintsBound) valid.hints⟩
                · simp only [if_neg hintsBound, bind_tc_ok]
                  have addition := Std.Usize.checked_add_bv_spec (Slice.len encoding.ends) steps
                  cases sum : Std.Usize.checked_add (Slice.len encoding.ends) steps with
                  | none =>
                    simp only [sum] at addition
                    simp only [lift, bind_tc_ok]
                    refine ⟨_, rfl, ?_⟩
                    intro valid
                    have := valid.clauses
                    scalar_tac
                  | some clauses =>
                    simp only [sum] at addition
                    simp only [lift, bind_tc_ok]
                    by_cases clauseBound : clauses > limits.cells
                    · simp only [if_pos clauseBound]
                      refine ⟨_, rfl, ?_⟩
                      intro valid
                      have := valid.clauses
                      scalar_tac
                    · simp only [if_neg clauseBound]
                      refine ⟨_, rfl, le_of_not_gt atoms, le_of_not_gt nodes, le_of_not_gt count,
                        le_of_not_gt baseEnds, le_of_not_gt baseLiterals, le_of_not_gt stepsBound,
                        le_of_not_gt literalsBound, le_of_not_gt hintsBound, ?_⟩
                      have := le_of_not_gt clauseBound
                      scalar_tac

theorem end_run (step : Std.Usize) (table : rup.RupTable) (start stop length : Std.Usize) :
    ∃ result, rup.admit.end step table start stop length = ok result ∧
      match result with
      | .Err _ => ¬(start.val ≤ stop.val ∧ stop.val ≤ length.val)
      | .Ok _ => start.val ≤ stop.val ∧ stop.val ≤ length.val := by
  rw [rup.admit.end]
  by_cases backwards : stop < start
  · simp only [if_pos backwards]
    exact ⟨_, rfl, fun valid => (not_le_of_gt backwards) valid.1⟩
  · simp only [if_neg backwards]
    by_cases beyond : stop > length
    · simp only [if_pos beyond]
      exact ⟨_, rfl, fun valid => (not_le_of_gt beyond) valid.2⟩
    · simp only [if_neg beyond]
      exact ⟨_, rfl, le_of_not_gt backwards, le_of_not_gt beyond⟩

theorem tail_run (table : rup.RupTable) (stop length : Std.Usize) :
    ∃ result, rup.admit.tail table stop length = ok result ∧
      match result with
      | .Err _ => stop ≠ length
      | .Ok _ => stop = length := by
  rw [rup.admit.tail]
  by_cases same : stop = length
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, trivial⟩
  · have different : (stop != length) = true := by simpa using same
    simp only [different, ite_true]
    exact ⟨_, rfl, same⟩

theorem storage_run (buffer : rup.RupBuffer) (required available : Std.Usize) :
    ∃ result, rup.admit.storage buffer required available = ok result ∧
      match result with
      | .Err _ => available.val < required.val
      | .Ok _ => required.val ≤ available.val := by
  rw [rup.admit.storage]
  by_cases short : available < required
  · simp only [if_pos short]
    exact ⟨_, rfl, short⟩
  · simp only [if_neg short]
    exact ⟨_, rfl, le_of_not_gt short⟩

structure ReplayReady (proof : rup.RupProof) (assumptionCount assignmentCount trailCount : Std.Usize)
    (limits : error.Limits) : Prop where
  dimensions : Dimensions proof.encoding (Slice.len proof.steps) (Slice.len proof.literals) (Slice.len proof.hints) limits
  assumptions : assumptionCount = proof.encoding.formula.atoms
  assignments : proof.encoding.«variables».val ≤ assignmentCount.val
  trail : proof.encoding.«variables».val ≤ trailCount.val

theorem replay_admit (proof : rup.RupProof) (assumptions assignments trail : Std.Usize) (limits : error.Limits) :
    ∃ result, rup.admit.replay proof assumptions assignments trail limits = ok result ∧
      match result with
      | .Err _ => ¬ReplayReady proof assumptions assignments trail limits
      | .Ok _ => ReplayReady proof assumptions assignments trail limits := by
  obtain ⟨result, admitted, dimensions⟩ := dimensions_run proof.encoding
    (Slice.len proof.steps) (Slice.len proof.literals) (Slice.len proof.hints) limits
  rw [rup.admit.replay, admitted]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      rup.RupError.Insts.CoreConvertFromRefusal.from]
    exact ⟨_, rfl, fun valid => dimensions valid.dimensions⟩
  | Ok value =>
    cases value
    simp only [cnf.Cnf.impl.formula, formula.Formula.impl.atoms, cnf.Cnf.impl.variables, bind_tc_ok]
    by_cases same : assumptions = proof.encoding.formula.atoms
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
      obtain ⟨result, checked, capacity⟩ := storage_run .Assignments proof.encoding.«variables» assignments
      rw [checked]
      simp only [bind_tc_ok]
      cases result with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, fun valid => (not_le_of_gt capacity) valid.assignments⟩
      | Ok value =>
        cases value
        obtain ⟨result, checked, trailCapacity⟩ := storage_run .Trail proof.encoding.«variables» trail
        refine ⟨result, checked, ?_⟩
        cases result with
        | Err error => exact fun valid => (not_le_of_gt trailCapacity) valid.trail
        | Ok value => exact ⟨dimensions, rfl, capacity, trailCapacity⟩
    · have different : (assumptions != proof.encoding.formula.atoms) = true := by simpa using same
      simp only [different, ite_true, core.convert.IntoFrom.into,
        rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok]
      exact ⟨_, rfl, fun valid => same valid.assumptions⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.dimensions_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.dimensions_run

/-- info: 'Intuit.Rup.end_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.end_run

/-- info: 'Intuit.Rup.tail_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.tail_run

/-- info: 'Intuit.Rup.storage_run' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.storage_run

/-- info: 'Intuit.Rup.replay_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.replay_admit
