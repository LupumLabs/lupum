import Intuit.Dense.Access

/-! Generated boundary reads charge both prefixes from one allowance. -/

namespace Intuit.Dense.Access

open Aeneas Aeneas.Std Result WP intuit

def pendingWorld (prefixes : Slice rows.RowPrefix) (world : Std.Usize) : Bool :=
  decide (world.val < prefixes.val.length) && isPending (prefixes.val.getD world.val ⟨0#usize, true⟩)

theorem pending_prefix_bound (prefixes : Slice rows.RowPrefix) (world : Std.Usize)
    (inside : world.val < prefixes.val.length)
    (pending : (prefixes.val.getD world.val ⟨0#usize, true⟩).exhausted = false) :
    (prefixes.val.take world.val).countP isPending < prefixes.val.countP isPending := by
  have selected : isPending (prefixes.val[world.val]'inside) = true := by
    simpa [List.getD, inside, isPending] using congrArg (! ·) pending
  exact Ordinal.prefix_count_lt prefixes.val isPending ⟨⟨world.val, inside⟩, selected⟩

theorem assignment (selected : dense.access.DenseAssignment) (valid : ValidAssignment selected)
    (world node : Std.Usize) (limits : error.Limits) (ready : InputsReady selected.layout.subject limits) :
    dense.access.DenseAssignment.implication selected world node limits = ok
      (if pendingWorld selected.layout.subject.observation.reachability.rows.prefixes world &&
          implicationNode selected.layout.subject.query.formula.nodes node then
        if world.val + node.val ≤ limits.work.val then
          .Ok (some (selected.index.val.testBit
            ((selected.layout.subject.observation.reachability.rows.prefixes.val.take world.val).countP
              isPending * selected.layout.implications.val +
              (selected.layout.subject.query.formula.nodes.val.take node.val).countP isImplication)))
        else .Err (.Budget .Work)
      else .Ok none) := by
  simp only [dense.access.DenseAssignment.implication,
    preflight_ready selected.layout.subject limits ready, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, frontier.FrontierQuery.impl.observation,
    presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
    frontier.FrontierQuery.impl.query, query.Query.impl.formula, rows.Rows.worlds,
    rows.Rows.impl.prefixes, formula.Formula.impl.nodes]
  by_cases worldInside : world.val < selected.layout.subject.observation.reachability.rows.prefixes.val.length
  · have rawInside : ¬world ≥ Slice.len selected.layout.subject.observation.reachability.rows.prefixes := by
      simpa using Nat.not_le_of_lt worldInside
    simp only [rawInside, ite_false, Intuit.slice_index _ world ⟨0#usize, true⟩ worldInside, bind_tc_ok]
    cases exhausted : (selected.layout.subject.observation.reachability.rows.prefixes.val.getD world.val
        ⟨0#usize, true⟩).exhausted with
    | true =>
      simp only [pendingWorld, worldInside, decide_true, isPending, exhausted,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
    | false =>
      simp only [Bool.false_eq_true, ite_false, implication_node]
      simp only [pendingWorld, worldInside, decide_true, isPending, exhausted,
        Bool.not_false, Bool.true_and]
      by_cases chosen : implicationNode selected.layout.subject.query.formula.nodes node = true
      · simp only [chosen, ite_true]
        obtain ⟨nodeInside, _⟩ := implication_selected _ node chosen
        obtain ⟨rowPart, rowPartRun, rowPartValue⟩ :=
          slice_prefix selected.layout.subject.observation.reachability.rows.prefixes world (by omega)
        rw [rowPartRun]
        simp only [bind_tc_ok]
        obtain ⟨rowResult, rowRun, rowOutcome⟩ := count_pending rowPart ⟨limits.work⟩
        rw [rowRun]
        simp only [bind_tc_ok]
        have rowLength : rowPart.val.length = world.val := by rw [rowPartValue, List.length_take]; omega
        cases rowResult with
        | Err refusal =>
          obtain ⟨same, short⟩ := rowOutcome
          simp only [rowLength] at short
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, same, ite_true,
            if_neg (by omega : ¬world.val + node.val ≤ limits.work.val)]
        | Ok rowPair =>
          rcases rowPair with ⟨pending, rowBudget⟩
          obtain ⟨rowExact, rowWork⟩ := rowOutcome
          simp only [rowPartValue] at rowExact
          simp only [rowLength] at rowWork
          simp only [bind_tc_ok, uncurry_apply_pair]
          obtain ⟨nodePart, nodePartRun, nodePartValue⟩ :=
            slice_prefix selected.layout.subject.query.formula.nodes node (by omega)
          rw [nodePartRun]
          simp only [bind_tc_ok]
          obtain ⟨nodeResult, nodeRun, nodeOutcome⟩ := count_implications nodePart rowBudget
          rw [nodeRun]
          simp only [bind_tc_ok]
          have nodeLength : nodePart.val.length = node.val := by rw [nodePartValue, List.length_take]; omega
          cases nodeResult with
          | Err refusal =>
            obtain ⟨same, short⟩ := nodeOutcome
            simp only [nodeLength] at short
            simp only [bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, same, ite_true,
              if_neg (by omega : ¬world.val + node.val ≤ limits.work.val)]
          | Ok nodePair =>
            rcases nodePair with ⟨ordinal, finalBudget⟩
            obtain ⟨nodeExact, nodeWork⟩ := nodeOutcome
            simp only [nodePartValue] at nodeExact
            simp only [nodeLength] at nodeWork
            have fits : world.val + node.val ≤ limits.work.val := by omega
            have rowBound : pending.val < pendingWorlds selected.layout.subject := by
              rw [rowExact]
              exact pending_prefix_bound _ world worldInside exhausted
            have nodeBound : ordinal.val < implications selected.layout.subject := by
              rw [nodeExact]
              exact implication_prefix_bound _ node chosen
            have offsetBound := assignment_offset_bound valid.1 pending.val ordinal.val rowBound nodeBound
            have machineBound := coordinate_fits offsetBound
            obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists
              (Std.Usize.mul_spec (x := pending) (y := selected.layout.implications) (by scalar_tac))
            obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := base) (y := ordinal) (by scalar_tac))
            have offsetInside : offset.val < Usize.numBits := by scalar_tac
            simp only [bind_tc_ok, uncurry_apply_pair,
              baseRun, offsetRun, bit selected.index offset offsetInside, fits, ite_true]
            simp only [offsetValue, baseValue, rowExact, nodeExact]
      · simp [chosen]
  · have rawOutside : world ≥ Slice.len selected.layout.subject.observation.reachability.rows.prefixes := by
      simpa using Nat.le_of_not_gt worldInside
    simp [rawOutside, pendingWorld, worldInside]

theorem assignment_total (selected : dense.access.DenseAssignment) (valid : ValidAssignment selected)
    (world node : Std.Usize) (limits : error.Limits) :
    ∃ result, dense.access.DenseAssignment.implication selected world node limits = ok result := by
  obtain ⟨result, run, outcome⟩ := preflight selected.layout.subject limits
  cases result with
  | Err refusal =>
    refine ⟨.Err refusal, ?_⟩
    simp only [dense.access.DenseAssignment.implication, run, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | Ok value => exact ⟨_, assignment selected valid world node limits outcome⟩

end Intuit.Dense.Access

/-- info: 'Intuit.Dense.Access.pending_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.pending_prefix_bound
/-- info: 'Intuit.Dense.Access.assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment
/-- info: 'Intuit.Dense.Access.assignment_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_total
