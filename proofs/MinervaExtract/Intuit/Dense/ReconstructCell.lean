import Intuit.Dense.ReconstructMeaning
import Intuit.Dense.ReconstructWork

/-! A cell reads completed operands and writes only its own table coordinate. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

abbrev cellBody (selected : dense.access.DenseAssignment) (position ordinal : Std.Usize)
    (node : formula.Node) (table : Slice Bool) (budget : error.Budget) (pending world : Std.Usize) :=
  dense.reconstruct.row_loop.body
    selected.layout.subject.observation.reachability.rows.prefixes
    selected.layout.subject.observation.reachability.rows.entries
    selected.layout.subject.observation.reachability.frame.worlds
    selected.layout.subject.observation.reachability.frame.access
    selected.layout.subject.observation.atoms
    selected.layout.subject.observation.values
    selected.layout.subject.query.model.frame.worlds
    selected.layout.subject.query.model.frame.access
    selected.layout.subject.query.model.atoms
    selected.layout.subject.query.model.values
    selected.layout.subject.query.formula.atoms
    selected.layout.subject.query.formula.nodes
    selected.layout.subject.query.world
    selected.layout.subject.query.cells
    selected.layout.implications
    selected.layout.pending_worlds
    selected.layout.signature_bits
    selected.layout.assignment_bits
    selected.layout.signatures
    selected.layout.cases
    selected.layout.sizing_work
    selected.index
    position ordinal selected.layout.subject.query.model.frame.worlds
    selected.layout.subject.query.model.frame.access selected.layout.subject.query.model.atoms
    selected.layout.subject.query.model.values (headers selected)
    selected.layout.subject.query.model.frame.worlds node table budget pending world

def CellStep (selected : dense.access.DenseAssignment) (node : formula.Node) (table : Slice Bool)
    (budget : error.Budget) (position world : ℕ) (value : Bool) :
    ControlFlow (formula.Node × Slice Bool × error.Budget × Std.Usize × Std.Usize)
      (core.result.Result error.Budget error.Refusal × Slice Bool) → Prop
  | .done (.Err refusal, updated) =>
      refusal = workRefusal ∧ budget.remaining.val < cellWork selected node world ∧ updated = table
  | .done (.Ok _, _) => False
  | .cont (nextNode, updated, rest, nextPending, nextWorld) =>
      nextNode = node ∧ nextWorld.val = world + 1 ∧
      nextPending.val = pendingBefore selected (world + 1) ∧
      rest.remaining.val + cellWork selected node world = budget.remaining.val ∧
      updated = table.setAtNat (position * (frame selected).worlds.val + world) value

set_option maxHeartbeats 800000 in
theorem cell_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (node : formula.Node)
    (position ordinal pending world : Std.Usize)
    (hn : Intuit.Formula.NodeValid selected.layout.subject.observation.atoms.val position.val node)
    (impBound : isImplication node = true → ordinal.val < implications selected.layout.subject)
    (ordinalCount : ordinal.val = (selected.layout.subject.query.formula.nodes.val.take position.val).countP isImplication)
    (pendingCount : pending.val = pendingBefore selected world.val)
    (prior : Fin position.val → Fin (frame selected).worlds.val → Bool)
    (table : Slice Bool) (budget : error.Budget)
    (ht : (position.val + 1) * (frame selected).worlds.val ≤ table.val.length)
    (hw : world.val < (frame selected).worlds.val)
    (hp : Row.Prior table (frame selected).worlds.val position.val prior) :
    ∃ result, cellBody selected position ordinal node table budget pending world = ok result ∧
      CellStep selected node table budget position.val world.val
        (meaning selected checked position.val node hn prior ⟨world.val, hw⟩) result := by
  have retained : ({selected with layout := {selected.layout with subject :=
      {selected.layout.subject with query := {selected.layout.subject.query with
        model := Intuit.Presentation.rawModel selected.layout.subject.observation}}}}) = selected := by
    rw [←checked.model]
  rw [cellBody, dense.reconstruct.row_loop.body]
  simp only [checked.model, Intuit.Presentation.rawModel]
  simp only [retained]
  have more : world < (frame selected).worlds := hw
  simp only [more, ite_true]
  obtain ⟨result, spendRun, spent⟩ := spend budget
  rw [spendRun]
  simp only [bind_tc_ok]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    refine ⟨_, rfl, spent.1, ?_, rfl⟩
    dsimp [cellWork]
    omega
  | Ok rest =>
    have headerInside : world.val < (headers selected).val.length := by
      rw [headers_length selected checked]; exact hw
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      slice_index (headers selected) world ⟨0#usize, true⟩ headerInside]
    obtain ⟨nextWorld, worldRun, worldValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
    have nextValue : nextWorld.val = world.val + 1 := by simpa using worldValue
    have pendingBound : pending.val < Usize.max := by
      have count := List.countP_le_length (p := isPending) (l := (headers selected).val.take world.val)
      rw [List.length_take] at count
      have upper : (frame selected).worlds.val ≤ Usize.max := by scalar_tac
      dsimp [pendingBefore] at pendingCount
      omega
    obtain ⟨nextPending, pendingRun, pendingValue⟩ :=
      advance_pending ((headers selected).val.getD world.val ⟨0#usize, true⟩) pending pendingBound
    have pendingNext : nextPending.val = pendingBefore selected (world.val + 1) := by
      rw [pending_succ selected world.val headerInside, pendingValue, pendingCount]
    have pendingRun' : (if ¬((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted then
        pending + 1#usize else ok pending) = ok nextPending := by
      cases exhausted : ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted <;>
        simpa only [isPending, exhausted, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          not_true_eq_false, not_false_eq_true, ite_false, ite_true] using pendingRun
    have writeInside : position.val * (frame selected).worlds.val + world.val < table.val.length := by nlinarith
    cases node with
    | Atom atom =>
      simp only [atom_value _ world atom checked.observation.model.2.1 hw hn]
      simp only [bind_tc_ok, matrix_update_bind table (frame selected).worlds position world _ writeInside,
        pendingRun', worldRun, bind_tc_ok]
      exact ⟨_, rfl, rfl, nextValue, pendingNext, spent, rfl⟩
    | Bottom =>
      simp only [matrix_update_bind table (frame selected).worlds position world _ writeInside,
        pendingRun', worldRun, bind_tc_ok]
      exact ⟨_, rfl, rfl, nextValue, pendingNext, spent, rfl⟩
    | Top =>
      simp only [matrix_update_bind table (frame selected).worlds position world _ writeInside,
        pendingRun', worldRun, bind_tc_ok]
      exact ⟨_, rfl, rfl, nextValue, pendingNext, spent, rfl⟩
    | And left right =>
      have hl : left.val * (frame selected).worlds.val + world.val < table.val.length := by
        have := hn.1; nlinarith
      have hr : right.val * (frame selected).worlds.val + world.val < table.val.length := by
        have := hn.2; nlinarith
      simp only [matrix_index_bind table (frame selected).worlds left world hl,
        matrix_index table (frame selected).worlds right world hr]
      have hlv := hp ⟨left.val, hn.1⟩ ⟨world.val, hw⟩
      have hrv := hp ⟨right.val, hn.2⟩ ⟨world.val, hw⟩
      cases hv : table.val.getD (left.val * (frame selected).worlds.val + world.val) false <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok,
          matrix_update_bind table (frame selected).worlds position world _ writeInside, pendingRun', worldRun, bind_tc_ok]
      all_goals
        refine ⟨_, rfl, rfl, nextValue, pendingNext, spent, ?_⟩
        simp only [meaning, Intuit.Formula.instruction, Instruction.reconstruct]
        simp only [← hlv, ← hrv, hv, Bool.false_and, Bool.true_and]
    | Or left right =>
      have hl : left.val * (frame selected).worlds.val + world.val < table.val.length := by
        have := hn.1; nlinarith
      have hr : right.val * (frame selected).worlds.val + world.val < table.val.length := by
        have := hn.2; nlinarith
      simp only [matrix_index_bind table (frame selected).worlds left world hl,
        matrix_index table (frame selected).worlds right world hr]
      have hlv := hp ⟨left.val, hn.1⟩ ⟨world.val, hw⟩
      have hrv := hp ⟨right.val, hn.2⟩ ⟨world.val, hw⟩
      cases hv : table.val.getD (left.val * (frame selected).worlds.val + world.val) false <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, bind_tc_ok,
          matrix_update_bind table (frame selected).worlds position world _ writeInside, pendingRun', worldRun, bind_tc_ok]
      all_goals
        refine ⟨_, rfl, rfl, nextValue, pendingNext, spent, ?_⟩
        simp only [meaning, Intuit.Formula.instruction, Instruction.reconstruct]
        simp only [← hlv, ← hrv, hv, Bool.false_or, Bool.true_or]
    | Imp left right =>
      have coordinate := impBound rfl
      cases closed : ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted with
      | false =>
        have rowBound : pending.val < pendingWorlds selected.layout.subject := by
          rw [pendingCount]
          exact Access.pending_prefix_bound _ world headerInside closed
        simp only [closed, Bool.false_eq_true, not_false_eq_true, ite_true] at pendingRun' ⊢
        simp only [pending_run selected valid pending ordinal rowBound coordinate, bind_tc_ok,
          matrix_update_bind table (frame selected).worlds position world _ writeInside,
          pendingRun', worldRun, bind_tc_ok]
        refine ⟨_, rfl, rfl, nextValue, pendingNext, ?_, ?_⟩
        · simpa only [cellWork, isImplication, closed, Bool.true_and, Bool.false_eq_true, ite_false, Nat.add_zero] using spent
        · simp only [meaning, Intuit.Formula.instruction, Instruction.reconstruct,
            Presentation.boundaryImp, semantic_closed selected checked, closed, Bool.false_eq_true,
            ite_false, input_pending, pendingBit, pendingCount, ordinalCount]
      | true =>
        have hl : (left.val + 1) * (frame selected).worlds.val ≤ table.val.length := by
          have := hn.1; nlinarith
        have hr : (right.val + 1) * (frame selected).worlds.val ≤ table.val.length := by
          have := hn.2; nlinarith
        obtain ⟨result, run, outcome⟩ := future_run selected valid checked ordinal world left right table rest
          coordinate hw hl hr
        simp only [not_true_eq_false, ite_false, run, bind_tc_ok]
        cases result with
        | Err refusal =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          refine ⟨_, rfl, outcome.1, ?_, rfl⟩
          simp only [cellWork, isImplication, closed, Bool.and_self, ite_true]
          omega
        | Ok pair =>
          rcases pair with ⟨flag, remaining⟩
          simp only [bind_tc_ok, matrix_update_bind table (frame selected).worlds position world _ writeInside,
            worldRun, bind_tc_ok]
          refine ⟨_, rfl, rfl, nextValue, ?_, ?_, ?_⟩
          · rw [pending_succ selected world.val headerInside]
            simp only [isPending, closed, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]
            exact pendingCount
          · simp only [cellWork, isImplication, closed, Bool.and_self, ite_true]
            omega
          · congr 1
            apply Bool.eq_iff_iff.mpr
            rw [outcome.2, ordinalCount]
            exact future_meaning selected checked position.val left right hn prior table hp ⟨world.val, hw⟩ closed

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.cellBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.cellBody

/-- info: 'Intuit.Dense.Reconstruct.CellStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.CellStep

/-- info: 'Intuit.Dense.Reconstruct.cell_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.cell_run
