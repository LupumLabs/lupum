import Intuit.Dense.Arithmetic

/-! Admission of the initial row precedes doubling; each doubling checks work first. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit intuit.error

theorem power_requires_initial_row (bits : Std.Usize) (budget : Budget) :
    dense.power bits 0#usize budget = ok (.Err (.Budget .Cells)) := by
  have excessive : 1#usize > 0#usize := by scalar_tac
  simp only [dense.power, bound, excessive, ite_true, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem power_step_work (bits cells rows bit : Std.Usize) (budget : Budget)
    (more : bit < bits) (empty : budget.remaining.val = 0) :
    dense.power_loop.body bits cells budget rows bit =
      ok (.done (.Err (.Budget .Work))) := by
  have zero : budget.remaining = 0#usize := by scalar_tac
  simp only [dense.power_loop.body, more, ite_true, Budget.spend,
    zero, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem power_step_overflow (bits cells rows bit : Std.Usize) (budget : Budget)
    (more : bit < bits) (available : 0 < budget.remaining.val)
    (overflow : Std.Usize.checked_mul rows 2#usize = none) :
    dense.power_loop.body bits cells budget rows bit =
      ok (.done (.Err .Overflow)) := by
  obtain ⟨result, run, outcome⟩ := spend budget
  cases result with
  | Err refusal => have empty := outcome.2; omega
  | Ok remaining =>
    simp only [dense.power_loop.body, more, ite_true, run,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, overflow, lift]

theorem power_step_cells (bits cells rows bit next : Std.Usize) (budget : Budget)
    (more : bit < bits) (available : 0 < budget.remaining.val)
    (representable : Std.Usize.checked_mul rows 2#usize = some next) (excessive : next > cells) :
    dense.power_loop.body bits cells budget rows bit =
      ok (.done (.Err (.Budget .Cells))) := by
  obtain ⟨result, run, outcome⟩ := spend budget
  cases result with
  | Err refusal => have empty := outcome.2; omega
  | Ok remaining =>
    simp only [dense.power_loop.body, more, ite_true, run,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, representable, lift,
      bound, excessive, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

end Intuit.Dense

/-- info: 'Intuit.Dense.power_requires_initial_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_requires_initial_row

/-- info: 'Intuit.Dense.power_step_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_step_work

/-- info: 'Intuit.Dense.power_step_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_step_overflow

/-- info: 'Intuit.Dense.power_step_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_step_cells
