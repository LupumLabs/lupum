import Intuit.Dense.ReconstructTable

/-! Only a successful complete reconstruction returns an immutable row view. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result WP intuit

abbrev required (selected : dense.access.DenseAssignment) := selected.layout.subject.query.cells
abbrev work (selected : dense.access.DenseAssignment) :=
  tableWork selected selected.layout.subject.query.formula.nodes.val.length

theorem required_cells (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    (required selected).val = selected.layout.subject.query.formula.nodes.val.length * (frame selected).worlds.val := by
  simpa only [checked.model, Presentation.rawModel] using checked.query.cells

structure View (selected : dense.access.DenseAssignment) (checked : Frontier.Query.Valid selected.layout.subject)
    (after : Slice Bool) (rows : dense.reconstruct.DenseRows) : Prop where
  assignment : rows.assignment = selected
  contents : rows.values.val = after.val.take (required selected).val
  length : rows.values.val.length = (required selected).val
  work : rows.work.val = work selected
  content : ∀ i w, rows.values.val.getD (i.val * (frame selected).worlds.val + w.val) false = values selected checked i w

def BudgetFailure (selected : dense.access.DenseAssignment) (scratch : Slice Bool) (budget : error.Budget)
    (after : Slice Bool) (refusal : error.Refusal) : Prop :=
  (scratch.val.length < (required selected).val ∧ after = scratch ∧
    refusal = .Storage (required selected) (Slice.len scratch)) ∨
  ((required selected).val ≤ scratch.val.length ∧ budget.remaining.val < work selected ∧ refusal = workRefusal)

def BudgetOutcome (selected : dense.access.DenseAssignment) (checked : Frontier.Query.Valid selected.layout.subject)
    (scratch : Slice Bool) (budget : error.Budget)
    (pair : core.result.Result (dense.reconstruct.DenseRows × error.Budget) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 (required selected).val ∧
    match pair.1 with
    | .Err refusal => BudgetFailure selected scratch budget pair.2 refusal
    | .Ok (rows, rest) => (required selected).val ≤ scratch.val.length ∧
        rest.remaining.val + work selected = budget.remaining.val ∧ View selected checked pair.2 rows

theorem budget_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (budget : error.Budget) :
    ∃ pair, dense.reconstruct.DenseAssignment.reconstruct_with_budget selected scratch budget = ok pair ∧
      BudgetOutcome selected checked scratch budget pair := by
  simp only [dense.reconstruct.DenseAssignment.reconstruct_with_budget,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.required_cells, bind_tc_ok]
  by_cases short : scratch.val.length < (required selected).val
  · have rawShort : Slice.len scratch < required selected := short
    simp only [rawShort, ite_true]
    exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨short, rfl, rfl⟩⟩
  · have fits : (required selected).val ≤ scratch.val.length := by omega
    have rawFits : ¬Slice.len scratch < required selected := short
    simp only [rawFits, ite_false]
    obtain ⟨⟨result, updated⟩, run, preserved, outcome⟩ := table_run selected valid checked scratch budget
      (by rw [←required_cells selected checked]; exact fits)
    rw [run]
    simp only [bind_tc_ok, uncurry_apply_pair]
    have preserved' : Preserves scratch updated 0 (required selected).val := by
      rw [required_cells selected checked]; exact preserved
    cases result with
    | Err refusal =>
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, preserved', Or.inr ⟨fits, outcome.2, outcome.1⟩⟩
    | Ok rest =>
      have capacity : (required selected).val ≤ updated.val.length := by rw [preserved.1]; exact fits
      obtain ⟨selectedPrefix, prefixRun, prefixValue⟩ := Access.slice_prefix updated (required selected) capacity
      obtain ⟨charged, chargeRun, chargeValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := budget.remaining) (y := rest.remaining) (by have := outcome.1; scalar_tac))
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, prefixRun, chargeRun]
      refine ⟨_, rfl, preserved', fits, outcome.1, rfl, prefixValue, ?_, ?_, ?_⟩
      · rw [prefixValue, List.length_take, Nat.min_eq_left capacity]
      · have := chargeValue.1
        have := outcome.1
        dsimp [work]
        omega
      · intro i w
        have inside : i.val * (frame selected).worlds.val + w.val < (required selected).val := by
          rw [required_cells selected checked]
          have := i.isLt; have := w.isLt; nlinarith
        rw [prefixValue]
        simpa only [List.getD, List.getElem?_take, inside, ite_true] using outcome.2 i w

def Ready (selected : dense.access.DenseAssignment) (limits : error.Limits) : Prop :=
  InputsReady selected.layout.subject limits ∧ (required selected).val ≤ limits.cells.val

def Outcome (selected : dense.access.DenseAssignment) (checked : Frontier.Query.Valid selected.layout.subject)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result dense.reconstruct.DenseRows error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 (required selected).val ∧
    match pair.1 with
    | .Err refusal => (¬Ready selected limits ∧ pair.2 = scratch) ∨
        (Ready selected limits ∧ BudgetFailure selected scratch ⟨limits.work⟩ pair.2 refusal)
    | .Ok rows => Ready selected limits ∧ (required selected).val ≤ scratch.val.length ∧
        work selected ≤ limits.work.val ∧ View selected checked pair.2 rows

theorem run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, dense.reconstruct.DenseAssignment.reconstruct selected scratch limits = ok pair ∧
      Outcome selected checked scratch limits pair := by
  obtain ⟨result, preflightRun, admitted⟩ := preflight selected.layout.subject limits
  simp only [dense.reconstruct.DenseAssignment.reconstruct, dense.access.DenseAssignment.impl.layout,
    dense.DenseLayout.impl.subject, bind_tc_ok, preflightRun, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨fun ready => admitted ready.1, rfl⟩⟩
  | Ok acceptedValue =>
    simp only [bind_tc_ok, frontier.FrontierQuery.impl.query, query.Query.required_cells, error.bound]
    by_cases tooMany : (required selected).val > limits.cells.val
    · have refused : required selected > limits.cells := tooMany
      simp only [refused, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨fun ready => by have := ready.2; omega, rfl⟩⟩
    · have fits : (required selected).val ≤ limits.cells.val := by omega
      have rawFits : ¬required selected > limits.cells := tooMany
      simp only [rawFits, ite_false, bind_tc_ok]
      obtain ⟨⟨result, updated⟩, run, preserved, outcome⟩ := budget_run selected valid checked scratch ⟨limits.work⟩
      rw [run]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases result with
      | Err refusal =>
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, preserved, Or.inr ⟨⟨admitted, fits⟩, outcome⟩⟩
      | Ok pair =>
        rcases pair with ⟨rows, rest⟩
        simp only [bind_tc_ok]
        exact ⟨_, rfl, preserved, ⟨admitted, fits⟩, outcome.1,
          by have charged : rest.remaining.val + work selected = limits.work.val := outcome.2.1
             omega, outcome.2.2⟩

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.required' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.required

/-- info: 'Intuit.Dense.Reconstruct.work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.work

/-- info: 'Intuit.Dense.Reconstruct.required_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.required_cells

/-- info: 'Intuit.Dense.Reconstruct.View' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.View

/-- info: 'Intuit.Dense.Reconstruct.BudgetFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.BudgetFailure

/-- info: 'Intuit.Dense.Reconstruct.BudgetOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.BudgetOutcome

/-- info: 'Intuit.Dense.Reconstruct.budget_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.budget_run

/-- info: 'Intuit.Dense.Reconstruct.Ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.Ready

/-- info: 'Intuit.Dense.Reconstruct.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.Outcome

/-- info: 'Intuit.Dense.Reconstruct.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.run
