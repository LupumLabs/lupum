import Intuit.Dense.ProfileImplications
import Intuit.Dense.ReconstructRefusal

/-! Complete profiles retain their layout; missing worlds and refusals remain distinct. -/

namespace Intuit.Dense.Profile

open Aeneas Aeneas.Std Result WP intuit

abbrev subject (rows : dense.reconstruct.DenseRows) := rows.assignment.layout.subject
abbrev work (rows : dense.reconstruct.DenseRows) := (dag rows).atoms.val + (dag rows).nodes.val.length

structure View (rows : dense.reconstruct.DenseRows) (world : Std.Usize) (signature : dense.access.DenseSignature) : Prop where
  layout : signature.layout = rows.assignment.layout
  valid : Access.ValidSignature signature
  atoms : ∀ atom, atom < (dag rows).atoms.val →
    signature.index.val.testBit atom = Intuit.Model.value (subject rows).query.model world.val atom
  implications : ∀ node, node < (dag rows).nodes.val.length →
    isImplication ((dag rows).nodes.val.getD node .Bottom) = true →
      signature.index.val.testBit (coordinate rows node) =
        rows.values.val.getD (node * (worlds rows).val + world.val) false

def BudgetOutcome (rows : dense.reconstruct.DenseRows) (world : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Option dense.access.DenseSignature × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = .Budget .Work ∧ world.val < (worlds rows).val ∧ budget.remaining.val < work rows
  | .Ok (none, rest) => (worlds rows).val ≤ world.val ∧ rest = budget
  | .Ok (some signature, rest) => world.val < (worlds rows).val ∧ View rows world signature ∧
      rest.remaining.val + work rows = budget.remaining.val

theorem budget_run (rows : dense.reconstruct.DenseRows)
    (matched : Matches (subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (subject rows))
    (storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (budget : error.Budget) :
    ∃ result, dense.profile.DenseRows.profile_with_budget rows world budget = ok result ∧
      BudgetOutcome rows world budget result := by
  simp only [dense.profile.DenseRows.profile_with_budget, dense.reconstruct.DenseRows.impl.assignment,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.impl.model, model.Model.impl.frame,
    frame.Frame.impl.worlds, bind_tc_ok]
  by_cases outside : (worlds rows).val ≤ world.val
  · have rawOutside : world ≥ worlds rows := outside
    simp only [rawOutside, ite_true]
    exact ⟨_, rfl, outside, rfl⟩
  · have inside : world.val < (worlds rows).val := by omega
    have rawInside : ¬world ≥ worlds rows := outside
    simp only [rawInside, ite_false]
    have width := Access.signature_width_bound matched
    have vocabulary : (dag rows).atoms.val = (subject rows).query.model.atoms.val :=
      congrArg (fun x : Std.Usize => x.val) checked.query.subject.vocabulary
    have modelStorage : (subject rows).query.model.values.val.length =
        (worlds rows).val * (subject rows).query.model.atoms.val := by
      change (subject rows).query.model.values.val.length =
        (subject rows).query.model.frame.worlds.val * (subject rows).query.model.atoms.val
      simpa only [checked.model] using checked.observation.model.2.1
    have atomWidth : (subject rows).query.model.atoms.val < Usize.numBits := by
      rw [← vocabulary]
      exact lt_of_le_of_lt (Nat.le_add_right _ _) width
    obtain ⟨atomResult, atomRun, atomOutcome⟩ := atoms (subject rows).query.model world budget modelStorage inside atomWidth
    rw [atomRun]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases atomResult with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, atomOutcome.1, inside, ?_⟩
      have := atomOutcome.2
      exact lt_of_lt_of_le this (by dsimp [work]; rw [vocabulary]; omega)
    | Ok pair =>
      rcases pair with ⟨initial, remaining⟩
      rcases atomOutcome with ⟨atomBound, atomBits, atomWork⟩
      dsimp only at atomBound atomBits atomWork
      simp only [bind_tc_ok, uncurry_apply_pair]
      obtain ⟨impResult, impRun, impOutcome⟩ := implications rows world initial remaining storage inside width
        (by rw [checked.query.subject.vocabulary]; exact atomBound)
      rw [impRun]
      simp only [bind_tc_ok]
      cases impResult with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        refine ⟨_, rfl, impOutcome.1, inside, ?_⟩
        have := impOutcome.2
        dsimp [work]
        omega
      | Ok pair =>
        rcases pair with ⟨encoded, rest⟩
        simp only [bind_tc_ok, uncurry_apply_pair]
        have bounded : encoded.val < rows.assignment.layout.signatures.val := by
          rw [matched.signatures]
          simpa only [coordinate, List.take_length, signatureBits, Intuit.Dense.implications] using impOutcome.1.1
        rw [Access.signature_selection]
        simp only [bounded, ite_true, bind_tc_ok]
        refine ⟨_, rfl, inside, ⟨rfl, ⟨matched, bounded⟩, ?_, impOutcome.1.2.2⟩, ?_⟩
        · intro atom ha
          exact (impOutcome.1.2.1 atom ha).trans (atomBits atom (by omega))
        · have used : rest.remaining.val + (dag rows).nodes.val.length = remaining.remaining.val := impOutcome.2
          dsimp [work]
          omega

def firstFailure (rows : dense.reconstruct.DenseRows) (world : Std.Usize) (limits : error.Limits) : Option error.Refusal :=
  match Reconstruct.inputFailure (subject rows) limits with
  | some refusal => some refusal
  | none =>
    if Slice.len rows.values > limits.cells then some (.Budget .Cells)
    else if (worlds rows).val ≤ world.val then none
    else if limits.work.val < work rows then some (.Budget .Work)
    else none

def Outcome (rows : dense.reconstruct.DenseRows) (world : Std.Usize) (limits : error.Limits)
    (result : core.result.Result (Option dense.access.DenseSignature) error.Refusal) : Prop :=
  match result with
  | .Err refusal => firstFailure rows world limits = some refusal
  | .Ok signature => firstFailure rows world limits = none ∧
      match signature with
      | none => (worlds rows).val ≤ world.val
      | some signature => world.val < (worlds rows).val ∧ View rows world signature

theorem extraction_root (rows : dense.reconstruct.DenseRows) (world : Std.Usize) (limits : error.Limits) :
    intuit_dense_profile_extraction_root rows world limits = dense.profile.DenseRows.profile rows world limits := rfl

theorem run (rows : dense.reconstruct.DenseRows)
    (matched : Matches (subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (subject rows))
    (storage : (dag rows).nodes.val.length * (worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (limits : error.Limits) :
    ∃ result, intuit_dense_profile_extraction_root rows world limits = ok result ∧ Outcome rows world limits result := by
  simp only [extraction_root, dense.profile.DenseRows.profile, dense.reconstruct.DenseRows.impl.assignment,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject, bind_tc_ok,
    Reconstruct.preflight_first]
  cases input : Reconstruct.inputFailure (subject rows) limits with
  | some refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, by simp only [Outcome, firstFailure, input]⟩
  | none =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      dense.reconstruct.DenseRows.impl.values, error.bound]
    by_cases cells : Slice.len rows.values > limits.cells
    · simp only [cells, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, by simp only [Outcome, firstFailure, input, cells, ite_true]⟩
    · simp only [cells, ite_false, bind_tc_ok]
      obtain ⟨result, actual, outcome⟩ := budget_run rows matched checked storage world ⟨limits.work⟩
      rw [actual]
      simp only [bind_tc_ok]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, by simp only [Outcome, firstFailure, input, cells, ite_false,
          not_le_of_gt outcome.2.1, outcome.2.2, ite_true, outcome.1]⟩
      | Ok pair =>
        rcases pair with ⟨signature, rest⟩
        cases signature with
        | none =>
          refine ⟨_, rfl, ?_, outcome.1⟩
          simp only [firstFailure, input, cells, ite_false, outcome.1, ite_true]
        | some signature =>
          have enough : ¬limits.work.val < work rows := by
            have used : rest.remaining.val + work rows = limits.work.val := outcome.2.2
            omega
          refine ⟨_, rfl, ?_, outcome.1, outcome.2.1⟩
          simp only [firstFailure, input, cells, ite_false, not_le_of_gt outcome.1, enough]

end Intuit.Dense.Profile

/-- info: 'Intuit.Dense.Profile.subject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.subject

/-- info: 'Intuit.Dense.Profile.work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.work

/-- info: 'Intuit.Dense.Profile.View' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.View

/-- info: 'Intuit.Dense.Profile.BudgetOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.BudgetOutcome

/-- info: 'Intuit.Dense.Profile.budget_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.budget_run

/-- info: 'Intuit.Dense.Profile.firstFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.firstFailure

/-- info: 'Intuit.Dense.Profile.Outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.Outcome

/-- info: 'Intuit.Dense.Profile.extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.extraction_root

/-- info: 'Intuit.Dense.Profile.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Profile.run
