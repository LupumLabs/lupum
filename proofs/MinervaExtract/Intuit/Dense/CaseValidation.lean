import Intuit.Dense.CaseCoverage

/-! Preflight refusals precede writes; successful receipts retain the exact exclusions and requested claim. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result WP intuit

def firstFailure (certificate : dense.certificate.DenseCertificate) (reconstruction scratch : Slice Bool)
    (limits : error.Limits) : Option error.Refusal :=
  match Reconstruct.inputFailure certificate.layout.subject limits with
  | some refusal => some refusal
  | none =>
    if Slice.len certificate.exclusions > limits.cells then some (.Budget .Cells)
    else if Slice.len certificate.reasons > limits.cells then some (.Budget .Cells)
    else if certificate.layout.subject.query.cells > limits.cells then some (.Budget .Cells)
    else if Slice.len reconstruction < certificate.layout.subject.query.cells then
      some (.Storage certificate.layout.subject.query.cells (Slice.len reconstruction))
    else if Slice.len scratch < Slice.len certificate.layout.subject.query.formula.nodes then
      some (.Storage (Slice.len certificate.layout.subject.query.formula.nodes) (Slice.len scratch))
    else none

def ValidationOutcome (source : dense.exclusions.DenseExclusions) (claim : dense.universal.DenseClaim)
    (law : Prop) (reconstruction scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result (Option dense.universal.DenseConclusion) error.Refusal × Slice Bool × Slice Bool) : Prop :=
  Preserves reconstruction pair.2.1 0 (required source.certificate.layout) ∧
    Preserves scratch pair.2.2 0 (nodes source.certificate.layout) ∧
    match pair.1 with
    | .Err refusal =>
      (firstFailure source.certificate reconstruction scratch limits = some refusal ∧
        pair.2.1 = reconstruction ∧ pair.2.2 = scratch) ∨
      (firstFailure source.certificate reconstruction scratch limits = none ∧
        refusal = workRefusal ∧ limits.work.val < scanWork source.certificate.layout)
    | .Ok none => firstFailure source.certificate reconstruction scratch limits = none ∧ ¬law
    | .Ok (some receipt) => firstFailure source.certificate reconstruction scratch limits = none ∧ law ∧
      receipt.exclusions = source ∧ receipt.claim = claim ∧ receipt.work.val ≤ scanWork source.certificate.layout ∧
      ∃ rest, dense.universal.scan source.certificate.layout source.certificate.exclusions
        source.certificate.reasons claim reconstruction scratch ⟨limits.work⟩ = ok (.Ok (true, rest), pair.2.1, pair.2.2) ∧
        receipt.work.val + rest.remaining.val = limits.work.val

theorem validate_run (source : dense.exclusions.DenseExclusions)
    (basis : Exclusions.Basis source.certificate.layout)
    (valid : Admission.TablesValid source.certificate.layout source.certificate.exclusions source.certificate.reasons)
    (claim : dense.universal.DenseClaim) (reconstruction scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, intuit_dense_validate_cases_extraction_root source claim reconstruction scratch limits = ok pair ∧
      ValidationOutcome source claim
        (∀ i, Slot source.certificate.layout.subject basis.checked
          (Admission.semantic source.certificate.layout basis.checked basis.sized
            source.certificate.exclusions source.certificate.reasons valid) claim i)
        reconstruction scratch limits pair := by
  simp only [intuit_dense_validate_cases_extraction_root, dense.universal.DenseExclusions.validate_cases,
    dense.exclusions.DenseExclusions.impl.certificate, dense.certificate.DenseCertificate.impl.layout,
    dense.DenseLayout.impl.subject, Reconstruct.preflight_first, bind_tc_ok]
  cases input : Reconstruct.inputFailure source.certificate.layout.subject limits with
  | some refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, preserves_refl _ _ _, preserves_refl _ _ _, Or.inl ⟨by simp [firstFailure, input], rfl, rfl⟩⟩
  | none =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      dense.certificate.DenseCertificate.impl.exclusions, dense.certificate.DenseCertificate.impl.reasons,
      frontier.FrontierQuery.impl.query, query.Query.required_cells, query.Query.impl.formula,
      formula.Formula.impl.nodes, error.bound, dense.universal.storage]
    by_cases excludedLarge : Slice.len source.certificate.exclusions > limits.cells
    · simp only [excludedLarge, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact ⟨_, rfl, preserves_refl _ _ _, preserves_refl _ _ _, Or.inl ⟨by simp [firstFailure, input, excludedLarge], rfl, rfl⟩⟩
    · simp only [excludedLarge, ite_false, bind_tc_ok]
      by_cases reasonsLarge : Slice.len source.certificate.reasons > limits.cells
      · simp only [reasonsLarge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        exact ⟨_, rfl, preserves_refl _ _ _, preserves_refl _ _ _, Or.inl ⟨by simp [firstFailure, input, excludedLarge, reasonsLarge], rfl, rfl⟩⟩
      · simp only [reasonsLarge, ite_false, bind_tc_ok]
        by_cases cellsLarge : source.certificate.layout.subject.query.cells > limits.cells
        · simp only [cellsLarge, ite_true, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
          exact ⟨_, rfl, preserves_refl _ _ _, preserves_refl _ _ _, Or.inl ⟨by simp [firstFailure, input, excludedLarge, reasonsLarge, cellsLarge], rfl, rfl⟩⟩
        · simp only [cellsLarge, ite_false, bind_tc_ok]
          by_cases short : Slice.len reconstruction < source.certificate.layout.subject.query.cells
          · simp only [short, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
            exact ⟨_, rfl, preserves_refl _ _ _, preserves_refl _ _ _, Or.inl ⟨by simp [firstFailure, input, excludedLarge, reasonsLarge, cellsLarge, short], rfl, rfl⟩⟩
          · simp only [short, ite_false, bind_tc_ok]
            by_cases scratchShort : Slice.len scratch < Slice.len source.certificate.layout.subject.query.formula.nodes
            · simp only [scratchShort, ite_true, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
              exact ⟨_, rfl, preserves_refl _ _ _, preserves_refl _ _ _, Or.inl ⟨by simp [firstFailure, input, excludedLarge, reasonsLarge, cellsLarge, short, scratchShort], rfl, rfl⟩⟩
            · simp only [scratchShort, ite_false, bind_tc_ok]
              have ready : firstFailure source.certificate reconstruction scratch limits = none := by
                simp [firstFailure, input, excludedLarge, reasonsLarge, cellsLarge, short, scratchShort]
              obtain ⟨⟨result, after, scratchAfter⟩, actual, framed, scratchFrame, outcome⟩ :=
                admitted_scan source.certificate basis valid claim reconstruction scratch
                  (le_of_not_gt short) (le_of_not_gt scratchShort) ⟨limits.work⟩
              rw [actual]
              simp only [bind_tc_ok, uncurry_apply_pair]
              cases result with
              | Err refusal =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from, bind_tc_ok]
                exact ⟨_, rfl, framed, scratchFrame, Or.inr ⟨ready, outcome⟩⟩
              | Ok pair =>
                rcases pair with ⟨flag, rest⟩
                have remaining : rest.remaining.val ≤ limits.work.val := outcome.1.1
                have bounded : limits.work.val ≤ rest.remaining.val + scanWork source.certificate.layout := outcome.1.2
                cases flag with
                | false =>
                  exact ⟨_, rfl, framed, scratchFrame, ready, fun covered => Bool.false_ne_true (outcome.2.mpr covered)⟩
                | true =>
                  change ∃ pair, (do
                    let used ← limits.work - rest.remaining
                    ok (core.result.Result.Ok (E := error.Refusal)
                      (some (⟨source, claim, used⟩ : dense.universal.DenseConclusion)), after, scratchAfter)) = ok pair ∧ _
                  obtain ⟨used, subtracted, difference⟩ := spec_imp_exists
                    (Std.Usize.sub_spec (x := limits.work) (y := rest.remaining) (by scalar_tac))
                  rw [subtracted]
                  simp only [bind_tc_ok]
                  have difference : used.val = limits.work.val - rest.remaining.val := difference.1
                  exact ⟨_, rfl, framed, scratchFrame, ready, outcome.2.mp rfl, rfl, rfl,
                    by change used.val ≤ _; omega, rest, actual, by change used.val + _ = _; omega⟩

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.validate_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.validate_run
