import Intuit.Dense.AdmissionScans

/-! Public admission retains complete tables and charges their exact combined length. -/

namespace Intuit.Dense.Admission

open Aeneas Aeneas.Std Result WP intuit

structure TablesValid (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) : Prop where
  exclusionsLength : excluded.val.length = layout.signatures.val
  reasonsLength : cases.val.length = layout.cases.val
  exclusions : RowsValid excluded none (ExclusionValid layout.subject.query.formula) excluded.val.length
  reasons : RowsValid cases .Conclusion (ReasonValid layout.subject.query.model.frame.worlds.val) cases.val.length

def Inputs (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) : Prop :=
  InputsReady layout.subject limits ∧ excluded.val.length ≤ limits.cells.val ∧ cases.val.length ≤ limits.cells.val

def BudgetOutcome (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) :
    core.result.Result error.Budget dense.error.DenseError → Prop
  | .Err (.Rejected _) => Inputs layout excluded cases limits ∧ ¬TablesValid layout excluded cases
  | .Err (.Refused refusal) => ¬Inputs layout excluded cases limits ∨
      (refusal = workRefusal ∧ limits.work.val < excluded.val.length + cases.val.length)
  | .Ok budget => Inputs layout excluded cases limits ∧ TablesValid layout excluded cases ∧
      budget.remaining.val + excluded.val.length + cases.val.length = limits.work.val

theorem budget_run (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) :
    ∃ result, dense.admit.certificate layout excluded cases limits = ok result ∧
      BudgetOutcome layout excluded cases limits result := by
  simp only [dense.admit.certificate, dense.DenseLayout.impl.subject, bind_tc_ok]
  obtain ⟨input, inputRun, inputOutcome⟩ := preflight layout.subject limits
  rw [inputRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases input with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      dense.error.DenseError.Insts.CoreConvertFromRefusal.from]
    exact ⟨_, rfl, Or.inl (fun ready => inputOutcome ready.1)⟩
  | Ok value =>
    by_cases excludedLarge : Slice.len excluded > limits.cells
    · simp only [error.bound, if_pos excludedLarge, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        dense.error.DenseError.Insts.CoreConvertFromRefusal.from]
      exact ⟨_, rfl, Or.inl (fun ready => (not_le_of_gt excludedLarge) ready.2.1)⟩
    · simp only [error.bound, if_neg excludedLarge, bind_tc_ok]
      by_cases casesLarge : Slice.len cases > limits.cells
      · simp only [if_pos casesLarge, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          dense.error.DenseError.Insts.CoreConvertFromRefusal.from]
        exact ⟨_, rfl, Or.inl (fun ready => (not_le_of_gt casesLarge) ready.2.2)⟩
      · simp only [if_neg casesLarge, bind_tc_ok,
          dense.DenseLayout.impl.signatures, length_run]
        have ready : Inputs layout excluded cases limits := ⟨inputOutcome, le_of_not_gt excludedLarge, le_of_not_gt casesLarge⟩
        by_cases excludedLength : Slice.len excluded = layout.signatures
        · simp only [if_pos excludedLength, bind_tc_ok,
            dense.DenseLayout.impl.cases]
          by_cases casesLength : Slice.len cases = layout.cases
          · simp only [if_pos casesLength, bind_tc_ok,
              frontier.FrontierQuery.impl.query, query.Query.impl.formula]
            obtain ⟨first, firstRun, firstOutcome⟩ := exclusions_run layout.subject.query.formula excluded ⟨limits.work⟩
            dsimp only at firstOutcome
            rw [firstRun]
            simp only [bind_tc_ok]
            cases first with
            | Err failure =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
              cases failure with
              | Rejected rejection => exact ⟨_, rfl, ready, fun valid => firstOutcome valid.exclusions⟩
              | Refused refusal => exact ⟨_, rfl, Or.inr ⟨firstOutcome.1, by have := firstOutcome.2; omega⟩⟩
            | Ok rest =>
              simp only [query.Query.impl.model, model.Model.impl.frame, frame.Frame.impl.worlds, bind_tc_ok]
              obtain ⟨last, lastRun, lastOutcome⟩ := reasons_run layout.subject.query.model.frame.worlds cases rest
              rw [lastRun]
              cases last with
              | Err failure =>
                cases failure with
                | Rejected rejection => exact ⟨_, rfl, ready, fun valid => lastOutcome valid.reasons⟩
                | Refused refusal =>
                  exact ⟨_, rfl, Or.inr ⟨lastOutcome.1, by have := lastOutcome.2; have := firstOutcome.1; omega⟩⟩
              | Ok budget =>
                exact ⟨_, rfl, ready, ⟨congrArg (fun u : Std.Usize => u.val) excludedLength,
                  congrArg (fun u : Std.Usize => u.val) casesLength, firstOutcome.2, lastOutcome.2⟩,
                  by have := firstOutcome.1; have := lastOutcome.1; omega⟩
          · simp only [if_neg casesLength, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              dense.error.DenseError.Insts.CoreConvertFromDenseRejection.from]
            exact ⟨_, rfl, ready, fun valid => casesLength (UScalar.eq_of_val_eq valid.reasonsLength)⟩
        · simp only [if_neg excludedLength, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            dense.error.DenseError.Insts.CoreConvertFromDenseRejection.from]
          exact ⟨_, rfl, ready, fun valid => excludedLength (UScalar.eq_of_val_eq valid.exclusionsLength)⟩

def Outcome (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) :
    core.result.Result dense.certificate.DenseCertificate dense.error.DenseError → Prop
  | .Err (.Rejected _) => Inputs layout excluded cases limits ∧ ¬TablesValid layout excluded cases
  | .Err (.Refused refusal) => ¬Inputs layout excluded cases limits ∨
      (refusal = workRefusal ∧ limits.work.val < excluded.val.length + cases.val.length)
  | .Ok admitted => Inputs layout excluded cases limits ∧ TablesValid layout excluded cases ∧
      excluded.val.length + cases.val.length ≤ limits.work.val ∧
      admitted.layout = layout ∧ admitted.exclusions = excluded ∧ admitted.reasons = cases ∧
      admitted.admission_work.val = excluded.val.length + cases.val.length

theorem run (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) :
    ∃ result, dense.certificate.DenseLayout.certificate layout excluded cases limits = ok result ∧
      Outcome layout excluded cases limits result := by
  rw [dense.certificate.DenseLayout.certificate]
  obtain ⟨result, actual, outcome⟩ := budget_run layout excluded cases limits
  rw [actual]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    cases failure <;> exact ⟨_, rfl, outcome⟩
  | Ok budget =>
    simp only [bind_tc_ok]
    obtain ⟨ready, valid, charged⟩ := outcome
    obtain ⟨used, subtracted, difference⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := limits.work) (y := budget.remaining) (by scalar_tac))
    rw [subtracted]
    simp only [bind_tc_ok]
    exact ⟨_, rfl, ready, valid, by omega, rfl, rfl, rfl, by change used.val = _; have := difference.1; omega⟩

theorem extraction_root (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) :
    intuit_dense_certificate_extraction_root layout excluded cases limits =
      dense.certificate.DenseLayout.certificate layout excluded cases limits := rfl

theorem returned (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits)
    (admitted : dense.certificate.DenseCertificate)
    (accepted : dense.certificate.DenseLayout.certificate layout excluded cases limits = ok (.Ok admitted)) :
    Inputs layout excluded cases limits ∧ TablesValid layout excluded cases ∧
      excluded.val.length + cases.val.length ≤ limits.work.val ∧
      admitted.layout = layout ∧ admitted.exclusions = excluded ∧ admitted.reasons = cases ∧
      admitted.admission_work.val = excluded.val.length + cases.val.length := by
  obtain ⟨result, actual, outcome⟩ := run layout excluded cases limits
  rw [accepted] at actual
  cases actual
  exact outcome

theorem accept_iff (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) :
    (∃ admitted, intuit_dense_certificate_extraction_root layout excluded cases limits = ok (.Ok admitted)) ↔
      Inputs layout excluded cases limits ∧ TablesValid layout excluded cases ∧
      excluded.val.length + cases.val.length ≤ limits.work.val := by
  rw [extraction_root]
  constructor
  · rintro ⟨admitted, accepted⟩
    obtain ⟨ready, valid, work, _⟩ := returned layout excluded cases limits admitted accepted
    exact ⟨ready, valid, work⟩
  · rintro ⟨ready, valid, work⟩
    obtain ⟨result, actual, outcome⟩ := run layout excluded cases limits
    cases result with
    | Ok admitted => exact ⟨admitted, actual⟩
    | Err failure =>
      cases failure with
      | Rejected _ => exact False.elim (outcome.2 valid)
      | Refused _ =>
        rcases outcome with bad | bad
        · exact False.elim (bad ready)
        · exact False.elim (not_lt_of_ge work bad.2)

theorem getters (admitted : dense.certificate.DenseCertificate) :
    dense.certificate.DenseCertificate.impl.layout admitted = ok admitted.layout ∧
      dense.certificate.DenseCertificate.impl.exclusions admitted = ok admitted.exclusions ∧
      dense.certificate.DenseCertificate.impl.reasons admitted = ok admitted.reasons ∧
      dense.certificate.DenseCertificate.impl.admission_work admitted = ok admitted.admission_work ∧
      intuit_dense_certificate_layout_extraction_root admitted = ok admitted.layout ∧
      intuit_dense_exclusions_extraction_root admitted = ok admitted.exclusions ∧
      intuit_dense_reasons_extraction_root admitted = ok admitted.reasons ∧
      intuit_dense_admission_work_extraction_root admitted = ok admitted.admission_work :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Intuit.Dense.Admission

/-- info: 'Intuit.Dense.Admission.budget_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.budget_run

/-- info: 'Intuit.Dense.Admission.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.run

/-- info: 'Intuit.Dense.Admission.extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.extraction_root

/-- info: 'Intuit.Dense.Admission.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.returned

/-- info: 'Intuit.Dense.Admission.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.accept_iff

/-- info: 'Intuit.Dense.Admission.getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.getters
