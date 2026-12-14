import Intuit.Dense.AdmissionRows

/-! Both immutable table scans share one work allowance and inspect every row. -/

namespace Intuit.Dense.Admission

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def RowsValid {α : Type} (entries : Slice α) (fallback : α) (valid : α → Prop) (stop : ℕ) : Prop :=
  ∀ index < stop, valid (entries.val.getD index fallback)

def ScanOutcome (valid : Prop) (work size : ℕ) :
    core.result.Result error.Budget dense.error.DenseError → Prop
  | .Err (.Rejected _) => ¬valid
  | .Err (.Refused refusal) => refusal = workRefusal ∧ work < size
  | .Ok budget => budget.remaining.val + size = work ∧ valid

theorem exclusions_run (dag : formula.Formula) (entries : Exclusions) (initial : error.Budget) :
    ∃ result, dense.admit.exclusions dag entries initial = ok result ∧
      ScanOutcome (RowsValid entries none (ExclusionValid dag) entries.val.length)
        initial.remaining.val entries.val.length result := by
  unfold dense.admit.exclusions dense.admit.exclusions_loop
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ entries.val.length ∧ state.1.remaining.val + state.2.val = initial.remaining.val ∧
      RowsValid entries none (ExclusionValid dag) state.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => entries.val.length - state.2.val)
  · rintro ⟨budget, position⟩ ⟨bound, spent, checked⟩
    dsimp at bound spent checked ⊢
    rw [dense.admit.exclusions_loop.body]
    by_cases inside : position < Slice.len entries
    · have before : position.val < entries.val.length := inside
      simp only [if_pos inside]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          dense.error.DenseError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
        exact ⟨cost.1, by omega⟩
      | Ok rest =>
        rw [slice_index entries position none before]
        simp only [bind_tc_ok]
        obtain ⟨row, rowRun, rowValid⟩ := exclusion_run dag position (entries.val.getD position.val none)
        rw [rowRun]
        simp only [bind_tc_ok]
        cases row with
        | Err rejection =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            dense.error.DenseError.Insts.CoreConvertFromDenseRejection.from, bind_tc_ok, spec_ok]
          exact fun valid => rowValid (valid position.val before)
        | Ok value =>
          obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq entries; scalar_tac))
          have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
          rw [advanced]
          simp only [bind_tc_ok, spec_ok]
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro index beforeNext
          by_cases earlier : index < position.val
          · exact checked index earlier
          · have same : index = position.val := by omega
            simpa only [same, RowOutcome] using rowValid
    · have last : position.val = entries.val.length := by change ¬position.val < entries.val.length at inside; omega
      simp only [if_neg inside, spec_ok]
      exact ⟨by omega, by simpa only [last] using checked⟩
  · exact ⟨by simp, by simp, fun _ impossible => by cases impossible⟩

theorem reasons_run (worlds : Std.Usize) (entries : Reasons) (initial : error.Budget) :
    ∃ result, dense.admit.reasons worlds entries initial = ok result ∧
      ScanOutcome (RowsValid entries .Conclusion (ReasonValid worlds.val) entries.val.length)
        initial.remaining.val entries.val.length result := by
  unfold dense.admit.reasons dense.admit.reasons_loop
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ entries.val.length ∧ state.1.remaining.val + state.2.val = initial.remaining.val ∧
      RowsValid entries .Conclusion (ReasonValid worlds.val) state.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => entries.val.length - state.2.val)
  · rintro ⟨budget, position⟩ ⟨bound, spent, checked⟩
    dsimp at bound spent checked ⊢
    rw [dense.admit.reasons_loop.body]
    by_cases inside : position < Slice.len entries
    · have before : position.val < entries.val.length := inside
      simp only [if_pos inside]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          dense.error.DenseError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
        exact ⟨cost.1, by omega⟩
      | Ok rest =>
        rw [slice_index entries position .Conclusion before]
        simp only [bind_tc_ok]
        obtain ⟨row, rowRun, rowValid⟩ := reason_run worlds position (entries.val.getD position.val .Conclusion)
        rw [rowRun]
        simp only [bind_tc_ok]
        cases row with
        | Err rejection =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            dense.error.DenseError.Insts.CoreConvertFromDenseRejection.from, bind_tc_ok, spec_ok]
          exact fun valid => rowValid (valid position.val before)
        | Ok value =>
          obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq entries; scalar_tac))
          have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
          rw [advanced]
          simp only [bind_tc_ok, spec_ok]
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro index beforeNext
          by_cases earlier : index < position.val
          · exact checked index earlier
          · have same : index = position.val := by omega
            simpa only [same, RowOutcome] using rowValid
    · have last : position.val = entries.val.length := by change ¬position.val < entries.val.length at inside; omega
      simp only [if_neg inside, spec_ok]
      exact ⟨by omega, by simpa only [last] using checked⟩
  · exact ⟨by simp, by simp, fun _ impossible => by cases impossible⟩

end Intuit.Dense.Admission

/-- info: 'Intuit.Dense.Admission.exclusions_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.exclusions_run

/-- info: 'Intuit.Dense.Admission.reasons_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.reasons_run
