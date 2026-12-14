import Minerva.Verification.Intuit.BoundaryFormula.Representation
import Intuit.Dense.Counts

/-! Sparse table slots retain their physical order and inclusive scan charge. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Counts

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem range_values {α : Type} (values : List α) (fallback : α) :
    (List.range values.length).map (fun i => values.getD i fallback) = values := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getD, hj]

theorem present_count (records : Records) :
    (presentIndices records).length = (recordValues records).countP Option.isSome := by
  rw [presentIndices, ← List.countP_eq_length_filter]
  have mapped := congrArg (List.countP Option.isSome)
    (range_values (recordValues records) none)
  simpa only [List.countP_map, Function.comp_def] using mapped

theorem present_increment (entry : Option dense.certificate.DenseExclusion)
    (count : Std.Usize) (bounded : count.val < Usize.max) :
    ∃ next : Std.Usize,
      (if core.option.Option.is_some entry then count + 1#usize else ok count) = ok next ∧
      next.val = count.val + if entry.isSome then 1 else 0 := by
  cases entry with
  | none => exact ⟨count, rfl, by simp⟩
  | some entry =>
    obtain ⟨next, run, value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
    exact ⟨next, run, by simpa using value⟩

theorem table (values : Slice (Option dense.certificate.DenseExclusion)) (budget : error.Budget) :
    ∃ result, dense.boundary.count_records_loop values budget 0#usize 0#usize = ok result ∧
      Intuit.Dense.CountOutcome values.val Option.isSome budget result := by
  let inv := fun state : error.Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ values.val.length ∧ state.2.1.val ≤ state.2.2.val ∧
      state.2.1.val + (values.val.drop state.2.2.val).countP Option.isSome =
        values.val.countP Option.isSome ∧
      state.1.remaining.val + state.2.2.val = budget.remaining.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => values.val.length - state.2.2.val)
  · rintro ⟨current, count, index⟩ ⟨bounded, countBound, exactCount, exactWork⟩
    dsimp at bounded countBound exactCount exactWork ⊢
    rw [dense.boundary.count_records_loop.body]
    by_cases more : index.val < values.val.length
    · have inside : index < Slice.len values := by simpa using more
      simp only [inside, ite_true]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨spentOutcome.1, by omega⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          Intuit.slice_index values index none more]
        have countFits : count.val < Usize.max := by have := Slice.length_ineq values; scalar_tac
        obtain ⟨nextCount, countRun, countValue⟩ :=
          present_increment (values.val.getD index.val none) count countFits
        rw [countRun]
        simp only [bind_tc_ok]
        obtain ⟨nextIndex, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by have := Slice.length_ineq values; scalar_tac))
        have nextPosition : nextIndex.val = index.val + 1 := by simpa using nextValue
        rw [nextRun]
        simp only [bind_tc_ok, spec_ok]
        have countStep := Intuit.Dense.count_step values.val Option.isSome none index.val more
        change (nextIndex.val ≤ values.val.length ∧ nextCount.val ≤ nextIndex.val ∧
          nextCount.val + (values.val.drop nextIndex.val).countP Option.isSome = values.val.countP Option.isSome ∧
          remaining.remaining.val + nextIndex.val = budget.remaining.val) ∧
          values.val.length - nextIndex.val < values.val.length - index.val
        rw [nextPosition]
        refine ⟨⟨by omega, ?_, by omega, by omega⟩, by omega⟩
        split at countValue <;> omega
    · have outside : ¬index < Slice.len values := by simpa using more
      have last : index.val = values.val.length := by omega
      simp only [outside, ite_false, spec_ok, Intuit.Dense.CountOutcome]
      simp only [last, List.drop_length, List.countP_nil, Nat.add_zero] at exactCount
      exact ⟨exactCount, last ▸ exactWork⟩
  · simp [inv]

theorem records (source : Records) (budget : error.Budget) :
    ∃ result, dense.boundary.count_records source budget = ok result ∧
      Intuit.Dense.CountOutcome (recordValues source) Option.isSome budget result := by
  cases source with
  | none => exact ⟨_, rfl, by simp [Intuit.Dense.CountOutcome, recordValues]⟩
  | some values => exact table values budget

end Minerva.Verification.Intuit.BoundaryFormula.Counts

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Counts.range_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Counts.range_values

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Counts.present_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Counts.present_count

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Counts.present_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Counts.present_increment

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Counts.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Counts.table

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Counts.records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Counts.records
