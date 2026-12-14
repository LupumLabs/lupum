import Intuit.Rup.Lookup

/-! Admission scans establish finite indices with exact work and a nonvacuous success domain. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def Candidate (count : ℕ) (literals : Slice cnf.Literal) (start stop : ℕ) : Prop :=
  ∀ position, start ≤ position → position < stop →
    (indexOf (literals.val.getD position (.Positive 0#usize))).val < count ∧
      (start < position → (indexOf (literals.val.getD (position - 1) (.Positive 0#usize))).val <
        (indexOf (literals.val.getD position (.Positive 0#usize))).val)

def Hints (hints : Slice Std.Usize) (start stop available : ℕ) : Prop :=
  ∀ position, start ≤ position → position < stop →
    0 < (hints.val.getD position 0#usize).val ∧ (hints.val.getD position 0#usize).val ≤ available

def AdmissionScanOutcome (valid : Prop) (work width : ℕ) :
    core.result.Result error.Budget rup.RupError → Prop
  | .Err (.Rejected _) => ¬valid
  | .Err (.Refused refusal) => refusal = workRefusal ∧ work < width
  | .Err (.Storage ..) => False
  | .Ok budget => budget.remaining.val + width = work ∧ valid

theorem hints_run (step : Std.Usize) (hints : Slice Std.Usize) (start stop available : Std.Usize)
    (initial : error.Budget) (ordered : start.val ≤ stop.val) (capacity : stop.val ≤ hints.val.length) :
    ∃ result, rup.admit.hints_available step hints start stop available initial = ok result ∧
      AdmissionScanOutcome (Hints hints start.val stop.val available.val) initial.remaining.val (stop.val - start.val) result := by
  unfold rup.admit.hints_available rup.admit.hints_available_loop
  let inv := fun state : error.Budget × Std.Usize =>
    start.val ≤ state.2.val ∧ state.2.val ≤ stop.val ∧
    state.1.remaining.val + state.2.val = initial.remaining.val + start.val ∧
    Hints hints start.val state.2.val available.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => stop.val - state.2.val)
  · rintro ⟨budget, position⟩ ⟨lower, upper, spent, checked⟩
    dsimp at lower upper spent checked ⊢
    rw [rup.admit.hints_available_loop.body]
    by_cases inside : position < stop
    · have before : position.val < stop.val := inside
      have bound : position.val < hints.val.length := by omega
      simp only [if_pos inside]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
        exact ⟨cost.1, by omega⟩
      | Ok rest =>
        rw [slice_index hints position 0#usize bound]
        simp only [bind_tc_ok]
        by_cases zero : hints.val.getD position.val 0#usize = 0#usize
        · simp only [if_pos zero, core.convert.IntoFrom.into,
            rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
          intro valid
          have positive := (valid position.val lower before).1
          rw [zero] at positive
          exact Nat.lt_irrefl 0 positive
        · simp only [if_neg zero]
          by_cases future : hints.val.getD position.val 0#usize > available
          · simp only [if_pos future, core.convert.IntoFrom.into,
              rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
            intro valid
            exact (not_le_of_gt future) (valid position.val lower before).2
          · simp only [if_neg future]
            have positive : 0 < (hints.val.getD position.val 0#usize).val := by scalar_tac
            have permitted : (hints.val.getD position.val 0#usize).val ≤ available.val := le_of_not_gt future
            obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
            have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
            rw [advanced]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
            intro index fromStart beforeNext
            by_cases previous : index < position.val
            · exact checked index fromStart previous
            · have same : index = position.val := by omega
              simpa only [same] using And.intro positive permitted
    · have last : position.val = stop.val := by change ¬position.val < stop.val at inside; omega
      simp only [if_neg inside, spec_ok]
      exact ⟨by omega, by simpa only [last] using checked⟩
  · dsimp only [inv, Prod.fst, Prod.snd]
    exact ⟨le_rfl, ordered, rfl, fun _ lower upper => by omega⟩

theorem candidate_run (count step : Std.Usize) (literals : Slice cnf.Literal) (start stop : Std.Usize)
    (initial : error.Budget) (ordered : start.val ≤ stop.val) (capacity : stop.val ≤ literals.val.length) :
    ∃ result, rup.admit.candidate count step literals start stop initial = ok result ∧
      AdmissionScanOutcome (Candidate count.val literals start.val stop.val) initial.remaining.val (stop.val - start.val) result := by
  unfold rup.admit.candidate rup.admit.candidate_loop
  let inv := fun state : error.Budget × Std.Usize =>
    start.val ≤ state.2.val ∧ state.2.val ≤ stop.val ∧
    state.1.remaining.val + state.2.val = initial.remaining.val + start.val ∧
    Candidate count.val literals start.val state.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => stop.val - state.2.val)
  · rintro ⟨budget, position⟩ ⟨lower, upper, spent, checked⟩
    dsimp at lower upper spent checked ⊢
    rw [rup.admit.candidate_loop.body]
    by_cases inside : position < stop
    · have before : position.val < stop.val := inside
      have bound : position.val < literals.val.length := by omega
      let literal := literals.val.getD position.val (.Positive 0#usize)
      simp only [if_pos inside]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
        exact ⟨cost.1, by omega⟩
      | Ok rest =>
        rw [slice_index literals position (.Positive 0#usize) bound]
        simp only [bind_tc_ok, variable_run]
        by_cases outside : indexOf (literals.val.getD position.val (.Positive 0#usize)) ≥ count
        · simp only [if_pos outside, core.convert.IntoFrom.into,
            rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
          intro valid
          exact (not_lt_of_ge outside) (valid position.val lower before).1
        · simp only [if_neg outside]
          have active : (indexOf literal).val < count.val := lt_of_not_ge outside
          obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
          have advance (increasing : start.val < position.val →
              (indexOf (literals.val.getD (position.val - 1) (.Positive 0#usize))).val < (indexOf literal).val) :
              (ok (cont (rest, next))) ⦃ fun result => match result with
                | .done result => AdmissionScanOutcome (Candidate count.val literals start.val stop.val)
                    initial.remaining.val (stop.val - start.val) result
                | .cont state => inv state ∧ stop.val - state.2.val < stop.val - position.val ⦄ := by
            simp only [spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
            intro index fromStart beforeNext
            by_cases previous : index < position.val
            · exact checked index fromStart previous
            · have same : index = position.val := by omega
              simpa only [same] using And.intro active increasing
          by_cases earlier : position > start
          · simp only [if_pos earlier]
            obtain ⟨previous, subtracted, previousSpec⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := position) (y := 1#usize) (by scalar_tac))
            have previousPosition : previous.val = position.val - 1 := by simpa using previousSpec.1
            rw [subtracted]
            simp only [bind_tc_ok]
            rw [slice_index literals previous (.Positive 0#usize) (by omega)]
            simp only [bind_tc_ok]
            by_cases reversed : indexOf (literals.val.getD previous.val (.Positive 0#usize)) ≥
                indexOf (literals.val.getD position.val (.Positive 0#usize))
            · simp only [if_pos reversed, core.convert.IntoFrom.into,
                rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
              intro valid
              have ordered := (valid position.val lower before).2 earlier
              rw [←previousPosition] at ordered
              exact (not_lt_of_ge reversed) ordered
            · simp only [if_neg reversed, advanced, bind_tc_ok]
              apply advance
              intro _
              rw [←previousPosition]
              exact lt_of_not_ge reversed
          · simp only [if_neg earlier, advanced, bind_tc_ok]
            exact advance (fun impossible => False.elim (earlier impossible))
    · have last : position.val = stop.val := by change ¬position.val < stop.val at inside; omega
      simp only [if_neg inside, spec_ok]
      exact ⟨by omega, by simpa only [last] using checked⟩
  · dsimp only [inv, Prod.fst, Prod.snd]
    exact ⟨le_rfl, ordered, rfl, fun _ lower upper => by omega⟩

theorem admission_scan_accepts {valid : Prop} {work width : ℕ}
    {result : core.result.Result error.Budget rup.RupError}
    (outcome : AdmissionScanOutcome valid work width result) (admitted : valid) (sufficient : width ≤ work) :
    ∃ budget, result = .Ok budget ∧ budget.remaining.val + width = work := by
  cases result with
  | Ok budget => exact ⟨budget, rfl, outcome.1⟩
  | Err error =>
    cases error with
    | Rejected _ => exact False.elim (outcome admitted)
    | Refused _ => exact False.elim (not_lt_of_ge sufficient outcome.2)
    | Storage _ _ _ => exact False.elim outcome

end Intuit.Rup

/-- info: 'Intuit.Rup.hints_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.hints_run

/-- info: 'Intuit.Rup.candidate_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.candidate_run

/-- info: 'Intuit.Rup.admission_scan_accepts' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.admission_scan_accepts
