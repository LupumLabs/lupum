import EvidenceQuery.Session

namespace EvidenceQuery

open Aeneas Aeneas.Std Result evidence_query

/-- Each step uses the actual generated kernel and threads both returned Rust branches. -/
def runMany (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) : List Std.Usize →
    Result ((List (core.result.Result Report QueryError) × evidence_query.State) × Slice Evidence)
  | [] => ok (([], state), output)
  | budget :: budgets => do
    let ((report, next), middle) ← run rows output state budget
    let ((reports, final), buffer) ← runMany rows middle next budgets
    ok ((report :: reports, final), buffer)

/-- Grouping calls does not change their results, returned state, or outer failure. -/
theorem run_many_append (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (first second : List Std.Usize) :
    runMany rows output state (first ++ second) = (do
      let ((reports, next), middle) ← runMany rows output state first
      let ((more, final), buffer) ← runMany rows middle next second
      ok ((reports ++ more, final), buffer)) := by
  induction first generalizing output state with
  | nil =>
    cases result : runMany rows output state second with
    | ok pair => rcases pair with ⟨⟨reports, final⟩, buffer⟩; simp [runMany, result]
    | fail _ => simp [runMany, result]
    | div => simp [runMany, result]
  | cons budget budgets ih =>
    simp! only [List.cons_append, runMany, bind_assoc, bind_eq_iff]
    rintro ⟨⟨report, next⟩, middle⟩ _
    rw [ih]
    simp! only [bind_tc_ok, bind_assoc, bind_eq_iff]
    rintro ⟨⟨reports, final⟩, buffer⟩ _
    simp! [bind_assoc, bind_eq_iff]

theorem run_many_complete (rows : Slice Predecessor) (output : Slice Evidence)
    (used : Std.Usize) (budgets : List Std.Usize) :
    runMany rows output ⟨.Complete, used⟩ budgets =
      ok ((List.replicate budgets.length (.Ok ⟨.Complete, 0#usize⟩), ⟨.Complete, used⟩), output) := by
  induction budgets with
  | nil => rfl
  | cons budget budgets ih => simp! [runMany, run_complete, ih]

theorem run_many_zero (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (count : Nat) (pending : Pending rows state.phase) :
    runMany rows output state (List.replicate count 0#usize) =
      ok ((List.replicate count (.Ok ⟨.Suspended, 0#usize⟩), state), output) := by
  induction count with
  | zero => rfl
  | succ count ih => simp! [List.replicate_succ, runMany, run_pending_zero _ _ _ pending, ih]

theorem run_many_total (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (budgets : List Std.Usize)
    (valid : WellFormed rows output state) :
    ∃ reports final buffer, runMany rows output state budgets = ok ((reports, final), buffer) ∧
      WellFormed rows buffer final ∧ buffer.val.length = output.val.length ∧
      PreservesOutput output state buffer final ∧
      List.Forall₂ (fun r b => (charged r).val ≤ b.val) reports budgets ∧
      spent rows final = spent rows state + (reports.map (fun r => (charged r).val)).sum := by
  induction budgets generalizing output state with
  | nil => exact ⟨[], state, output, rfl, valid, rfl, PreservesOutput.refl _ _, .nil, by simp⟩
  | cons budget budgets ih =>
    obtain ⟨out, firstRun, wf, length, bound, account, _stopped, frame⟩ :=
      run_total rows output state budget valid
    obtain ⟨reports, final, buffer, restRun, finalWf, finalLength, finalFrame, bounds, charges⟩ :=
      ih out.2.2.2 (returnedState out) wf
    refine ⟨out.1 :: reports, final, buffer, ?_, finalWf, finalLength.trans length,
      frame.trans finalFrame, .cons bound bounds, ?_⟩
    · simp! only [runMany, firstRun, bind_tc_ok, restRun]
    · simp only [List.map_cons, List.sum_cons]; omega

/-- A completed nonempty schedule ends with a completion report, including stable retries. -/
theorem run_many_last_complete (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (budgets : List Std.Usize)
    (valid : WellFormed rows output state) (nonempty : budgets ≠ [])
    (reports : List (core.result.Result Report QueryError))
    (final : evidence_query.State) (buffer : Slice Evidence)
    (returned : runMany rows output state budgets = ok ((reports, final), buffer))
    (complete : final.phase = .Complete) :
    ∃ cost, reports.getLast? = some (.Ok ⟨.Complete, cost⟩) := by
  induction budgets generalizing output state reports final buffer with
  | nil => exact False.elim (nonempty rfl)
  | cons budget budgets ih =>
    obtain ⟨out, firstRun, wf, _, _, _, stopped, _⟩ := run_total rows output state budget valid
    obtain ⟨rest, next, storage, restRun, _, _, _, _, _⟩ :=
      run_many_total rows out.2.2.2 (returnedState out) budgets wf
    have combined : runMany rows output state (budget :: budgets) =
        ok ((out.1 :: rest, next), storage) := by
      simp! only [runMany, firstRun, bind_tc_ok, restRun]
    have same := Result.ok.inj (combined.symm.trans returned)
    cases same
    by_cases empty : budgets = []
    · subst budgets
      simp only [runMany, Result.ok.injEq, Prod.mk.injEq] at restRun
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := restRun
      change out.2.1 = .Complete at complete
      cases result : out.1 with
      | Err error =>
        cases error
        simp [Stopped, result, complete, Pending] at stopped
      | Ok report =>
        cases status : report.status with
        | Suspended => simp [Stopped, result, status, complete, Pending] at stopped
        | Complete =>
          rcases report with ⟨status', cost⟩
          cases status
          exact ⟨cost, rfl⟩
    · obtain ⟨cost, last⟩ := ih _ _ wf empty rest final buffer restRun complete
      refine ⟨cost, ?_⟩
      cases rest with
      | nil => simp at last
      | cons _ _ => simpa only [List.getLast?_cons_cons] using last

/-- Nonempty fuel schedules with enough total visits complete; sums are over naturals. -/
theorem run_many_completes (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (budgets : List Std.Usize)
    (valid : WellFormed rows output state) (nonempty : budgets ≠ [])
    (capacity : rows.val.length ≤ output.val.length)
    (fuel : 2 * rows.val.length ≤ spent rows state + (budgets.map UScalar.val).sum) :
    ∃ reports final buffer, runMany rows output state budgets = ok ((reports, final), buffer) ∧
      final.phase = .Complete ∧ final.used.val = rows.val.length ∧
      buffer.val = rows.val.map (fun p => evidence p.seed) ++ output.val.drop rows.val.length ∧
      List.Forall₂ (fun r b => (charged r).val ≤ b.val) reports budgets ∧
      spent rows state + (reports.map (fun r => (charged r).val)).sum = 2 * rows.val.length := by
  have complete_of_returned : ∀ (output : Slice Evidence) (state : evidence_query.State)
      (budgets : List Std.Usize), WellFormed rows output state → budgets ≠ [] →
      rows.val.length ≤ output.val.length →
      2 * rows.val.length ≤ spent rows state + (budgets.map UScalar.val).sum →
      ∀ reports final buffer, runMany rows output state budgets = ok ((reports, final), buffer) →
        final.phase = .Complete := by
    intro output state budgets
    induction budgets generalizing output state with
    | nil => intro _ impossible; exact False.elim (impossible rfl)
    | cons budget budgets ih =>
      intro valid _ capacity fuel reports final buffer returned
      obtain ⟨out, firstRun, wf, length, bound, account, stopped, _frame⟩ :=
        run_total rows output state budget valid
      obtain ⟨rest, next, storage, restRun, nextWf, nextLength, nextFrame, bounds, charges⟩ :=
        run_many_total rows out.2.2.2 (returnedState out) budgets wf
      have combined : runMany rows output state (budget :: budgets) =
          ok ((out.1 :: rest, next), storage) := by
        simp! only [runMany, firstRun, bind_tc_ok, restRun]
      have same := Result.ok.inj (combined.symm.trans returned)
      have phase_eq : next.phase = final.phase := congrArg (fun p => p.1.2.phase) same
      rw [← phase_eq]
      have nextFuel : 2 * rows.val.length ≤
          spent rows (returnedState out) + (budgets.map UScalar.val).sum := by
        cases result : out.1 with
        | Err error =>
          cases error
          simp only [Stopped, result] at stopped
          have pending := pending_bounds rows _ wf.2.1 stopped.1
          have full := stopped.2
          dsimp only [returnedState] at pending full length
          omega
        | Ok report =>
          cases status : report.status with
          | Complete =>
            simp only [Stopped, result, status] at stopped
            simp [spent, returnedState, stopped]
          | Suspended =>
            simp only [Stopped, result, status] at stopped
            have cost : (charged out.1).val = budget.val := by simp [result, charged, stopped.2]
            simp only [List.map_cons, List.sum_cons] at fuel
            omega
      by_cases empty : budgets = []
      · subst budgets
        simp only [runMany, Result.ok.injEq, Prod.mk.injEq] at restRun
        obtain ⟨⟨_, rfl⟩, _⟩ := restRun
        cases result : out.1 with
        | Err error =>
          cases error
          simp only [Stopped, result] at stopped
          have pending := pending_bounds rows _ wf.2.1 stopped.1
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at nextFuel
          omega
        | Ok report =>
          cases status : report.status with
          | Complete => simpa only [Stopped, result, status, returnedState] using stopped
          | Suspended =>
            simp only [Stopped, result, status] at stopped
            have pending := pending_bounds rows _ wf.2.1 stopped.1
            simp only [List.map_nil, List.sum_nil, Nat.add_zero] at nextFuel
            omega
      · exact ih _ _ wf empty (by omega) nextFuel rest next storage restRun
  obtain ⟨reports, final, buffer, returned, wf, length, frame, bounds, account⟩ :=
    run_many_total rows output state budgets valid
  have complete := complete_of_returned output state budgets valid nonempty capacity fuel
    reports final buffer returned
  obtain ⟨count, written⟩ := complete_exact rows buffer final wf complete
  refine ⟨reports, final, buffer, returned, complete, count, ?_, bounds, ?_⟩
  · have split := List.take_append_drop final.used.val buffer.val
    rw [written, frame.2, count] at split
    exact split.symm
  · simpa [spent, complete] using account.symm

/-- Sufficient schedules may return different per-call reports, but agree on the final state and storage. -/
theorem run_many_partition_independent (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (first second : List Std.Usize)
    (valid : WellFormed rows output state) (firstNonempty : first ≠ []) (secondNonempty : second ≠ [])
    (capacity : rows.val.length ≤ output.val.length)
    (firstFuel : 2 * rows.val.length ≤ spent rows state + (first.map UScalar.val).sum)
    (secondFuel : 2 * rows.val.length ≤ spent rows state + (second.map UScalar.val).sum) :
    ∃ firstReports secondReports buffer,
      runMany rows output state first =
        ok ((firstReports, ⟨.Complete, Slice.len rows⟩), buffer) ∧
      runMany rows output state second =
        ok ((secondReports, ⟨.Complete, Slice.len rows⟩), buffer) ∧
      (firstReports.map (fun r => (charged r).val)).sum =
        (secondReports.map (fun r => (charged r).val)).sum := by
  obtain ⟨firstReports, firstState, firstBuffer, firstRun, firstComplete, firstCount,
      firstOutput, _, firstCharges⟩ :=
    run_many_completes rows output state first valid firstNonempty capacity firstFuel
  obtain ⟨secondReports, secondState, secondBuffer, secondRun, secondComplete, secondCount,
      secondOutput, _, secondCharges⟩ :=
    run_many_completes rows output state second valid secondNonempty capacity secondFuel
  have normalize : ∀ final : evidence_query.State, final.phase = .Complete →
      final.used.val = rows.val.length → final = ⟨.Complete, Slice.len rows⟩ := by
    rintro ⟨phase, used⟩ complete count
    dsimp only at complete count
    subst phase
    exact congrArg (evidence_query.State.mk .Complete) (UScalar.eq_of_val_eq count)
  rw [normalize firstState firstComplete firstCount] at firstRun
  rw [normalize secondState secondComplete secondCount] at secondRun
  have sameBuffer : secondBuffer = firstBuffer :=
    Subtype.ext (secondOutput.trans firstOutput.symm)
  rw [sameBuffer] at secondRun
  exact ⟨firstReports, secondReports, firstBuffer, firstRun, secondRun, by omega⟩

end EvidenceQuery

/-- info: 'EvidenceQuery.runMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.runMany

/-- info: 'EvidenceQuery.run_many_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_append

/-- info: 'EvidenceQuery.run_many_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_complete

/-- info: 'EvidenceQuery.run_many_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_zero

/-- info: 'EvidenceQuery.run_many_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_total

/-- info: 'EvidenceQuery.run_many_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_completes

/-- info: 'EvidenceQuery.run_many_partition_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_partition_independent

/-- info: 'EvidenceQuery.run_many_last_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_many_last_complete
