import EvidenceQuery.Resume

namespace EvidenceQuery

open Aeneas Aeneas.Std Result ControlFlow WP evidence_query

/-- The returned query carries forward state; closing its borrow restores only the output loan. -/
theorem resume_owned_eq (query : Query) (budget : Std.Usize) :
    controls.resume_owned query budget = (do
      let ((report, state), buffer) ← run query.presentation.rows query.output query.state budget
      ok ((report, { query with output := buffer, state }),
        fun next => { query with output := next.output })) := by
  simp! only [controls.resume_owned, Query.resume, bind_assoc, bind_eq_iff]
  rintro ⟨⟨report, state⟩, buffer⟩ _
  rfl

private theorem slice_index (budgets : Slice Std.Usize) (index : Std.Usize)
    (inside : index.val < budgets.val.length) :
    Slice.index_usize budgets index = ok budgets.val[index.val] := by
  obtain ⟨_, returned, rfl⟩ := spec_imp_exists (Slice.index_usize_spec budgets index inside)
  exact returned

/-- Equality retains the accumulated backward function, including outer failure and divergence. -/
theorem resume_many_loop_eq (back : Slice Evidence → Slice Evidence)
    (budgets : Slice Std.Usize) (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (last : Option (core.result.Result Report QueryError))
    (index : Std.Usize) (bound : index.val ≤ budgets.val.length) :
    controls.resume_many_loop back budgets rows output state last index = (do
      let ((reports, final), buffer) ← runMany rows output state (budgets.val.drop index.val)
      ok (rows, buffer, final, reports.getLast?.or last, back)) := by
  by_cases inside : index.val < budgets.val.length
  · have pending : index < Slice.len budgets := inside
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := index) (y := 1#usize)
        (by have := budgets.length_ineq; scalar_tac))
    have step : next.val = index.val + 1 := by simpa using nextValue
    have head := List.drop_eq_getElem_cons inside
    rw [← step] at head
    have body : controls.resume_many_loop.body budgets back rows output state last index = (do
        let ((report, nextState), middle) ← run rows output state budgets.val[index.val]
        ok (cont (back, rows, middle, nextState, some report, next))) := by
      simp! only [controls.resume_many_loop.body, if_pos pending, slice_index budgets index inside,
        resume_owned_eq, bind_tc_ok, increment, bind_assoc, bind_eq_iff]
      cases run rows output state budgets.val[index.val] with
      | fail _ => rfl
      | div => rfl
      | ok pair => rcases pair with ⟨⟨report, nextState⟩, middle⟩; rfl
    rw [controls.resume_many_loop, loop.eq_1]
    simp! only [body, head, runMany]
    cases result : run rows output state budgets.val[index.val] with
    | fail _ => simp! [result]
    | div => simp! [result]
    | ok pair =>
      rcases pair with ⟨⟨report, nextState⟩, middle⟩
      simp! only [result, bind_tc_ok]
      have rest := resume_many_loop_eq back budgets rows middle nextState (some report) next (by omega)
      change controls.resume_many_loop back budgets rows middle nextState (some report) next = _
      rw [rest]
      simp! only [bind_tc_ok, bind_assoc, bind_eq_iff]
      rintro ⟨⟨reports, final⟩, buffer⟩ _
      cases reports with
      | nil => rfl
      | cons report reports =>
        have same : reports.getLast?.getD report = (report :: reports).getLast (by simp) := by
          have eq := List.getLast?_eq_some_getLast (l := report :: reports) (by simp)
          simpa only [List.getLast?_cons, Option.some.injEq] using eq
        simp [List.getLast?_cons, same]
  · have finished : ¬index < Slice.len budgets := inside
    have empty : budgets.val.drop index.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [controls.resume_many_loop, loop.eq_1]
    simp! [controls.resume_many_loop.body, finished, empty, runMany]
termination_by budgets.val.length - index.val

/-- The schedule report observes its last call; complete storage is borrowed only after all calls. -/
def resumeManyModel (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize) := do
  let ((reports, final), buffer) ← runMany presentation.rows output initial budgets.val
  let done ← State.completed final
  let complete ← if done then do
    let view ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Evidence)
      buffer { «end» := final.used }
    ok (some (Slice.len view))
    else ok none
  ok ((reports.getLast?, complete), buffer)

theorem resume_many_eq (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize) :
    controls.resume_many presentation output budgets = resumeManyModel presentation output budgets := by
  simp! only [controls.resume_many, Query.new, State.initial, bind_tc_ok]
  rw [resume_many_loop_eq _ _ _ _ _ _ _ (by simp)]
  have zero : (0#usize).val = 0 := rfl
  simp! only [zero, List.drop_zero, Option.or_none, resumeManyModel, initial,
    bind_tc_ok, bind_assoc, bind_eq_iff]
  rintro ⟨⟨reports, final⟩, buffer⟩ _
  simp! only [Query.completed, Completed.impl.entries, bind_tc_ok, bind_assoc, bind_eq_iff]
  cases final.phase <;> simp! [State.completed, bind_assoc, bind_eq_iff]

theorem resume_many_fail (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize) (error : Error)
    (failed : runMany presentation.rows output initial budgets.val = fail error) :
    controls.resume_many presentation output budgets = fail error := by
  simp [resume_many_eq, resumeManyModel, failed]

theorem resume_many_div (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize)
    (diverged : runMany presentation.rows output initial budgets.val = div) :
    controls.resume_many presentation output budgets = div := by
  simp [resume_many_eq, resumeManyModel, diverged]

theorem resume_many_returned (presentation : Presentation) (output buffer : Slice Evidence)
    (budgets : Slice Std.Usize) (reports : List (core.result.Result Report QueryError))
    (final : evidence_query.State)
    (returned : runMany presentation.rows output initial budgets.val = ok ((reports, final), buffer))
    (bound : final.used.val ≤ buffer.val.length) :
    controls.resume_many presentation output budgets =
      ok ((reports.getLast?, if final.phase matches .Complete then some final.used else none), buffer) := by
  rw [resume_many_eq]
  simp only [resumeManyModel, returned, bind_tc_ok]
  cases phase : final.phase <;> simp [State.completed, phase]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, bound, Slice.len, List.slice]
  exact UScalar.eq_of_val_eq (by simp)

/-- The ghost history certifies every call; the actual caller returns only its last report. -/
theorem resume_many_total (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize) :
    ∃ reports final buffer,
      runMany presentation.rows output initial budgets.val = ok ((reports, final), buffer) ∧
      controls.resume_many presentation output budgets =
        ok ((reports.getLast?, if final.phase matches .Complete then some final.used else none), buffer) ∧
      WellFormed presentation.rows buffer final ∧ buffer.val.length = output.val.length ∧
      PreservesOutput output initial buffer final ∧
      List.Forall₂ (fun r b => (charged r).val ≤ b.val) reports budgets.val ∧
      spent presentation.rows final = (reports.map (fun r => (charged r).val)).sum := by
  obtain ⟨reports, final, buffer, returned, wf, length, frame, bounds, account⟩ :=
    run_many_total presentation.rows output initial budgets.val (initial_wellFormed _ _)
  exact ⟨reports, final, buffer, returned,
    resume_many_returned presentation output buffer budgets reports final returned wf.1,
    wf, length, frame, bounds, by simpa [initial, spent] using account⟩

theorem resume_many_completes (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize) (nonempty : budgets.val ≠ [])
    (capacity : presentation.rows.val.length ≤ output.val.length)
    (fuel : 2 * presentation.rows.val.length ≤ (budgets.val.map UScalar.val).sum) :
    ∃ reports cost buffer,
      runMany presentation.rows output initial budgets.val =
        ok ((reports, ⟨.Complete, Slice.len presentation.rows⟩), buffer) ∧
      controls.resume_many presentation output budgets =
        ok ((some (.Ok ⟨.Complete, cost⟩), some (Slice.len presentation.rows)), buffer) ∧
      reports.getLast? = some (.Ok ⟨.Complete, cost⟩) ∧
      buffer.val = presentation.rows.val.map (fun p => evidence p.seed) ++
        output.val.drop presentation.rows.val.length ∧
      List.Forall₂ (fun r b => (charged r).val ≤ b.val) reports budgets.val ∧
      (reports.map (fun r => (charged r).val)).sum = 2 * presentation.rows.val.length := by
  obtain ⟨reports, final, buffer, returned, complete, count, written, bounds, account⟩ :=
    run_many_completes presentation.rows output initial budgets.val (initial_wellFormed _ _)
      nonempty capacity (by simpa [initial, spent] using fuel)
  obtain ⟨cost, last⟩ := run_many_last_complete presentation.rows output initial budgets.val
    (initial_wellFormed _ _) nonempty reports final buffer returned complete
  have used : final.used = Slice.len presentation.rows := UScalar.eq_of_val_eq count
  have state : final = ⟨.Complete, Slice.len presentation.rows⟩ := by
    rcases final with ⟨phase, used'⟩
    dsimp only at complete used
    subst phase used'
    rfl
  refine ⟨reports, cost, buffer, by simpa [state] using returned, ?_, last, written, bounds,
    by simpa [initial, spent] using account⟩
  have caller := resume_many_returned presentation output buffer budgets reports final returned
    (by rw [written]; simp [count])
  simpa [complete, used, last] using caller

theorem resume_many_empty (presentation : Presentation) (output : Slice Evidence)
    (budgets : Slice Std.Usize) (empty : budgets.val = []) :
    controls.resume_many presentation output budgets = ok ((none, none), output) := by
  simp [resume_many_eq, resumeManyModel, empty, runMany, initial, State.completed]

/-- Completion certifies the caller's returned buffer, without a separately supplied execution state. -/
theorem resume_many_completed_wellFormed (presentation : Presentation) (output buffer : Slice Evidence)
    (budgets : Slice Std.Usize) (last : Option (core.result.Result Report QueryError))
    (used : Std.Usize)
    (returned : controls.resume_many presentation output budgets = ok ((last, some used), buffer)) :
    WellFormed presentation.rows buffer ⟨.Complete, used⟩ := by
  obtain ⟨reports, final, storage, _, caller, wf, _, _, _, _⟩ :=
    resume_many_total presentation output budgets
  have same := Result.ok.inj (caller.symm.trans returned)
  cases phase : final.phase <;> simp [phase] at same
  obtain ⟨_, rfl, rfl⟩ := same
  cases final
  cases phase
  exact wf

/-- Codes are occurrences of the observed complete buffer after successful generated admission. -/
def scheduledCompletedPresentation (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (output buffer : Slice Evidence) (budgets : Slice Std.Usize)
    (last : Option (core.result.Result Report QueryError)) (used : Std.Usize)
    (returned : controls.resume_many ⟨rows⟩ output budgets = ok ((last, some used), buffer)) :
    MinervaOrder.FinitePresentation {e // e ∈ buffer.val.take used.val} Evidence :=
  admittedCompletedPresentation rows rowBudget accepted buffer ⟨.Complete, used⟩
    (resume_many_completed_wellFormed ⟨rows⟩ output buffer budgets last used returned) rfl

end EvidenceQuery

/-- info: 'EvidenceQuery.resume_owned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_owned_eq

/-- info: 'EvidenceQuery.resume_many_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_loop_eq

/-- info: 'EvidenceQuery.resumeManyModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resumeManyModel

/-- info: 'EvidenceQuery.resume_many_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_eq

/-- info: 'EvidenceQuery.resume_many_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_fail

/-- info: 'EvidenceQuery.resume_many_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_div

/-- info: 'EvidenceQuery.resume_many_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_returned

/-- info: 'EvidenceQuery.resume_many_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_total

/-- info: 'EvidenceQuery.resume_many_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_completes

/-- info: 'EvidenceQuery.resume_many_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_empty

/-- info: 'EvidenceQuery.resume_many_completed_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_many_completed_wellFormed

/-- info: 'EvidenceQuery.scheduledCompletedPresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.scheduledCompletedPresentation
