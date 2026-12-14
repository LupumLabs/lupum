import EvidenceQuery.FactoryInvariant

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result ControlFlow WP evidence_query

/-- Invocation history is ghost data; the Rust caller stores only its last report. -/
def runMany (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) (state : factory.State) :
    List Std.Usize → Result ((List (core.result.Result factory.Report factory.Refusal) ×
      factory.State) × Slice factory.Occurrence)
  | [] => ok (([], state), output)
  | budget :: budgets => do
    let ((result, next), middle) ← factory.run rows requests output state budget
    let ((results, final), buffer) ← runMany rows requests middle next budgets
    ok ((result :: results, final), buffer)

/-- The returned query carries forward state; closing its borrow restores only the output loan. -/
theorem resume_owned_eq (query : factory.Query) (budget : Std.Usize) :
    factory.controls.resume_owned query budget = (do
      let ((report, state), buffer) ←
        factory.run query.presentation.rows query.requests query.output query.state budget
      ok ((report, { query with output := buffer, state }),
        fun next => { query with output := next.output })) := by
  simp! only [factory.controls.resume_owned, factory.Query.resume, bind_assoc, bind_eq_iff]
  rintro ⟨⟨report, state⟩, buffer⟩ _
  rfl

private theorem slice_index (budgets : Slice Std.Usize) (index : Std.Usize)
    (inside : index.val < budgets.val.length) :
    Slice.index_usize budgets index = ok budgets.val[index.val] := by
  obtain ⟨_, returned, rfl⟩ := spec_imp_exists (Slice.index_usize_spec budgets index inside)
  exact returned

/-- Equality retains the accumulated backward function, including outer failure and divergence. -/
theorem resume_many_loop_eq (back : Slice factory.Occurrence → Slice factory.Occurrence)
    (budgets : Slice Std.Usize) (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence)
    (state : factory.State) (last : Option (core.result.Result factory.Report factory.Refusal))
    (index : Std.Usize) (bound : index.val ≤ budgets.val.length) :
    factory.controls.resume_many_loop back budgets rows requests output state last index = (do
      let ((reports, final), buffer) ← runMany rows requests output state (budgets.val.drop index.val)
      ok (rows, requests, buffer, final, reports.getLast?.or last, back)) := by
  by_cases inside : index.val < budgets.val.length
  · have pending : index < Slice.len budgets := inside
    obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := index) (y := 1#usize)
        (by have := budgets.length_ineq; scalar_tac))
    have step : next.val = index.val + 1 := by simpa using nextValue
    have head := List.drop_eq_getElem_cons inside
    rw [← step] at head
    have body : factory.controls.resume_many_loop.body budgets back rows requests output state last index = (do
        let ((report, nextState), middle) ← factory.run rows requests output state budgets.val[index.val]
        ok (cont (back, rows, requests, middle, nextState, some report, next))) := by
      simp! only [factory.controls.resume_many_loop.body, if_pos pending, slice_index budgets index inside,
        resume_owned_eq, bind_tc_ok, increment, bind_assoc, bind_eq_iff]
      cases factory.run rows requests output state budgets.val[index.val] with
      | fail _ => rfl
      | div => rfl
      | ok pair => rcases pair with ⟨⟨report, nextState⟩, middle⟩; rfl
    rw [factory.controls.resume_many_loop, loop.eq_1]
    simp! only [body, head, runMany]
    cases result : factory.run rows requests output state budgets.val[index.val] with
    | fail _ => simp! [result]
    | div => simp! [result]
    | ok pair =>
      rcases pair with ⟨⟨report, nextState⟩, middle⟩
      simp! only [result, bind_tc_ok]
      have rest := resume_many_loop_eq back budgets rows requests middle nextState (some report) next (by omega)
      change factory.controls.resume_many_loop back budgets rows requests middle nextState (some report) next = _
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
    rw [factory.controls.resume_many_loop, loop.eq_1]
    simp! [factory.controls.resume_many_loop.body, finished, empty, runMany]
termination_by budgets.val.length - index.val

/-- The schedule report observes its last call; complete storage is borrowed only after all calls. -/
def resumeManyModel (presentation : Presentation) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) := do
  let ((reports, final), buffer) ← runMany presentation.rows requests output initial budgets.val
  let complete ← if final.phase matches .Complete then do
    let view ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice factory.Occurrence)
      buffer { «end» := final.used }
    ok (some (Slice.len view))
    else ok none
  ok ((reports.getLast?, complete), buffer)

theorem resume_many_eq (presentation : Presentation) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) :
    factory.controls.resume_many presentation requests output budgets =
      resumeManyModel presentation requests output budgets := by
  simp! only [factory.controls.resume_many, factory.Query.new, bind_tc_ok]
  rw [resume_many_loop_eq _ _ _ _ _ _ _ _ (by simp)]
  have zero : (0#usize).val = 0 := rfl
  simp! only [zero, List.drop_zero, Option.or_none, resumeManyModel, initial,
    bind_tc_ok, bind_assoc, bind_eq_iff]
  rintro ⟨⟨reports, final⟩, buffer⟩ _
  simp! only [factory.Query.completed, factory.Completed.impl.entries, bind_tc_ok, bind_assoc, bind_eq_iff]
  cases final.phase <;> simp! [bind_assoc, bind_eq_iff]

theorem run_many_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) (state : factory.State) (budgets : List Std.Usize)
    (valid : WellFormed rows requests (state, output)) :
    ∃ reports final buffer, runMany rows requests output state budgets = ok ((reports, final), buffer) ∧
      WellFormed rows requests (final, buffer) ∧ buffer.val.length = output.val.length ∧
      List.Forall₂ (fun result budget => (charged result).val ≤ budget.val) reports budgets := by
  induction budgets generalizing output state with
  | nil => exact ⟨[], state, output, rfl, valid, rfl, .nil⟩
  | cons budget budgets ih =>
    obtain ⟨result, next, middle, step, wf, length, bound, _, _⟩ :=
      run_total rows requests (state, output) valid budget
    obtain ⟨results, final, buffer, rest, finalValid, finalLength, bounds⟩ := ih middle next wf
    refine ⟨result :: results, final, buffer, ?_, finalValid, finalLength.trans length,
      .cons bound bounds⟩
    simp [runMany, step, rest]

theorem resume_many_returned (presentation : Presentation) (requests : Slice factory.Request)
    (output buffer : Slice factory.Occurrence) (budgets : Slice Std.Usize)
    (reports : List (core.result.Result factory.Report factory.Refusal)) (final : factory.State)
    (returned : runMany presentation.rows requests output initial budgets.val =
      ok ((reports, final), buffer)) (bound : final.used.val ≤ buffer.val.length) :
    factory.controls.resume_many presentation requests output budgets =
      ok ((reports.getLast?, if final.phase matches .Complete then some final.used else none), buffer) := by
  rw [resume_many_eq]
  simp only [resumeManyModel, returned, bind_tc_ok]
  cases final.phase <;> simp
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, bound, Slice.len, List.slice]
  exact UScalar.eq_of_val_eq (by simp)

/-- Every finite source schedule returns, including schedules that refuse or sum beyond usize. -/
theorem resume_many_total (presentation : Presentation) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) (budgets : Slice Std.Usize) :
    ∃ reports final buffer,
      runMany presentation.rows requests output initial budgets.val = ok ((reports, final), buffer) ∧
      factory.controls.resume_many presentation requests output budgets =
        ok ((reports.getLast?, if final.phase matches .Complete then some final.used else none), buffer) ∧
      WellFormed presentation.rows requests (final, buffer) ∧ buffer.val.length = output.val.length ∧
      List.Forall₂ (fun result budget => (charged result).val ≤ budget.val) reports budgets.val := by
  obtain ⟨reports, final, buffer, returned, wf, length, bounds⟩ :=
    run_many_total presentation.rows requests output initial budgets.val (initial_wellFormed _ _ _)
  exact ⟨reports, final, buffer, returned,
    resume_many_returned presentation requests output buffer budgets reports final returned wf.1,
    wf, length, bounds⟩

theorem resume_many_empty (presentation : Presentation) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) (budgets : Slice Std.Usize) (empty : budgets.val = []) :
    factory.controls.resume_many presentation requests output budgets = ok ((none, none), output) := by
  simp [resume_many_eq, resumeManyModel, empty, runMany, initial]

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.runMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.runMany

/-- info: 'EvidenceQuery.Factory.resume_owned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_owned_eq

/-- info: 'EvidenceQuery.Factory.resume_many_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_loop_eq

/-- info: 'EvidenceQuery.Factory.resumeManyModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resumeManyModel

/-- info: 'EvidenceQuery.Factory.resume_many_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_eq

/-- info: 'EvidenceQuery.Factory.run_many_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_many_total

/-- info: 'EvidenceQuery.Factory.resume_many_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_returned

/-- info: 'EvidenceQuery.Factory.resume_many_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_total

/-- info: 'EvidenceQuery.Factory.resume_many_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_empty
