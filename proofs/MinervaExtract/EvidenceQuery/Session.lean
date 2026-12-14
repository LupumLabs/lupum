import EvidenceQuery.Execution

namespace EvidenceQuery

open Aeneas Aeneas.Std Result evidence_query

def initial : evidence_query.State := ⟨.Producer 0#usize none, 0#usize⟩

/-- The public caller observes completion and returns the buffer after closing every borrow. -/
def resumeTwiceModel (presentation : Presentation) (output : Slice Evidence)
    (firstBudget secondBudget : Std.Usize) := do
  let ((first, state), buffer) ← run presentation.rows output initial firstBudget
  let ((second, final), buffer') ← run presentation.rows buffer state secondBudget
  let done ← State.completed final
  let complete ← if done then do
    let view ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Evidence)
      buffer' { «end» := final.used }
    ok (some (Slice.len view))
    else ok none
  ok ((first, second, complete), buffer')

theorem resume_twice_eq (presentation : Presentation) (output : Slice Evidence)
    (firstBudget secondBudget : Std.Usize) :
    controls.resume_twice presentation output firstBudget secondBudget =
      resumeTwiceModel presentation output firstBudget secondBudget := by
  simp! only [controls.resume_twice, Query.new, State.initial, Query.resume, Query.completed,
    Completed.impl.entries, resumeTwiceModel, initial, bind_tc_ok, bind_assoc, bind_eq_iff]
  rintro ⟨⟨first, state⟩, buffer⟩ _
  simp! only [bind_tc_ok, bind_assoc, bind_eq_iff]
  rintro ⟨⟨second, final⟩, buffer'⟩ _
  cases final.phase <;> simp! [State.completed, bind_assoc, bind_eq_iff]

theorem resume_twice_first_fail (presentation : Presentation) (output : Slice Evidence)
    (firstBudget secondBudget : Std.Usize) (error : Error)
    (failed : run presentation.rows output initial firstBudget = fail error) :
    controls.resume_twice presentation output firstBudget secondBudget = fail error := by
  simp [resume_twice_eq, resumeTwiceModel, failed]

theorem resume_twice_first_div (presentation : Presentation) (output : Slice Evidence)
    (firstBudget secondBudget : Std.Usize)
    (diverged : run presentation.rows output initial firstBudget = div) :
    controls.resume_twice presentation output firstBudget secondBudget = div := by
  simp [resume_twice_eq, resumeTwiceModel, diverged]

theorem resume_twice_second_fail (presentation : Presentation) (output buffer : Slice Evidence)
    (firstBudget secondBudget : Std.Usize) (first : core.result.Result Report QueryError)
    (state : evidence_query.State) (error : Error)
    (returned : run presentation.rows output initial firstBudget = ok ((first, state), buffer))
    (failed : run presentation.rows buffer state secondBudget = fail error) :
    controls.resume_twice presentation output firstBudget secondBudget = fail error := by
  simp [resume_twice_eq, resumeTwiceModel, returned, failed]

theorem resume_twice_second_div (presentation : Presentation) (output buffer : Slice Evidence)
    (firstBudget secondBudget : Std.Usize) (first : core.result.Result Report QueryError)
    (state : evidence_query.State)
    (returned : run presentation.rows output initial firstBudget = ok ((first, state), buffer))
    (diverged : run presentation.rows buffer state secondBudget = div) :
    controls.resume_twice presentation output firstBudget secondBudget = div := by
  simp [resume_twice_eq, resumeTwiceModel, returned, diverged]

theorem resume_twice_returned (presentation : Presentation) (output middle buffer : Slice Evidence)
    (firstBudget secondBudget : Std.Usize) (first second : core.result.Result Report QueryError)
    (state final : evidence_query.State)
    (firstReturned : run presentation.rows output initial firstBudget = ok ((first, state), middle))
    (secondReturned : run presentation.rows middle state secondBudget = ok ((second, final), buffer))
    (bound : final.used.val ≤ buffer.val.length) :
    controls.resume_twice presentation output firstBudget secondBudget =
      ok ((first, second, if final.phase matches .Complete then some final.used else none), buffer) := by
  rw [resume_twice_eq]
  simp only [resumeTwiceModel, firstReturned, secondReturned, bind_tc_ok]
  cases phase : final.phase <;> simp [State.completed, phase]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, bound, Slice.len, List.slice]
  exact UScalar.eq_of_val_eq (by simp)

/-- Any two fuel slices with sufficient total visits complete the same immutable query. -/
theorem resume_twice_completes (presentation : Presentation) (output : Slice Evidence)
    (firstBudget secondBudget : Std.Usize)
    (capacity : presentation.rows.val.length ≤ output.val.length)
    (fuel : 2 * presentation.rows.val.length ≤ firstBudget.val + secondBudget.val) :
    ∃ first cost buffer,
      controls.resume_twice presentation output firstBudget secondBudget =
        ok ((first, .Ok ⟨.Complete, cost⟩, some (Slice.len presentation.rows)), buffer) ∧
      buffer.val.take presentation.rows.val.length =
        presentation.rows.val.map (fun p => evidence p.seed) ∧
      buffer.val.length = output.val.length ∧
      (charged first).val + cost.val = 2 * presentation.rows.val.length ∧
      (charged first).val ≤ firstBudget.val ∧ cost.val ≤ secondBudget.val ∧
      buffer.val = presentation.rows.val.map (fun p => evidence p.seed) ++
        output.val.drop presentation.rows.val.length := by
  obtain ⟨out, firstRun, wf, length, bound, account, stopped, frame⟩ :=
    run_total presentation.rows output initial firstBudget (initial_wellFormed _ _)
  have spent_first : spent presentation.rows (returnedState out) = (charged out.1).val := by
    simpa [initial, spent] using account
  have secondFuel : 2 * presentation.rows.val.length ≤
      spent presentation.rows (returnedState out) + secondBudget.val := by
    rcases out with ⟨first, phase, used, buffer⟩
    cases first with
    | Err error =>
      cases error
      have pending := pending_bounds presentation.rows _ wf.2.1 stopped.1
      have full := stopped.2
      dsimp only [returnedState] at pending full length
      omega
    | Ok report =>
      rcases report with ⟨status, charge⟩
      cases status with
      | Complete =>
        change phase = .Complete at stopped
        simp [returnedState, stopped, spent]
      | Suspended =>
        have charged_budget := stopped.2
        change charge = firstBudget at charged_budget
        rw [spent_first]
        simpa [charged, charged_budget] using fuel
  obtain ⟨cost, final, buffer, secondRun, complete, count, exact_output, finalLength, charges, costBound, finalFrame⟩ :=
    run_completes presentation.rows out.2.2.2 (returnedState out) secondBudget wf
      (by omega) secondFuel
  have same : final.used = Slice.len presentation.rows := UScalar.eq_of_val_eq count
  refine ⟨out.1, cost, buffer, ?_, ?_, finalLength.trans length, ?_, bound, costBound, ?_⟩
  · have result := resume_twice_returned presentation output out.2.2.2 buffer firstBudget secondBudget
      out.1 (.Ok ⟨.Complete, cost⟩) (returnedState out) final firstRun secondRun (by omega)
    simpa [complete, same] using result
  · simpa [count] using exact_output
  · rwa [spent_first] at charges
  · have split := List.take_append_drop final.used.val buffer.val
    rw [exact_output, (frame.trans finalFrame).2, count] at split
    exact split.symm

end EvidenceQuery

/-- info: 'EvidenceQuery.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.initial

/-- info: 'EvidenceQuery.resumeTwiceModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resumeTwiceModel

/-- info: 'EvidenceQuery.resume_twice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_eq

/-- info: 'EvidenceQuery.resume_twice_first_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_first_fail

/-- info: 'EvidenceQuery.resume_twice_first_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_first_div

/-- info: 'EvidenceQuery.resume_twice_second_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_second_fail

/-- info: 'EvidenceQuery.resume_twice_second_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_second_div

/-- info: 'EvidenceQuery.resume_twice_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_returned

/-- info: 'EvidenceQuery.resume_twice_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.resume_twice_completes
