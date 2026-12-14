import EvidenceQuery.FactoryProgress
import EvidenceQuery.FactoryCertified

namespace EvidenceQuery.FactoryExamples

open Aeneas Aeneas.Std Result evidence_query
open EvidenceQuery.Factory

private def rows : Slice Predecessor :=
  ⟨[⟨.Left, .Left⟩, ⟨.Right, .Right⟩, ⟨.Left, .Left⟩], by scalar_tac⟩

private def requests : Slice factory.Request :=
  ⟨[⟨.Merged, 2#usize⟩, ⟨.Empty, 5#usize⟩, ⟨.Left, 1#usize⟩, ⟨.Merged, 0#usize⟩], by scalar_tac⟩

private def expected : List factory.Occurrence :=
  [⟨0#usize, .Merged .Left⟩, ⟨0#usize, .Merged .Right⟩, ⟨0#usize, .Merged .Left⟩,
   ⟨2#usize, .Left⟩, ⟨2#usize, .Left⟩,
   ⟨3#usize, .Merged .Left⟩, ⟨3#usize, .Merged .Right⟩, ⟨3#usize, .Merged .Left⟩]

private def expectedBuffer : Slice factory.Occurrence :=
  ⟨expected, by dsimp only [expected]; scalar_tac⟩

theorem request_positions_preserve_order_and_duplicates :
    requestPrefix rows requests requests.val.length = expected := rfl

theorem duplicate_rows_have_the_same_dependent_answer :
    let answer : Answer requests := ⟨⟨0, by decide⟩, Origin.Left⟩
    expected[0] = encode requests answer ∧ expected[2] = encode requests answer := by
  constructor <;> rfl

theorem empty_request_has_no_payload (answer : Answer requests) : answer.1.val ≠ 1 := by
  intro position
  rcases answer with ⟨index, payload⟩
  have same : index = ⟨1, by decide⟩ := Fin.ext position
  subst index
  exact Empty.elim payload

theorem left_request_has_unit_payload (payload : Payload requests.val[2].witness) :
    payload = () := by cases payload; rfl

theorem decode_preserves_position_and_origin
    (represented : ∃ answer : Answer requests, encode requests answer = ⟨3#usize, .Merged .Right⟩) :
    decodeOccurrence requests ⟨3#usize, .Merged .Right⟩ represented =
      ⟨⟨3, by decide⟩, Origin.Right⟩ := rfl

theorem decode_left_computes
    (represented : ∃ answer : Answer requests, encode requests answer = ⟨2#usize, .Left⟩) :
    decodeOccurrence requests ⟨2#usize, .Left⟩ represented = ⟨⟨2, by decide⟩, ()⟩ := rfl

theorem wrong_payload_is_unrepresented :
    ¬ ∃ answer : Answer requests, encode requests answer = ⟨2#usize, .Merged .Left⟩ := by
  rintro ⟨⟨index, payload⟩, equal⟩
  have position : index = ⟨2, by decide⟩ := Fin.ext (congrArg (fun entry => entry.producer.val) equal)
  subst index
  have evidence := congrArg factory.Occurrence.evidence equal
  cases evidence

theorem empty_request_is_unrepresented (evidence : factory.Evidence) :
    ¬ ∃ answer : Answer requests, encode requests answer = ⟨1#usize, evidence⟩ := by
  rintro ⟨answer, equal⟩
  exact empty_request_has_no_payload answer (congrArg (fun entry => entry.producer.val) equal)

theorem out_of_range_is_unrepresented (evidence : factory.Evidence) :
    ¬ ∃ answer : Answer requests, encode requests answer = ⟨4#usize, evidence⟩ := by
  rintro ⟨answer, equal⟩
  have position : answer.1.val = 4 := congrArg (fun entry => entry.producer.val) equal
  have bounded := answer.1.isLt
  simp [position, requests] at bounded

theorem rows_admitted : Presentation.admit rows 3#usize = ok (.Ok ⟨rows⟩) := by
  obtain ⟨result, returned, accepted⟩ := admit_total rows 3#usize
  have admitted := accepted.mpr (by simp [Admitted, Covered, BoundRow, rows, origin])
  rwa [admitted] at returned

/-- Opaque execution evidence does not obstruct computation from the actual storage. -/
theorem completed_answers_compute (output : Slice factory.Occurrence) (budgets : Slice Std.Usize)
    (last : Option (core.result.Result factory.Report factory.Refusal))
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets =
      ok ((last, some 8#usize), expectedBuffer)) :
    let checked : CheckedSchedule rows 3#usize requests output budgets :=
      ⟨((last, some 8#usize), expectedBuffer), rows_admitted, returned⟩
    let result := checked.presentation 8#usize rfl
    result.occurrences.map result.decode =
      [⟨⟨0, by decide⟩, Origin.Left⟩, ⟨⟨0, by decide⟩, Origin.Right⟩, ⟨⟨0, by decide⟩, Origin.Left⟩,
       ⟨⟨2, by decide⟩, ()⟩, ⟨⟨2, by decide⟩, ()⟩,
       ⟨⟨3, by decide⟩, Origin.Left⟩, ⟨⟨3, by decide⟩, Origin.Right⟩, ⟨⟨3, by decide⟩, Origin.Left⟩] := rfl

theorem checked_resume_retains_refusal (output buffer : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) (error : factory.Refusal)
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets =
      ok ((some (.Err error), none), buffer)) :
    CheckedSchedule.resume rows 3#usize rows_admitted requests output budgets =
      ok ⟨((some (.Err error), none), buffer), rows_admitted, returned⟩ :=
  CheckedSchedule.resume_return rows 3#usize rows_admitted requests output budgets _ returned

theorem empty_checked_schedule_has_no_completion (output : Slice factory.Occurrence) :
    ∃ checked : CheckedSchedule rows 3#usize requests output ⟨[], by scalar_tac⟩,
      CheckedSchedule.resume rows 3#usize rows_admitted requests output ⟨[], by scalar_tac⟩ =
      ok checked ∧ checked.result = ((none, none), output) ∧
      ∀ used, checked.result.1.2 ≠ some used := by
  refine ⟨_, CheckedSchedule.resume_empty rows 3#usize rows_admitted requests output _ rfl, rfl, ?_⟩
  intro used impossible
  cases impossible

theorem actual_schedules_complete_with_exact_storage (output : Slice factory.Occurrence)
    (capacity : 8 ≤ output.val.length) :
    ∃ fuel buffer, buffer.val = expected ++ output.val.drop 8 ∧
      buffer.val.length = output.val.length ∧
      ∀ budgets : Slice Std.Usize, fuel ≤ (budgets.val.map UScalar.val).sum →
        ∃ last, factory.controls.resume_many ⟨rows⟩ requests output budgets =
          ok ((last, some 8#usize), buffer) := by
  obtain ⟨fuel, used, buffer, written, count, length, complete⟩ :=
    resume_many_exhausts ⟨rows⟩ requests output (by simpa [request_positions_preserve_order_and_duplicates, expected] using capacity)
  have size : used = 8#usize := UScalar.eq_of_val_eq (by
    simpa [request_positions_preserve_order_and_duplicates, expected] using count)
  subst used
  exact ⟨fuel, buffer, written, length, complete⟩

theorem interleaved_zero_budgets_preserve_checkpoint (output : Slice factory.Occurrence) :
    ∃ reports₁ reports₂ final buffer,
      runMany rows requests output initial [1#usize, 0#usize, 2#usize, 0#usize, 7#usize] =
        ok ((reports₁, final), buffer) ∧
      runMany rows requests output initial [10#usize, 0#usize] = ok ((reports₂, final), buffer) :=
  run_many_partition rows requests (initial, output) (initial_outputValid _ _ _) _ _ (by simp)

theorem full_pending_insert_preserves_prior_write (budget : Std.Usize) :
    let buffer : Slice factory.Occurrence := ⟨[⟨0#usize, .Merged .Left⟩], by scalar_tac⟩
    let state : factory.State := ⟨.Insert ⟨0#usize, .Merged⟩ 1#usize (.Merged .Right), 1#usize⟩
    OutputValid rows requests (state, buffer) ∧
      factory.run rows requests buffer state budget =
        ok ((.Err (.OutputCapacity 0#usize), state), buffer) := by
  dsimp only
  constructor
  · constructor
    · simp [WellFormed, PhaseValid, TokenValid, rows, requests, factory.Token.select, Seed.origin]
    · rfl
  · exact run_stopped rows requests
      (⟨.Insert ⟨0#usize, .Merged⟩ 1#usize (.Merged .Right), 1#usize⟩,
        ⟨[⟨0#usize, .Merged .Left⟩], by scalar_tac⟩)
      .OutputCapacity budget (by simp [classification])

-- Request position determines the payload type, independently of output position.
example : True := by
  fail_if_success
    have wrong : Answer requests := ⟨(2 : Fin requests.val.length), Origin.Left⟩
  trivial

example (output buffer _other : Slice factory.Occurrence) (budgets : Slice Std.Usize)
    (last : Option (core.result.Result factory.Report factory.Refusal)) (used _otherUsed : Std.Usize)
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets = ok ((last, some used), buffer)) : True := by
  let checked : CheckedSchedule rows 3#usize requests output budgets :=
    ⟨((last, some used), buffer), rows_admitted, returned⟩
  have _actual : MinervaOrder.FinitePresentation {entry // entry ∈ buffer.val.take used.val} (Answer requests) :=
    checked.presentation used rfl
  fail_if_success
    have wrong : MinervaOrder.FinitePresentation {entry // entry ∈ _other.val.take used.val} (Answer requests) :=
      checked.presentation used rfl
  fail_if_success
    have wrong : CheckedSchedule rows 3#usize requests _other budgets := checked
  fail_if_success
    have wrong := checked.presentation _otherUsed rfl
  trivial

example (output : Slice factory.Occurrence) : True := by
  let checked : CheckedSchedule rows 3#usize requests output ⟨[], by scalar_tac⟩ :=
    ⟨((none, none), output), rows_admitted, resume_many_empty ⟨rows⟩ requests output _ rfl⟩
  fail_if_success
    have wrong := checked.presentation 0#usize rfl
  trivial

end EvidenceQuery.FactoryExamples

/-- info: 'EvidenceQuery.FactoryExamples.request_positions_preserve_order_and_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.request_positions_preserve_order_and_duplicates

/-- info: 'EvidenceQuery.FactoryExamples.duplicate_rows_have_the_same_dependent_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.duplicate_rows_have_the_same_dependent_answer

/-- info: 'EvidenceQuery.FactoryExamples.empty_request_has_no_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.empty_request_has_no_payload

/-- info: 'EvidenceQuery.FactoryExamples.left_request_has_unit_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.left_request_has_unit_payload

/-- info: 'EvidenceQuery.FactoryExamples.decode_preserves_position_and_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.decode_preserves_position_and_origin

/-- info: 'EvidenceQuery.FactoryExamples.decode_left_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.decode_left_computes

/-- info: 'EvidenceQuery.FactoryExamples.wrong_payload_is_unrepresented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.wrong_payload_is_unrepresented

/-- info: 'EvidenceQuery.FactoryExamples.empty_request_is_unrepresented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.empty_request_is_unrepresented

/-- info: 'EvidenceQuery.FactoryExamples.out_of_range_is_unrepresented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.out_of_range_is_unrepresented

/-- info: 'EvidenceQuery.FactoryExamples.rows_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.rows_admitted

/-- info: 'EvidenceQuery.FactoryExamples.completed_answers_compute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.completed_answers_compute

/-- info: 'EvidenceQuery.FactoryExamples.checked_resume_retains_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.checked_resume_retains_refusal

/-- info: 'EvidenceQuery.FactoryExamples.empty_checked_schedule_has_no_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.empty_checked_schedule_has_no_completion

/-- info: 'EvidenceQuery.FactoryExamples.actual_schedules_complete_with_exact_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.actual_schedules_complete_with_exact_storage

/-- info: 'EvidenceQuery.FactoryExamples.interleaved_zero_budgets_preserve_checkpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.interleaved_zero_budgets_preserve_checkpoint

/-- info: 'EvidenceQuery.FactoryExamples.full_pending_insert_preserves_prior_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.FactoryExamples.full_pending_insert_preserves_prior_write
