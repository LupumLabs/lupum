import EvidenceQuery.Schedule

namespace EvidenceQuery.Examples

open Aeneas Aeneas.Std Result evidence_query

private def left : Predecessor := ⟨.Left, .Left⟩
private def right : Predecessor := ⟨.Right, .Right⟩
private def merged : Slice Predecessor := ⟨[left, right], by scalar_tac⟩
private def duplicates : Slice Predecessor := ⟨[left, right, left], by scalar_tac⟩
private def truncated : Slice Predecessor := ⟨[left], by scalar_tac⟩
private def wrongOrigin : Slice Predecessor := ⟨[left, ⟨.Left, .Right⟩], by scalar_tac⟩

theorem merged_admitted : Presentation.admit merged 2#usize = ok (.Ok ⟨merged⟩) := by
  obtain ⟨result, run, iff⟩ := admit_total merged 2#usize
  have accepted := iff.mpr (by simp [Admitted, Covered, BoundRow, merged, left, right, origin])
  rwa [accepted] at run

theorem duplicate_index_admitted : Presentation.admit duplicates 3#usize = ok (.Ok ⟨duplicates⟩) := by
  obtain ⟨result, run, iff⟩ := admit_total duplicates 3#usize
  have accepted := iff.mpr (by simp [Admitted, Covered, BoundRow, duplicates, left, right, origin])
  rwa [accepted] at run

theorem missing_seed_rejected : Presentation.admit truncated 1#usize ≠ ok (.Ok ⟨truncated⟩) := by
  intro accepted
  have admitted := admitted_of_returned truncated 1#usize accepted
  simp [Admitted, Covered, BoundRow, truncated, left, origin] at admitted

theorem wrong_origin_rejected : Presentation.admit wrongOrigin 2#usize ≠ ok (.Ok ⟨wrongOrigin⟩) := by
  intro accepted
  have admitted := admitted_of_returned wrongOrigin 2#usize accepted
  simp [Admitted, Covered, BoundRow, wrongOrigin, left, origin] at admitted

theorem admission_budget_rejected : Presentation.admit merged 1#usize ≠ ok (.Ok ⟨merged⟩) := by
  intro accepted
  have admitted := admitted_of_returned merged 1#usize accepted
  have := admitted.1
  change (2 : Nat) ≤ 1 at this
  omega

theorem merged_support_preserves_distinct_contributions :
    Seed.transport .Left = Seed.transport .Right ∧ evidence .Left ≠ evidence .Right := by
  simp [Seed.transport, evidence, origin]

theorem first_origin_loses_a_result :
    evidence .Right ∈ merged.val.map (fun p => evidence p.seed) ∧
      evidence .Right ∉ truncated.val.map (fun p => evidence p.seed) := by
  simp [merged, truncated, left, right, evidence, origin]

theorem all_two_call_splits_complete (output : Slice Evidence) (first second : Std.Usize)
    (capacity : 2 ≤ output.val.length) (fuel : 4 ≤ first.val + second.val) :
    ∃ initialReport cost buffer,
      controls.resume_twice ⟨merged⟩ output first second =
        ok ((initialReport, .Ok ⟨.Complete, cost⟩, some 2#usize), buffer) ∧
      buffer.val.take 2 = [evidence .Left, evidence .Right] ∧
      buffer.val.length = output.val.length ∧
      (charged initialReport).val + cost.val = 4 ∧
      (charged initialReport).val ≤ first.val ∧ cost.val ≤ second.val ∧
      buffer.val = [evidence .Left, evidence .Right] ++ output.val.drop 2 := by
  have result := resume_twice_completes ⟨merged⟩ output first second capacity fuel
  have size : Slice.len merged = 2#usize := UScalar.eq_of_val_eq (by simp [merged])
  rw [size] at result
  simpa [merged, left, right] using result

theorem duplicate_visits_cost_six (output : Slice Evidence) (first second : Std.Usize)
    (capacity : 3 ≤ output.val.length) (fuel : 6 ≤ first.val + second.val) :
    ∃ initialReport cost buffer,
      controls.resume_twice ⟨duplicates⟩ output first second =
        ok ((initialReport, .Ok ⟨.Complete, cost⟩, some 3#usize), buffer) ∧
      buffer.val.take 3 = [evidence .Left, evidence .Right, evidence .Left] ∧
      buffer.val.length = output.val.length ∧
      (charged initialReport).val + cost.val = 6 ∧
      (charged initialReport).val ≤ first.val ∧ cost.val ≤ second.val ∧
      buffer.val = [evidence .Left, evidence .Right, evidence .Left] ++ output.val.drop 3 := by
  have result := resume_twice_completes ⟨duplicates⟩ output first second capacity fuel
  have size : Slice.len duplicates = 3#usize := UScalar.eq_of_val_eq (by simp [duplicates])
  rw [size] at result
  simpa [duplicates, left, right] using result

theorem all_finite_schedules_complete (output : Slice Evidence) (budgets : List Std.Usize)
    (nonempty : budgets ≠ []) (capacity : 2 ≤ output.val.length)
    (fuel : 4 ≤ (budgets.map UScalar.val).sum) :
    ∃ reports final buffer, runMany merged output initial budgets = ok ((reports, final), buffer) ∧
      final.phase = .Complete ∧ final.used.val = 2 ∧
      buffer.val = [evidence .Left, evidence .Right] ++ output.val.drop 2 ∧
      List.Forall₂ (fun r b => (charged r).val ≤ b.val) reports budgets ∧
      (reports.map (fun r => (charged r).val)).sum = 4 := by
  have result := run_many_completes merged output initial budgets
    (initial_wellFormed _ _) nonempty capacity (by simpa [spent, initial, merged] using fuel)
  simpa [merged, left, right, initial, spent] using result

theorem zero_schedules_keep_pending_output (output : Slice Evidence) (count : Nat) :
    runMany merged output initial (List.replicate count 0#usize) =
      ok ((List.replicate count (.Ok ⟨.Suspended, 0#usize⟩), initial), output) :=
  run_many_zero _ _ _ _ (by simp [Pending, merged, initial])

theorem interleaved_zero_budgets_agree (output : Slice Evidence) (capacity : 2 ≤ output.val.length) :
    ∃ first second buffer,
      runMany merged output initial [1#usize, 0#usize, 1#usize, 0#usize, 1#usize, 0#usize, 1#usize] =
        ok ((first, ⟨.Complete, Slice.len merged⟩), buffer) ∧
      runMany merged output initial [4#usize] =
        ok ((second, ⟨.Complete, Slice.len merged⟩), buffer) ∧
      (first.map (fun r => (charged r).val)).sum =
        (second.map (fun r => (charged r).val)).sum := by
  apply run_many_partition_independent merged output initial _ _ (initial_wellFormed _ _)
      (by simp) (by simp) capacity <;> simp [merged, initial, spent]

theorem capacity_retries_keep_earlier_write :
    let buffer : Slice Evidence := ⟨[evidence .Left], by scalar_tac⟩
    let state : evidence_query.State := ⟨.Continuation 1#usize .Merged, 1#usize⟩
    WellFormed merged buffer state ∧
      runMany merged buffer state [1#usize, 5#usize, 2#usize] =
        ok ((List.replicate 3 (.Err (.OutputCapacity 0#usize)), state), buffer) := by
  dsimp only
  constructor
  · simp [WellFormed, PhaseValid, merged, left]
  · have full (budget : Std.Usize) (positive : budget ≠ 0#usize) :=
      run_full merged (⟨[evidence .Left], by scalar_tac⟩ : Slice Evidence)
        1#usize .Merged budget (by simp [merged])
        (UScalar.eq_of_val_eq (by simp)) positive
    simp! [runMany, full 1#usize (by decide), full 5#usize (by decide), full 2#usize (by decide)]

theorem scheduled_duplicate_visits_cost_six (output : Slice Evidence) (budgets : Slice Std.Usize)
    (nonempty : budgets.val ≠ []) (capacity : 3 ≤ output.val.length)
    (fuel : 6 ≤ (budgets.val.map UScalar.val).sum) :
    ∃ reports cost buffer,
      runMany duplicates output initial budgets.val =
        ok ((reports, ⟨.Complete, 3#usize⟩), buffer) ∧
      controls.resume_many ⟨duplicates⟩ output budgets =
        ok ((some (.Ok ⟨.Complete, cost⟩), some 3#usize), buffer) ∧
      reports.getLast? = some (.Ok ⟨.Complete, cost⟩) ∧
      buffer.val = [evidence .Left, evidence .Right, evidence .Left] ++ output.val.drop 3 ∧
      List.Forall₂ (fun r b => (charged r).val ≤ b.val) reports budgets.val ∧
      (reports.map (fun r => (charged r).val)).sum = 6 := by
  have result := resume_many_completes ⟨duplicates⟩ output budgets nonempty capacity fuel
  have size : Slice.len duplicates = 3#usize := UScalar.eq_of_val_eq (by simp [duplicates])
  rw [size] at result
  simpa [duplicates, left, right] using result

theorem scheduled_zero_budgets_preserve_output (output : Slice Evidence) (budgets : Slice Std.Usize)
    (count : Nat) (zero : budgets.val = List.replicate count 0#usize) :
    controls.resume_many ⟨merged⟩ output budgets =
      ok (((List.replicate count (.Ok ⟨.Suspended, 0#usize⟩)).getLast?, none), output) := by
  have returned := zero_schedules_keep_pending_output output count
  rw [← zero] at returned
  exact resume_many_returned ⟨merged⟩ output output budgets _ initial returned (by simp [initial])

-- A complete presentation is indexed by the actual returned occurrences.
example (rows : Slice Predecessor) (buffer _other : Slice Evidence) (state : evidence_query.State)
    (_valid : WellFormed rows buffer state) (_complete : state.phase = .Complete)
    (_covered : Covered rows.val false false) : True := by
  fail_if_success
    have wrong : MinervaOrder.FinitePresentation {e // e ∈ _other.val.take state.used.val} Evidence :=
      completedPresentation rows buffer state _valid _complete _covered
  trivial

example (output buffer _other : Slice Evidence) (budgets : Slice Std.Usize)
    (last : Option (core.result.Result Report QueryError)) (used : Std.Usize)
    (_returned : controls.resume_many ⟨merged⟩ output budgets = ok ((last, some used), buffer)) : True := by
  have _actual : MinervaOrder.FinitePresentation {e // e ∈ buffer.val.take used.val} Evidence :=
    scheduledCompletedPresentation merged 2#usize merged_admitted output buffer budgets last used _returned
  fail_if_success
    have wrong : MinervaOrder.FinitePresentation {e // e ∈ _other.val.take used.val} Evidence :=
      scheduledCompletedPresentation merged 2#usize merged_admitted output buffer budgets last used _returned
  trivial

end EvidenceQuery.Examples

/-- info: 'EvidenceQuery.Examples.merged_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.merged_admitted

/-- info: 'EvidenceQuery.Examples.duplicate_index_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.duplicate_index_admitted

/-- info: 'EvidenceQuery.Examples.missing_seed_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.missing_seed_rejected

/-- info: 'EvidenceQuery.Examples.wrong_origin_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.wrong_origin_rejected

/-- info: 'EvidenceQuery.Examples.admission_budget_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.admission_budget_rejected

/-- info: 'EvidenceQuery.Examples.merged_support_preserves_distinct_contributions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.merged_support_preserves_distinct_contributions

/-- info: 'EvidenceQuery.Examples.first_origin_loses_a_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.first_origin_loses_a_result

/-- info: 'EvidenceQuery.Examples.all_two_call_splits_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.all_two_call_splits_complete

/-- info: 'EvidenceQuery.Examples.duplicate_visits_cost_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.duplicate_visits_cost_six

/-- info: 'EvidenceQuery.Examples.all_finite_schedules_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.all_finite_schedules_complete

/-- info: 'EvidenceQuery.Examples.zero_schedules_keep_pending_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.zero_schedules_keep_pending_output

/-- info: 'EvidenceQuery.Examples.interleaved_zero_budgets_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.interleaved_zero_budgets_agree

/-- info: 'EvidenceQuery.Examples.capacity_retries_keep_earlier_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.capacity_retries_keep_earlier_write

/-- info: 'EvidenceQuery.Examples.scheduled_duplicate_visits_cost_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.scheduled_duplicate_visits_cost_six

/-- info: 'EvidenceQuery.Examples.scheduled_zero_budgets_preserve_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Examples.scheduled_zero_budgets_preserve_output
