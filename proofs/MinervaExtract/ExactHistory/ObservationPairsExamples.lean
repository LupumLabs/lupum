import ExactHistory.ObservationPairs

namespace ExactHistory.Observation.PairsExamples

open Aeneas Aeneas.Std Result exact_history physical observation

private def empty {A : Type} : Slice A := ⟨[], by simp⟩
private def endpoint : Endpoint := ⟨0#usize, .Seed⟩
private def observer : Observer :=
  ⟨⟨⟨[endpoint], by scalar_tac⟩, ⟨[endpoint, endpoint], by scalar_tac⟩, empty, empty⟩, empty⟩
private def first : Fact := .Offer (.Pair 0#usize 0#usize) .Seed
private def second : Fact := .Offer (.Pair 0#usize 1#usize) .Seed
private def sentinel : Fact := .Lost (.OutputSite 7#usize) 9#usize
private def storage : Slice Fact := ⟨[sentinel, sentinel, sentinel], by scalar_tac⟩

private theorem sub_one (x y : Std.Usize) (value : x.val = y.val + 1) :
    x - 1#usize = ok y := by
  obtain ⟨rest, run, bound⟩ := WP.spec_imp_exists
    (Std.Usize.sub_spec (x := x) (y := 1#usize) (by scalar_tac))
  have same : rest = y := UScalar.eq_of_val_eq (by scalar_tac)
  rwa [same] at run

@[local simp] private theorem sub1 : 1#usize - 1#usize = ok 0#usize := sub_one _ _ (by decide)
@[local simp] private theorem sub2 : 2#usize - 1#usize = ok 1#usize := sub_one _ _ (by decide)
@[local simp] private theorem sub3 : 3#usize - 1#usize = ok 2#usize := sub_one _ _ (by decide)
@[local simp] private theorem sub4 : 4#usize - 1#usize = ok 3#usize := sub_one _ _ (by decide)
@[local simp] private theorem sub5 : 5#usize - 1#usize = ok 4#usize := sub_one _ _ (by decide)
@[local simp] private theorem sub6 : 6#usize - 1#usize = ok 5#usize := sub_one _ _ (by decide)

private theorem endpoint_empty (events : Slice Selection) (word : Slice Std.Usize)
    (id : EndpointId) (budget subject : Std.Usize) :
    Observer.endpoint_loop events word 0#usize id budget subject .Seed true false 0#usize =
      ok (.Ok (⟨subject, true⟩, budget)) := by
  rw [Observer.endpoint_loop, loop]
  simp [Observer.endpoint_loop.body]

private theorem record_first : Observer.record observer .Seed (.Pair 0#usize 0#usize) 3#usize =
    ok (.Ok (some first, 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index,
    observer, endpoint, empty, first, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_first_six : Observer.record observer .Seed (.Pair 0#usize 0#usize) 6#usize =
    ok (.Ok (some first, 3#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, observer, endpoint, empty, first, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_second : Observer.record observer .Seed (.Pair 0#usize 1#usize) 3#usize =
    ok (.Ok (some second, 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, observer, endpoint, empty, second, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private def firstAppend (buffer : Slice Fact) (inside : 0 < buffer.val.length)
    (budget rest : Std.Usize)
    (recorded : Observer.record observer .Seed (.Pair 0#usize 0#usize) budget =
      ok (.Ok (some first, rest))) :
    AppendEvidence observer .Seed (.Pair 0#usize 0#usize) buffer 0#usize budget
      ((1#usize, rest), buffer.set 0#usize first) :=
  ⟨some first, rest, recorded, rfl, inside, by rfl, rfl⟩

private def budgetTrace : PairsEvidence observer .Seed 0#usize storage 0#usize 3#usize 0#usize
    (.Err .WorkBudget, storage.set 0#usize first) :=
  .step (next := 1#usize) (by decide) (by decide)
    (firstAppend storage (by decide) 3#usize 0#usize record_first)
    (.refused .WorkBudget (by decide)
      (append_refusal _ _ _ _ _ _ _ (by simp [Observer.record])))

private def smallStorage : Slice Fact := ⟨[sentinel], by scalar_tac⟩

private def capacityTrace : PairsEvidence observer .Seed 0#usize smallStorage 0#usize 6#usize 0#usize
    (.Err .OutputCapacity, smallStorage.set 0#usize first) :=
  .step (next := 1#usize) (by decide) (by decide)
    (firstAppend smallStorage (by decide) 6#usize 3#usize record_first_six)
    (.refused .OutputCapacity (by decide)
      (append_capacity _ _ _ _ _ _ _ _ record_second (by rfl)))

private def successTrace : PairsEvidence observer .Seed 0#usize storage 0#usize 6#usize 0#usize
    (.Ok (2#usize, 0#usize), (storage.set 0#usize first).set 1#usize second) :=
  .step (next := 1#usize) (by decide) (by decide)
    (firstAppend storage (by decide) 6#usize 3#usize record_first_six)
    (.step (next := 2#usize)
      (middle := ((2#usize, 0#usize), (storage.set 0#usize first).set 1#usize second))
      (by decide) (by decide)
      ⟨some second, 0#usize, record_second, rfl, by decide, by rfl, rfl⟩
      (.stop (by change ¬(2 : Nat) < 2; omega)))

private def unavailableObserver : Observer :=
  ⟨⟨⟨[endpoint], by scalar_tac⟩, ⟨[⟨1#usize, .Seed⟩], by scalar_tac⟩, empty, empty⟩, empty⟩

private theorem record_none : Observer.record unavailableObserver .Seed (.Pair 0#usize 0#usize) 3#usize =
    ok (.Ok (none, 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, unavailableObserver, endpoint, empty, Fact.initial,
    core.result.Result.Insts.CoreOpsTry.branch]

private def noFactTrace : PairsEvidence unavailableObserver .Seed 0#usize empty 0#usize 3#usize 0#usize
    (.Ok (0#usize, 0#usize), empty) :=
  .step (next := 1#usize) (middle := ((0#usize, 0#usize), empty)) (by decide) (by decide)
    ⟨none, 0#usize, record_none, rfl, rfl, rfl⟩
    (.stop (by change ¬(1 : Nat) < 1; omega))

theorem empty_inputs_preserve_state (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget : Std.Usize) :
    Observer.pairs ⟨⟨empty, empty, empty, empty⟩, empty⟩ boundary output storage used budget =
      ok (.Ok (used, budget), storage) :=
  (PairsEvidence.stop (observer := ⟨⟨empty, empty, empty, empty⟩, empty⟩)
    (boundary := boundary) (output := output) (storage := storage) (used := used)
    (budget := budget) (input := 0#usize) (by simp [empty])).returned

theorem budget_refusal_keeps_write :
    Observer.pairs observer .Seed 0#usize storage 0#usize 3#usize =
        ok (.Err .WorkBudget, storage.set 0#usize first) ∧
      (storage.set 0#usize first).val = [first, sentinel, sentinel] ∧
      budgetTrace.facts = [first] ∧ budgetTrace.finalUsed = 1#usize ∧
      budgetTrace.finalInput = 1#usize ∧ budgetTrace.finalBudget = 0#usize :=
  ⟨budgetTrace.returned, rfl, rfl, rfl, rfl, rfl⟩

theorem capacity_refusal_keeps_write :
    Observer.pairs observer .Seed 0#usize smallStorage 0#usize 6#usize =
        ok (.Err .OutputCapacity, smallStorage.set 0#usize first) ∧
      capacityTrace.facts = [first] ∧ capacityTrace.finalUsed = 1#usize ∧
      capacityTrace.finalInput = 1#usize ∧ capacityTrace.finalBudget = 3#usize :=
  ⟨capacityTrace.returned, rfl, rfl, rfl, rfl⟩

theorem success_keeps_order_and_frame :
    Observer.pairs observer .Seed 0#usize storage 0#usize 6#usize =
        ok (.Ok (2#usize, 0#usize), (storage.set 0#usize first).set 1#usize second) ∧
      ((storage.set 0#usize first).set 1#usize second).val = [first, second, sentinel] ∧
      successTrace.facts = [first, second] ∧ successTrace.finalInput = 2#usize :=
  ⟨successTrace.returned, rfl, rfl, rfl⟩

theorem refusal_is_certified :
    ∃ evidence, pairsWithEvidence observer .Seed 0#usize storage 0#usize 3#usize (by decide) =
      ok ⟨(.Err .WorkBudget, storage.set 0#usize first), evidence⟩ :=
  (pairsWithEvidence_returned _ _ _ _ _ _ _ _).mp budgetTrace.returned

theorem no_fact_needs_no_storage :
    Observer.pairs unavailableObserver .Seed 0#usize empty 0#usize 3#usize =
        ok (.Ok (0#usize, 0#usize), empty) ∧ noFactTrace.facts = [] ∧ noFactTrace.finalInput = 1#usize :=
  ⟨noFactTrace.returned, rfl, rfl⟩

theorem invalid_output_remains_outer_failure :
    pairsWithEvidence observer .Seed 9#usize storage 0#usize 3#usize (by decide) =
      fail .arrayOutOfBounds := by
  have failed : Observer.append observer .Seed (.Pair 9#usize 0#usize) storage 0#usize 3#usize =
      fail .arrayOutOfBounds :=
    append_fail _ _ _ _ _ _ _ (by
      simp [Observer.record, Observer.available, Observer.endpoint, Slice.index_usize,
        observer, endpoint, empty])
  have raw : Observer.pairs observer .Seed 9#usize storage 0#usize 3#usize = fail .arrayOutOfBounds := by
    have inside : 0#usize < Slice.len observer.tables.inputs := by decide
    rw [Observer.pairs, Observer.pairs_loop, loop]
    simp [Observer.pairs_loop.body, inside, failed]
  unfold pairsWithEvidence
  split <;> simp_all

end ExactHistory.Observation.PairsExamples

/-- info: 'ExactHistory.Observation.PairsExamples.empty_inputs_preserve_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.empty_inputs_preserve_state

/-- info: 'ExactHistory.Observation.PairsExamples.budget_refusal_keeps_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.budget_refusal_keeps_write

/-- info: 'ExactHistory.Observation.PairsExamples.capacity_refusal_keeps_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.capacity_refusal_keeps_write

/-- info: 'ExactHistory.Observation.PairsExamples.success_keeps_order_and_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.success_keeps_order_and_frame

/-- info: 'ExactHistory.Observation.PairsExamples.refusal_is_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.refusal_is_certified

/-- info: 'ExactHistory.Observation.PairsExamples.no_fact_needs_no_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.no_fact_needs_no_storage

/-- info: 'ExactHistory.Observation.PairsExamples.invalid_output_remains_outer_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsExamples.invalid_output_remains_outer_failure
