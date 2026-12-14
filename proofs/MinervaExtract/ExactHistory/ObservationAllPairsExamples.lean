import ExactHistory.ObservationAllPairs

namespace ExactHistory.Observation.AllPairsExamples

open Aeneas Aeneas.Std Result exact_history physical observation

private def empty {A : Type} : Slice A := ⟨[], by simp⟩
private def endpoint : Endpoint := ⟨0#usize, .Seed⟩
private def observer : Observer :=
  ⟨⟨⟨[endpoint, endpoint], by scalar_tac⟩, ⟨[endpoint], by scalar_tac⟩, empty, empty⟩, empty⟩
private def fact (output : Std.Usize) : Fact := .Offer (.Pair output 0#usize) .Seed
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
@[local simp] private theorem sub7 : 7#usize - 1#usize = ok 6#usize := sub_one _ _ (by decide)

private theorem endpoint_empty (events : Slice Selection) (word : Slice Std.Usize)
    (id : EndpointId) (budget subject : Std.Usize) :
    Observer.endpoint_loop events word 0#usize id budget subject .Seed true false 0#usize =
      ok (.Ok (⟨subject, true⟩, budget)) := by
  rw [Observer.endpoint_loop, loop]
  simp [Observer.endpoint_loop.body]

private theorem record_first_three : Observer.record observer .Seed (.Pair 0#usize 0#usize) 3#usize =
    ok (.Ok (some (fact 0#usize), 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, observer, endpoint, empty, fact, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_first_four : Observer.record observer .Seed (.Pair 0#usize 0#usize) 4#usize =
    ok (.Ok (some (fact 0#usize), 1#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, observer, endpoint, empty, fact, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_first_seven : Observer.record observer .Seed (.Pair 0#usize 0#usize) 7#usize =
    ok (.Ok (some (fact 0#usize), 4#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, observer, endpoint, empty, fact, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_second : Observer.record observer .Seed (.Pair 1#usize 0#usize) 3#usize =
    ok (.Ok (some (fact 1#usize), 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, observer, endpoint, empty, fact, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private def onePair (output : Std.Usize) (buffer : Slice Fact) (used next budget rest : Std.Usize)
    (room : used.val < buffer.val.length) (advance : next.val = used.val + 1)
    (recorded : Observer.record observer .Seed (.Pair output 0#usize) budget =
      ok (.Ok (some (fact output), rest))) :
    PairsEvidence observer .Seed output buffer used budget 0#usize
      (.Ok (next, rest), buffer.set used (fact output)) :=
  .step (next := 1#usize) (middle := ((next, rest), buffer.set used (fact output)))
    (by decide) (by decide) ⟨some (fact output), rest, recorded, rfl, room, advance, rfl⟩
    (.stop (by change ¬(1 : Nat) < 1; omega))

private def successTrace : AllPairsEvidence observer .Seed storage 0#usize 8#usize 0#usize
    (.Ok (2#usize, 0#usize), (storage.set 0#usize (fact 0#usize)).set 1#usize (fact 1#usize)) :=
  .step (rest := 7#usize) (next := 1#usize)
    (middle := ((1#usize, 4#usize), storage.set 0#usize (fact 0#usize)))
    (by decide) (by decide) (by decide)
    (onePair _ _ _ _ _ _ (by decide) (by decide) record_first_seven)
    (.step (rest := 3#usize) (next := 2#usize)
      (middle := ((2#usize, 0#usize), (storage.set 0#usize (fact 0#usize)).set 1#usize (fact 1#usize)))
      (by decide) (by decide) (by decide)
      (onePair _ _ _ _ _ _ (by decide) (by decide) record_second)
      (.stop (by change ¬(2 : Nat) < 2; omega)))

private def outerRefusal : AllPairsEvidence observer .Seed storage 0#usize 4#usize 0#usize
    (.Err .WorkBudget, storage.set 0#usize (fact 0#usize)) :=
  .step (rest := 3#usize) (next := 1#usize)
    (middle := ((1#usize, 0#usize), storage.set 0#usize (fact 0#usize)))
    (by decide) (by decide) (by decide)
    (onePair _ _ _ _ _ _ (by decide) (by decide) record_first_three)
    (.budgetRefused (by decide))

private def innerRefusal : AllPairsEvidence observer .Seed storage 0#usize 5#usize 0#usize
    (.Err .WorkBudget, storage.set 0#usize (fact 0#usize)) :=
  .step (rest := 4#usize) (next := 1#usize)
    (middle := ((1#usize, 1#usize), storage.set 0#usize (fact 0#usize)))
    (by decide) (by decide) (by decide)
    (onePair _ _ _ _ _ _ (by decide) (by decide) record_first_four)
    (.refused (rest := 0#usize) (by decide) (by decide)
      (.refused .WorkBudget (by decide)
        (append_refusal _ _ _ _ _ _ _ (by simp [Observer.record]))))

private def smallStorage : Slice Fact := ⟨[sentinel], by scalar_tac⟩

private def capacityRefusal : AllPairsEvidence observer .Seed smallStorage 0#usize 8#usize 0#usize
    (.Err .OutputCapacity, smallStorage.set 0#usize (fact 0#usize)) :=
  .step (rest := 7#usize) (next := 1#usize)
    (middle := ((1#usize, 4#usize), smallStorage.set 0#usize (fact 0#usize)))
    (by decide) (by decide) (by decide)
    (onePair _ _ _ _ _ _ (by decide) (by decide) record_first_seven)
    (.refused (rest := 3#usize) (by decide) (by decide)
      (.refused .OutputCapacity (by decide)
        (append_capacity _ _ _ _ _ _ _ _ record_second (by rfl))))

theorem zero_outputs_complete_without_work (buffer : Slice Fact) (used : Std.Usize) :
    Observer.all_pairs ⟨⟨empty, empty, empty, empty⟩, empty⟩ .Seed buffer used 0#usize =
      ok (.Ok (used, 0#usize), buffer) :=
  (AllPairsEvidence.stop (observer := ⟨⟨empty, empty, empty, empty⟩, empty⟩)
    (boundary := .Seed) (storage := buffer) (used := used) (budget := 0#usize)
    (output := 0#usize) (by simp [empty])).returned

theorem zero_budget_refuses_before_pairs :
    Observer.all_pairs observer .Seed storage 0#usize 0#usize = ok (.Err .WorkBudget, storage) :=
  (AllPairsEvidence.budgetRefused (observer := observer) (boundary := .Seed)
    (storage := storage) (used := 0#usize) (output := 0#usize) (by decide)).returned

theorem two_outputs_preserve_order_and_frame :
    Observer.all_pairs observer .Seed storage 0#usize 8#usize =
        ok (.Ok (2#usize, 0#usize), (storage.set 0#usize (fact 0#usize)).set 1#usize (fact 1#usize)) ∧
      successTrace.facts = [fact 0#usize, fact 1#usize] ∧
      successTrace.outerCharges = 2 ∧ successTrace.finalOutput = 2#usize ∧
      ((storage.set 0#usize (fact 0#usize)).set 1#usize (fact 1#usize)).val =
        [fact 0#usize, fact 1#usize, sentinel] := ⟨successTrace.returned, rfl, rfl, rfl, rfl⟩

theorem outer_refusal_keeps_prior_output :
    Observer.all_pairs observer .Seed storage 0#usize 4#usize =
        ok (.Err .WorkBudget, storage.set 0#usize (fact 0#usize)) ∧
      outerRefusal.facts = [fact 0#usize] ∧ outerRefusal.outerCharges = 1 ∧
      outerRefusal.finalOutput = 1#usize := ⟨outerRefusal.returned, rfl, rfl, rfl⟩

theorem inner_refusal_keeps_prior_output_and_charge :
    Observer.all_pairs observer .Seed storage 0#usize 5#usize =
        ok (.Err .WorkBudget, storage.set 0#usize (fact 0#usize)) ∧
      innerRefusal.facts = [fact 0#usize] ∧ innerRefusal.outerCharges = 2 ∧
      innerRefusal.finalOutput = 1#usize := ⟨innerRefusal.returned, rfl, rfl, rfl⟩

theorem capacity_refusal_retains_actual_prefix :
    Observer.all_pairs observer .Seed smallStorage 0#usize 8#usize =
        ok (.Err .OutputCapacity, smallStorage.set 0#usize (fact 0#usize)) ∧
      capacityRefusal.facts = [fact 0#usize] ∧ capacityRefusal.finalUsed = 1#usize ∧
      capacityRefusal.finalBudget = 3#usize := ⟨capacityRefusal.returned, rfl, rfl, rfl⟩

theorem refusal_is_certified :
    ∃ evidence, allPairsWithEvidence observer .Seed storage 0#usize 5#usize (by decide) =
      ok ⟨(.Err .WorkBudget, storage.set 0#usize (fact 0#usize)), evidence⟩ :=
  (allPairsWithEvidence_returned _ _ _ _ _ _ _).mp innerRefusal.returned

private def noInputs : Observer :=
  ⟨⟨⟨[endpoint, endpoint], by scalar_tac⟩, empty, empty, empty⟩, empty⟩

private def emptyPairsTrace : AllPairsEvidence noInputs .Seed empty 0#usize 2#usize 0#usize
    (.Ok (0#usize, 0#usize), empty) :=
  .step (rest := 1#usize) (next := 1#usize) (middle := ((0#usize, 1#usize), empty))
    (by decide) (by decide) (by decide) (.stop (by simp [noInputs, empty]))
    (.step (rest := 0#usize) (next := 2#usize) (middle := ((0#usize, 0#usize), empty))
      (by decide) (by decide) (by decide) (.stop (by simp [noInputs, empty]))
      (.stop (by change ¬(2 : Nat) < 2; omega)))

theorem empty_pair_results_still_charge_outputs :
    Observer.all_pairs noInputs .Seed empty 0#usize 2#usize =
        ok (.Ok (0#usize, 0#usize), empty) ∧
      emptyPairsTrace.facts = [] ∧ emptyPairsTrace.outerCharges = 2 :=
  ⟨emptyPairsTrace.returned, rfl, rfl⟩

private def mixed : Observer :=
  ⟨⟨⟨[⟨1#usize, .Seed⟩, endpoint], by scalar_tac⟩,
    ⟨[endpoint], by scalar_tac⟩, empty, empty⟩, empty⟩

private theorem record_absent : Observer.record mixed .Seed (.Pair 0#usize 0#usize) 7#usize =
    ok (.Ok (none, 4#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, mixed, endpoint, empty, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_present : Observer.record mixed .Seed (.Pair 1#usize 0#usize) 3#usize =
    ok (.Ok (some (fact 1#usize), 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, mixed, endpoint, empty, fact, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private def mixedTrace : AllPairsEvidence mixed .Seed storage 0#usize 8#usize 0#usize
    (.Ok (1#usize, 0#usize), storage.set 0#usize (fact 1#usize)) :=
  .step (rest := 7#usize) (next := 1#usize) (middle := ((0#usize, 4#usize), storage))
    (by decide) (by decide) (by decide)
    (.step (next := 1#usize) (middle := ((0#usize, 4#usize), storage)) (by decide) (by decide)
      ⟨none, 4#usize, record_absent, rfl, rfl, rfl⟩
      (.stop (by change ¬(1 : Nat) < 1; omega)))
    (.step (rest := 3#usize) (next := 2#usize)
      (middle := ((1#usize, 0#usize), storage.set 0#usize (fact 1#usize)))
      (by decide) (by decide) (by decide)
      (.step (next := 1#usize) (middle := ((1#usize, 0#usize), storage.set 0#usize (fact 1#usize)))
        (by decide) (by decide) ⟨some (fact 1#usize), 0#usize, record_present, rfl, by decide, rfl, rfl⟩
        (.stop (by change ¬(1 : Nat) < 1; omega)))
      (.stop (by change ¬(2 : Nat) < 2; omega)))

theorem absent_pair_continues_to_later_fact :
    Observer.all_pairs mixed .Seed storage 0#usize 8#usize =
        ok (.Ok (1#usize, 0#usize), storage.set 0#usize (fact 1#usize)) ∧
      mixedTrace.facts = [fact 1#usize] ∧ mixedTrace.chargedOutputs = [0#usize, 1#usize] :=
  ⟨mixedTrace.returned, rfl, rfl⟩

private def wide : Observer :=
  ⟨⟨⟨[endpoint], by scalar_tac⟩, ⟨[endpoint, endpoint], by scalar_tac⟩, empty, empty⟩, empty⟩

private theorem record_wide : Observer.record wide .Seed (.Pair 0#usize 0#usize) 3#usize =
    ok (.Ok (some (fact 0#usize), 0#usize)) := by
  simp (disch := decide) [Observer.record, Observer.available, Observer.endpoint, endpoint_empty,
    slice_index, wide, endpoint, empty, fact, Fact.initial, core.result.Result.Insts.CoreOpsTry.branch]

private def partialTrace : AllPairsEvidence wide .Seed storage 0#usize 4#usize 0#usize
    (.Err .WorkBudget, storage.set 0#usize (fact 0#usize)) :=
  .refused (rest := 3#usize) (by decide) (by decide)
    (.step (next := 1#usize) (middle := ((1#usize, 0#usize), storage.set 0#usize (fact 0#usize)))
      (by decide) (by decide) ⟨some (fact 0#usize), 0#usize, record_wide, rfl, by decide, rfl, rfl⟩
      (.refused .WorkBudget (by decide)
        (append_refusal _ _ _ _ _ _ _ (by simp [Observer.record]))))

theorem refusing_child_keeps_its_own_write :
    Observer.all_pairs wide .Seed storage 0#usize 4#usize =
        ok (.Err .WorkBudget, storage.set 0#usize (fact 0#usize)) ∧
      partialTrace.facts = [fact 0#usize] ∧ partialTrace.finalUsed = 1#usize ∧
      partialTrace.chargedOutputs = [0#usize] := ⟨partialTrace.returned, rfl, rfl, rfl⟩

end ExactHistory.Observation.AllPairsExamples

/-- info: 'ExactHistory.Observation.AllPairsExamples.zero_outputs_complete_without_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.zero_outputs_complete_without_work

/-- info: 'ExactHistory.Observation.AllPairsExamples.zero_budget_refuses_before_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.zero_budget_refuses_before_pairs

/-- info: 'ExactHistory.Observation.AllPairsExamples.two_outputs_preserve_order_and_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.two_outputs_preserve_order_and_frame

/-- info: 'ExactHistory.Observation.AllPairsExamples.outer_refusal_keeps_prior_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.outer_refusal_keeps_prior_output

/-- info: 'ExactHistory.Observation.AllPairsExamples.inner_refusal_keeps_prior_output_and_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.inner_refusal_keeps_prior_output_and_charge

/-- info: 'ExactHistory.Observation.AllPairsExamples.capacity_refusal_retains_actual_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.capacity_refusal_retains_actual_prefix

/-- info: 'ExactHistory.Observation.AllPairsExamples.refusal_is_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.refusal_is_certified

/-- info: 'ExactHistory.Observation.AllPairsExamples.empty_pair_results_still_charge_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.empty_pair_results_still_charge_outputs

/-- info: 'ExactHistory.Observation.AllPairsExamples.absent_pair_continues_to_later_fact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.absent_pair_continues_to_later_fact

/-- info: 'ExactHistory.Observation.AllPairsExamples.refusing_child_keeps_its_own_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsExamples.refusing_child_keeps_its_own_write
