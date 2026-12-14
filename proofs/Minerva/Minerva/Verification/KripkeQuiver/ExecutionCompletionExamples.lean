import Minerva.Verification.KripkeQuiver.ExecutionCompletion
import Minerva.Verification.KripkeQuiver.AdmissionExamples

/-! Finite controls for actual bounded interpretation. Constructor-derived
    examples and explicit supplied-view controls are kept distinct. -/

namespace Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private def literalUsizeEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def falseUsizeEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun _ _ => ok false, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def poisonedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private abbrev CycleModel := kripke.Model Unit Unit Std.Usize Unit

private def cycleModel : CycleModel where
  corecmpEqInst := unitEq
  initial _ _ := ok (.Ok (some ()))
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private abbrev cycleLabels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev cycleArrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev cycleSlots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev cycleQuiver : potentia.quiver.Quiv Unit 2#usize 2#usize :=
  ⟨cycleLabels, cycleArrows, 0#u8⟩
private abbrev cycleActions : alloc.vec.Vec Std.Usize :=
  ⟨[7#usize, 7#usize], by simp; scalar_tac⟩
private abbrev cycleView : View Unit Unit Std.Usize Unit 2#usize 2#usize :=
  ⟨(), cycleQuiver, cycleSlots, cycleActions⟩
private abbrev cycleRoot : potentia.quiver.Vertex Unit 2#usize 2#usize :=
  ⟨cycleQuiver, 0#usize⟩

private theorem cycle_constructor :
    kripke_quiver.ClosedView.new cycleModel literalUsizeEq () cycleLabels
      cycleArrows cycleSlots 2#usize = ok (.Ok cycleView) := by
  exact AdmissionExamples.equal_labels_constructor.1

private theorem cycle_ne_sound : NeAcceptSound cycleModel := by
  intro x y _
  cases x
  cases y
  rfl

private theorem cycle_state_sound : Kripke.EqSound cycleModel := by
  intro x y _
  cases x
  cases y
  rfl

private theorem range_step (start finish nextStart : Std.Usize)
    (before : start.val < finish.val) (value : nextStart.val = start.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (⟨start, finish⟩ : core.ops.range.Range Std.Usize) =
      ok (some start, (⟨nextStart, finish⟩ : core.ops.range.Range Std.Usize)) := by
  obtain ⟨⟨selected, next⟩, returned, selectedValue, nextValue, nextEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec (⟨start, finish⟩) before)
  have sameStart : next.start = nextStart :=
    UScalar.eq_of_val_eq (by simpa using nextValue.trans value.symm)
  have sameNext : next = (⟨nextStart, finish⟩ : core.ops.range.Range Std.Usize) := by
    cases next
    simp_all
  simpa only [selectedValue, sameNext] using returned

private theorem cycle_initial :
    kripke_quiver.ClosedView.admit_initial 2#usize 2#usize cycleModel literalUsizeEq
      () () 0#usize 0#usize 1#usize = ok (.Ok ()) := by
  unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_initial_loop.body,
    range_step 0#usize 1#usize 1#usize (by simp) rfl, cycleModel, unitEq]

private theorem cycle_root_returned :
    kripke_quiver.ClosedView.root cycleModel literalUsizeEq cycleView
      0#usize 0#usize 1#usize = ok (.Ok cycleRoot) := by
  unfold kripke_quiver.ClosedView.root
  have labelRead : Array.index_usize cycleLabels 0#usize = ok () := by
    simp [Array.index_usize, cycleLabels, Array.make]
  simp [potentia.quiver.Quiv.vertex, potentia.quiver.Vertex.label,
    core.bool.Bool.then_some, show 0#usize < 2#usize from by scalar_tac,
    labelRead, cycle_initial, cycleRoot]

private theorem cycle_comparisons : ViewComparisons cycleModel literalUsizeEq cycleView := by
  constructor
  · intro arrow incidence target arrowRead targetRead
    simp [cycleModel, unitEq]
  · intro arrow action actionRead
    simp [literalUsizeEq]

private theorem cycle_open : Kripke.Open cycleModel () () 0#usize := by
  intro earlier before
  simp at before

private theorem repeated_semantic_cycle :
    (Kripke.enumerated cycleModel ()).Path
      [7#usize, 7#usize, 7#usize, 7#usize] () () := by
  have edge : (Kripke.enumerated cycleModel ()).step () 7#usize () :=
    ⟨0#usize, rfl, cycle_open⟩
  exact LTS.Path.cons edge (LTS.Path.cons edge (LTS.Path.cons edge
    (LTS.Path.cons edge (LTS.Path.nil ()))))

/-- Actual constructor and selected-root calls complete the bounded repeated cycle. -/
theorem constructor_root_four_step_cycle_executes :
    kripke_quiver.ClosedView.new cycleModel literalUsizeEq () cycleLabels
      cycleArrows cycleSlots 2#usize = ok (.Ok cycleView) ∧
    kripke_quiver.ClosedView.root cycleModel literalUsizeEq cycleView
      0#usize 0#usize 1#usize = ok (.Ok cycleRoot) ∧
    ∃ (word : Slice Std.Usize) (execution : Execution Unit Unit Std.Usize Unit
      2#usize 2#usize 4#usize),
      kripke_quiver.ClosedView.interpret_word 4#usize cycleModel literalUsizeEq
        cycleView 0#usize word = ok (.Ok execution) ∧
      execution.actions.val = [7#usize, 7#usize, 7#usize, 7#usize] ∧
      word.val.length = 4 ∧
      execution.path.word.val.take execution.path.length.val = word.val := by
  have composed := view_new_rooted_paths_execute (CAP := 4#usize)
    cycleModel literalUsizeEq () cycleLabels cycleArrows cycleSlots 2#usize
    cycle_ne_sound cycleView cycle_constructor cycle_comparisons
    0#usize 0#usize 1#usize cycle_state_sound cycleRoot cycle_root_returned
  obtain ⟨_, _, _, _, _, _, start, sourceRead, _, _, _, execute⟩ := composed
  obtain ⟨word, execution, returned, witness, exactActions, _, length, _⟩ :=
    execute [7#usize, 7#usize, 7#usize, 7#usize] () repeated_semantic_cycle (by decide)
  exact ⟨cycle_constructor, cycle_root_returned, word, execution, returned,
    exactActions, length, witness.occurrences⟩

private abbrev emptyModel : kripke.Model Unit Unit Unit Unit where
  corecmpEqInst := poisonedEq Unit
  initial _ _ := div
  successor _ _ _ := div

private abbrev emptyQuiver : potentia.quiver.Quiv Unit 1#usize 0#usize :=
  ⟨Array.make 1#usize [()], Array.make 0#usize [], 0#u8⟩
private abbrev emptyView : View Unit Unit Unit Unit 1#usize 0#usize :=
  ⟨(), emptyQuiver, Array.make 0#usize [], alloc.vec.Vec.new Unit⟩
private abbrev emptyWord : Slice Std.Usize := ⟨[], by simp⟩
private abbrev emptyPath : potentia.path.Path Unit 1#usize 0#usize 0#usize :=
  ⟨emptyQuiver, 0#usize, 0#usize, Array.repeat 0#usize 0#usize, 0#usize⟩
private abbrev emptyExecution : Execution Unit Unit Unit Unit 1#usize 0#usize 0#usize :=
  ⟨emptyPath, alloc.vec.Vec.new Unit⟩

/-- The empty word succeeds at zero capacity without invoking either poisoned comparator or callback. -/
theorem zero_capacity_empty_word_executes :
    kripke_quiver.ClosedView.interpret_word 0#usize emptyModel (poisonedEq Unit)
      emptyView 0#usize emptyWord = ok (.Ok emptyExecution) := by
  have admitted : potentia.path.Path.admit_word Unit 1#usize 0#usize
      emptyQuiver.arrows 0#usize emptyWord =
      ok (.Ok (Array.repeat 0#usize 0#usize, 0#usize)) := by
    unfold potentia.path.Path.admit_word potentia.path.Path.admit_word_loop
    simp only [core.slice.Slice.iter, bind_tc_ok,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    rw [loop.eq_1]
    simp [potentia.path.Path.admit_word_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, emptyWord]
  have pathReturned : potentia.path.Path.new 0#usize emptyQuiver 0#usize emptyWord =
      ok (.Ok emptyPath) := by
    simp [potentia.path.Path.new, potentia.path.Path.check_capacity,
      show ¬ (0#usize) ≥ 1#usize from by scalar_tac, Slice.len, emptyWord,
      potentia.quiver.Quiv.incidences, admitted,
      core.result.Result.Insts.CoreOpsTry.branch, emptyPath]
    scalar_tac
  have checked : kripke_quiver.ClosedView.recheck_actions emptyModel (poisonedEq Unit) ()
      emptyQuiver emptyView.slots (alloc.vec.Vec.deref emptyView.actions) emptyWord =
      ok (.Ok (alloc.vec.Vec.new Unit)) := by
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
      core.slice.iter.IteratorSliceIter.next, emptyWord, alloc.vec.Vec.with_capacity]
  have indices : potentia.path.Path.arrow_indices emptyPath = ok emptyWord := by
    simp [potentia.path.Path.arrow_indices, Array.to_slice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, emptyWord, Array.repeat]
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, pathReturned, indices, checked, emptyExecution]

private abbrev ParallelModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := unitEq
  initial _ _ := div
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok (.Step 9#usize ()))
    else ok (.Ok .End)

private abbrev parallelLabels : Array Unit 1#usize := Array.make 1#usize [()]
private abbrev parallelArrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩]
private abbrev parallelSlots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 1#usize]
private abbrev parallelQuiver : potentia.quiver.Quiv Unit 1#usize 2#usize :=
  ⟨parallelLabels, parallelArrows, 0#u8⟩
private abbrev parallelActions : alloc.vec.Vec Std.Usize :=
  ⟨[7#usize, 9#usize], by simp; scalar_tac⟩
private abbrev parallelView : View Unit Unit Std.Usize Unit 1#usize 2#usize :=
  ⟨(), parallelQuiver, parallelSlots, parallelActions⟩
private abbrev parallelWord : Slice Std.Usize :=
  ⟨[1#usize, 0#usize, 1#usize], by simp; scalar_tac⟩
private abbrev parallelSingleWord : Slice Std.Usize := ⟨[1#usize], by simp; scalar_tac⟩

private theorem parallel_single_slice_step :
    core.slice.iter.IteratorSliceIter.next ⟨parallelSingleWord, 0⟩ =
      ok (some 1#usize, ⟨parallelSingleWord, 1⟩) := by
  rfl

private theorem parallel_single_path :
    (incidenceSystem parallelArrows.val).Path [1#usize] 0#usize 0#usize := by
  have step : (incidenceSystem parallelArrows.val).step 0#usize 1#usize 0#usize :=
    ⟨by decide, rfl, rfl⟩
  exact LTS.Path.cons step (LTS.Path.nil _)

private theorem parallel_single_recheck (AE : core.cmp.Eq Std.Usize)
    (comparison : AE.partialEqInst.eq 9#usize 9#usize = ok false) :
    kripke_quiver.ClosedView.recheck_actions ParallelModel AE () parallelQuiver
      parallelSlots (alloc.vec.Vec.deref parallelView.actions) parallelSingleWord =
      ok (.Err (.ChangedOccurrence 1#usize)) := by
  unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    parallel_single_slice_step, potentia.quiver.Quiv.incidences,
    potentia.quiver.Quiv.labels, potentia.quiver.Incidence.impl.source,
    potentia.quiver.Incidence.impl.target, parallelSingleWord,
    parallelLabels, parallelArrows, parallelSlots,
    alloc.vec.Vec.deref, Array.make, Array.index_usize, Slice.index_usize,
    comparison, unitEq]

private theorem parallel_zero_rechecked :
    Rechecked ParallelModel () parallelQuiver parallelSlots
      (alloc.vec.Vec.deref parallelView.actions) 0#usize 7#usize := by
  unfold Rechecked
  refine ⟨⟨0#usize, 0#usize⟩, (), (), 0#usize, 7#usize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [parallelArrows, parallelLabels, parallelSlots,
    alloc.vec.Vec.deref, Array.make]

private theorem parallel_one_rechecked :
    Rechecked ParallelModel () parallelQuiver parallelSlots
      (alloc.vec.Vec.deref parallelView.actions) 1#usize 9#usize := by
  unfold Rechecked
  refine ⟨⟨0#usize, 0#usize⟩, (), (), 1#usize, 9#usize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [parallelArrows, parallelLabels, parallelSlots,
    alloc.vec.Vec.deref, Array.make]

private theorem parallel_pairs :
    List.Forall₂ (Rechecked ParallelModel () parallelQuiver parallelSlots
      (alloc.vec.Vec.deref parallelView.actions))
      [1#usize, 0#usize, 1#usize] [9#usize, 7#usize, 9#usize] := by
  exact .cons parallel_one_rechecked (.cons parallel_zero_rechecked
    (.cons parallel_one_rechecked .nil))

private theorem parallel_step_zero :
    (incidenceSystem parallelArrows.val).step 0#usize 0#usize 0#usize := by
  change ∃ h : 0 < parallelArrows.val.length,
    parallelArrows.val[0].source = 0#usize ∧ parallelArrows.val[0].target = 0#usize
  refine ⟨by simp [parallelArrows], ?_, ?_⟩ <;> simp [parallelArrows, Array.make]

private theorem parallel_step_one :
    (incidenceSystem parallelArrows.val).step 0#usize 1#usize 0#usize := by
  change ∃ h : 1 < parallelArrows.val.length,
    parallelArrows.val[1].source = 0#usize ∧ parallelArrows.val[1].target = 0#usize
  refine ⟨by simp [parallelArrows], ?_, ?_⟩ <;> simp [parallelArrows, Array.make]

private theorem parallel_path :
    (incidenceSystem parallelArrows.val).Path [1#usize, 0#usize, 1#usize]
      0#usize 0#usize := by
  exact LTS.Path.cons parallel_step_one
    (LTS.Path.cons parallel_step_zero (LTS.Path.cons parallel_step_one (LTS.Path.nil _)))

private theorem parallel_comparisons :
    WordComparisons ParallelModel literalUsizeEq parallelQuiver
      (alloc.vec.Vec.deref parallelView.actions) [1#usize, 0#usize, 1#usize] := by
  intro arrow member
  constructor
  · intro incidence target arrowRead targetRead
    simp [unitEq]
  · intro action cacheRead
    simp [literalUsizeEq]

/-- Parallel occurrences keep their indices, order, and distinct cached actions under repetition. -/
theorem parallel_arrows_reordered_and_repeated_execute :
    parallelArrows.val = [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩] ∧
    parallelSlots.val = [0#usize, 1#usize] ∧ parallelActions.val = [7#usize, 9#usize] ∧
    ∃ execution : Execution Unit Unit Std.Usize Unit 1#usize 2#usize 3#usize,
      kripke_quiver.ClosedView.interpret_word 3#usize ParallelModel literalUsizeEq
        parallelView 0#usize parallelWord = ok (.Ok execution) ∧
      execution.actions.val = [9#usize, 7#usize, 9#usize] ∧
      execution.path.word.val.take execution.path.length.val = parallelWord.val := by
  have completed := interpret_word_complete (CAP := 3#usize) ParallelModel literalUsizeEq
    parallelView 0#usize 0#usize parallelWord [9#usize, 7#usize, 9#usize]
    (by decide) (by decide) parallel_path parallel_pairs parallel_comparisons
  obtain ⟨execution, returned, witness, _, exactActions⟩ := completed
  exact ⟨rfl, rfl, rfl, execution, returned, exactActions, witness.occurrences⟩

/-- A normal false negative on the cached action becomes an exact occurrence refusal. -/
theorem normal_false_action_comparison_refuses :
    kripke_quiver.ClosedView.interpret_word 1#usize ParallelModel falseUsizeEq
      parallelView 0#usize parallelSingleWord =
      ok (.Err (.Recheck (.ChangedOccurrence 1#usize))) := by
  obtain ⟨path, pathReturned, _, _, _, _, _, _, indices⟩ := path_new_complete
    1#usize parallelQuiver 0#usize 0#usize parallelSingleWord (by scalar_tac)
    (by decide) parallel_single_path
  have checked := parallel_single_recheck falseUsizeEq (by simp [falseUsizeEq])
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, pathReturned, indices, checked]

private theorem poisoned_single_recheck :
    kripke_quiver.ClosedView.recheck_actions ParallelModel (poisonedEq Std.Usize) ()
      parallelQuiver parallelSlots (alloc.vec.Vec.deref parallelView.actions)
      parallelSingleWord = fail .panic := by
  unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    parallel_single_slice_step, potentia.quiver.Quiv.incidences,
    potentia.quiver.Quiv.labels, potentia.quiver.Incidence.impl.source,
    potentia.quiver.Incidence.impl.target, parallelSingleWord,
    parallelLabels, parallelArrows, parallelSlots,
    alloc.vec.Vec.deref, Array.make, Array.index_usize, Slice.index_usize,
    poisonedEq, unitEq]

/-- A poisoned action comparator remains an outer failure once path capacity admits the word. -/
theorem poisoned_action_comparison_fails_outerly :
    kripke_quiver.ClosedView.interpret_word 1#usize ParallelModel (poisonedEq Std.Usize)
      parallelView 0#usize parallelSingleWord = fail .panic := by
  obtain ⟨path, pathReturned, _, _, _, _, _, _, indices⟩ := path_new_complete
    1#usize parallelQuiver 0#usize 0#usize parallelSingleWord (by scalar_tac)
    (by decide) parallel_single_path
  have checked := poisoned_single_recheck
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, pathReturned, indices, checked]

end Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples

/--
info: 'Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.constructor_root_four_step_cycle_executes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.constructor_root_four_step_cycle_executes

/--
info: 'Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.zero_capacity_empty_word_executes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.zero_capacity_empty_word_executes

/--
info: 'Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.parallel_arrows_reordered_and_repeated_execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.parallel_arrows_reordered_and_repeated_execute

/--
info: 'Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.normal_false_action_comparison_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.normal_false_action_comparison_refuses

/--
info: 'Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.poisoned_action_comparison_fails_outerly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ExecutionCompletionExamples.poisoned_action_comparison_fails_outerly
