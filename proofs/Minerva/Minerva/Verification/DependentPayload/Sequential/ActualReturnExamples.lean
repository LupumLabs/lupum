import Minerva.Verification.DependentPayload.Sequential.ActualReturn

/-! Actual generated calls retain chosen slots, complete packets and work prefixes. -/

namespace Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples

open Aeneas Aeneas.Std Result
open dependent_sequential
open _root_.DependentPayload
open Minerva.Verification.DependentPayload.Sequential.ActualReturn

private def captures (value : Bool) : Slice Bool :=
  ⟨[value], by simp; scalar_tac⟩

private def guard : vav_core.core.Term := .Parameter 1#usize

private def code (capacity left right : Usize) : Source :=
  ActualReturn.source .One capacity guard left right

private def collected : dependent_payload.collection.Collection :=
  ⟨.One, Collection.vector .One⟩

private def selection (value : Bool) : dependent_payload.continuation.Selection :=
  ⟨collected, .One value⟩

private def completion (value : Bool) : dependent_payload.continuation.Completion :=
  ⟨collected, .One value, .One (if value then .Two else .One)⟩

private def maxIndex : Usize := ⟨Usize.max, by scalar_tac⟩

private theorem collect_returned :
    dependent_payload.continuation.collect .One 5#usize 8#usize =
      ok (.Ok collected, 3#usize) := by
  rw [dependent_payload.continuation.collect, Collection.collect_exact]
  rfl

private theorem collect_exhausted :
    dependent_payload.continuation.collect .One 5#usize 5#usize =
      ok (.Ok collected, 0#usize) := by
  rw [dependent_payload.continuation.collect, Collection.collect_exact]
  rfl

private theorem collect_refused :
    dependent_payload.continuation.collect .One 0#usize 0#usize =
      ok (.Err (.Collection .Capacity), 0#usize) := by
  rw [dependent_payload.continuation.collect, Collection.collect_exact]
  rfl

private theorem select_zero :
    dependent_payload.continuation.select collected 0#usize =
      ok (.Ok (selection false)) := by
  rfl

private theorem select_one :
    dependent_payload.continuation.select collected 1#usize =
      ok (.Ok (selection true)) := by
  rfl

private theorem select_maximum :
    dependent_payload.continuation.select collected maxIndex =
      ok (.Err (.Selection collected maxIndex)) := by
  simp only [dependent_payload.continuation.select,
    dependent_payload.collection.Collection.impl.values, alloc.vec.Vec.deref,
    core.slice.Slice.get, core.slice.index.Usize.get, bind_tc_ok]
  have outside : collected.values.val.length ≤ maxIndex.val := by
    change 5 ≤ Usize.max
    scalar_tac
  simp [List.getElem?_eq_none outside]

private theorem finish_returned (value : Bool) :
    dependent_payload.continuation.Selection.finish (selection value) 3#usize =
      ok (.Ok (completion value), 2#usize) := by
  rw [dependent_payload.continuation.Selection.finish, Continuation.advance_exact]
  cases value <;> rfl

private theorem finish_refused (value : Bool) :
    dependent_payload.continuation.Selection.finish (selection value) 0#usize =
      ok (.Err (.Tail collected (.One value)), 0#usize) := by
  rw [dependent_payload.continuation.Selection.finish, Continuation.advance_exact]
  cases value <;> rfl

private theorem guard_returned (value head : Bool) :
    vav_core.core.evaluate guard head (captures value) = ok value := by
  obtain ⟨offset, subtracted, arithmetic⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : offset = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simp [guard, vav_core.core.evaluate, subtracted, same, Slice.index_usize, captures]

private theorem program_admitted (capacity left right : Usize) (value : Bool) :
    Program.new (code capacity left right) (captures value) 8#usize =
      ok (.Ok ⟨code capacity left right, captures value⟩, 0#usize) := by
  rw [_root_.DependentPayload.Sequential.new_exact]
  rfl


private def positivePrefix (value head : Bool) :
    SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures value) 8#usize
      (completion (!value)) 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := value
  selected := selection (!value)
  collectedReturned := collect_returned
  guardReturned := guard_returned value head
  selectedReturned := by
    cases value
    · exact select_one
    · exact select_zero
  completedReturned := finish_returned (!value)

private def selectionPrefix (head : Bool) :
    RefusalPrefix .One 5#usize guard maxIndex 0#usize head (captures true) 8#usize
      (.Selection collected maxIndex) 3#usize :=
  .select collected 3#usize true _ collect_returned (guard_returned true head) select_maximum

private def tailPrefix (head : Bool) :
    RefusalPrefix .One 5#usize guard 0#usize 1#usize head (captures true) 5#usize
      (.Tail collected (.One false)) 0#usize :=
  .finish collected 0#usize true (selection false) _ 0#usize collect_exhausted
    (guard_returned true head) select_zero (finish_refused false)

private def collectionPrefix (head : Bool) :
    RefusalPrefix .One 0#usize guard maxIndex maxIndex head (captures true) 0#usize
      (.Collection .Capacity) 0#usize :=
  .collect _ 0#usize collect_refused

private theorem run_positive (value head : Bool) :
    dependent_sequential.run (code 5#usize 0#usize 1#usize) head (captures value)
      8#usize 8#usize = ok (.Ok (completion (!value)), 0#usize, 2#usize) := by
  exact success_prefix_run (program_admitted _ _ _ value) (positivePrefix value head)

private theorem run_refusal {capacity left right before after : Usize}
    {error : dependent_payload.continuation.Error} (head : Bool)
    (witness : RefusalPrefix .One capacity guard left right head (captures true) before error after) :
    dependent_sequential.run (code capacity left right) head (captures true)
      8#usize before = ok (.Err (.Execution (.Effect error)), 0#usize, after) := by
  exact refusal_prefix_run (program_admitted _ _ _ true) witness

private theorem refusal_has_no_success {capacity left right before after : Usize}
    {error : dependent_payload.continuation.Error} (head : Bool)
    (witness : RefusalPrefix .One capacity guard left right head (captures true) before error after)
    (result : dependent_payload.continuation.Completion) (final : Usize) :
    ¬ Nonempty (SuccessPrefix .One capacity guard left right head (captures true) before result final) := by
  rintro ⟨success⟩
  have returned := success_prefix_execution success
  rw [refusal_prefix_execution witness] at returned
  cases returned

/-- Captures select two actual slots in the same descriptor fibre, with distinct returned children. -/
theorem captured_branches_retain_actual_success (head : Bool) :
    dependent_sequential.run (code 5#usize 0#usize 1#usize) head (captures true)
      8#usize 8#usize = ok (.Ok (completion false), 0#usize, 2#usize) ∧
    dependent_sequential.run (code 5#usize 0#usize 1#usize) head (captures false)
      8#usize 8#usize = ok (.Ok (completion true), 0#usize, 2#usize) ∧
    Continuation.Checked .One 0#usize (completion false) ∧
    Continuation.Checked .One 1#usize (completion true) ∧
    (positivePrefix true head).afterCollect = 3#usize ∧
    (positivePrefix false head).afterCollect = 3#usize ∧
    (positivePrefix true head).checked.value.val = 1 ∧
    (positivePrefix false head).checked.value.val = 2 := by
  refine ⟨run_positive true head, run_positive false head,
    (positivePrefix true head).checked, (positivePrefix false head).checked,
    rfl, rfl, ?_, ?_⟩
  · rfl
  · rfl

/-- The maximum requested slot refuses with the actual collection and untouched postcollection work. -/
theorem maximum_index_retains_selection_refusal (head : Bool) :
    dependent_sequential.run (code 5#usize maxIndex 0#usize) head (captures true)
      8#usize 8#usize =
      ok (.Err (.Execution (.Effect (.Selection collected maxIndex))), 0#usize, 3#usize) ∧
    Nonempty (RefusalPrefix .One 5#usize guard maxIndex 0#usize head (captures true)
      8#usize (.Selection collected maxIndex) 3#usize) ∧
    collected.values.val.length = 5 ∧
    collected.values.val[maxIndex.val]? = none ∧
    ∀ result final,
      ¬ Nonempty (SuccessPrefix .One 5#usize guard maxIndex 0#usize head (captures true)
        8#usize result final) := by
  refine ⟨run_refusal head (selectionPrefix head), ⟨selectionPrefix head⟩, rfl, ?_,
    refusal_has_no_success head (selectionPrefix head)⟩
  apply List.getElem?_eq_none
  change 5 ≤ Usize.max
  scalar_tac

/-- Exhausted work refuses at finish after the actual collection and selected packet have returned. -/
theorem exhausted_tail_retains_actual_prefix (head : Bool) :
    dependent_sequential.run (code 5#usize 0#usize 1#usize) head (captures true)
      8#usize 5#usize =
      ok (.Err (.Execution (.Effect (.Tail collected (.One false)))), 0#usize, 0#usize) ∧
    Nonempty (RefusalPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
      5#usize (.Tail collected (.One false)) 0#usize) ∧
    dependent_payload.continuation.collect .One 5#usize 5#usize = ok (.Ok collected, 0#usize) ∧
    dependent_payload.continuation.select collected 0#usize = ok (.Ok (selection false)) ∧
    dependent_payload.continuation.Selection.finish (selection false) 0#usize =
      ok (.Err (.Tail collected (.One false)), 0#usize) ∧
    ∀ result final,
      ¬ Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
        5#usize result final) := by
  exact ⟨run_refusal head (tailPrefix head), ⟨tailPrefix head⟩,
    collect_exhausted, select_zero, finish_refused false,
    refusal_has_no_success head (tailPrefix head)⟩

/-- Capacity refusal precedes work and the deliberately invalid selection, forming no child. -/
theorem collection_refusal_bypasses_child (head : Bool) :
    dependent_sequential.run (code 0#usize maxIndex maxIndex) head (captures true)
      8#usize 0#usize =
      ok (.Err (.Execution (.Effect (.Collection .Capacity))), 0#usize, 0#usize) ∧
    Nonempty (RefusalPrefix .One 0#usize guard maxIndex maxIndex head (captures true)
      0#usize (.Collection .Capacity) 0#usize) ∧
    (∀ result middle,
      dependent_payload.continuation.collect .One 0#usize 0#usize ≠ ok (.Ok result, middle)) ∧
    ∀ result final,
      ¬ Nonempty (SuccessPrefix .One 0#usize guard maxIndex maxIndex head (captures true)
        0#usize result final) := by
  refine ⟨run_refusal head (collectionPrefix head), ⟨collectionPrefix head⟩, ?_,
    refusal_has_no_success head (collectionPrefix head)⟩
  intro result middle returned
  rw [collect_refused] at returned
  cases returned

private def invalidCode : Source :=
  ActualReturn.source .One 5#usize (.Parameter 2#usize) 0#usize 1#usize

private theorem invalid_admission :
    Program.new invalidCode (captures true) 8#usize =
      ok (.Err (.Validation .Parameter), 3#usize) := by
  rw [_root_.DependentPayload.Sequential.new_exact]
  rfl

/-- The actual out-of-scope guard is refused by admission before any effect allowance is consumed. -/
theorem admission_refusal_preserves_effect_work (head : Bool) (work : Usize) :
    Program.new invalidCode (captures true) 8#usize =
      ok (.Err (.Validation .Parameter), 3#usize) ∧
    dependent_sequential.run invalidCode head (captures true) 8#usize work =
      ok (.Err (.Admission (.Validation .Parameter)), 3#usize, work) ∧
    ∀ program after, Program.new invalidCode (captures true) 8#usize ≠ ok (.Ok program, after) := by
  refine ⟨invalid_admission,
    _root_.DependentPayload.Sequential.admission_preserves_work invalid_admission head work, ?_⟩
  intro program after accepted
  rw [invalid_admission] at accepted
  cases accepted

/-- Equal descriptors and final allowances do not identify the actual selected slot or packet. -/
theorem coarse_observations_do_not_erase_slot_and_packet (head : Bool) :
    Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
      8#usize (completion false) 2#usize) ∧
    Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures false)
      8#usize (completion true) 2#usize) ∧
    (Collection.decode (completion false).selected).1 =
      (Collection.decode (completion true).selected).1 ∧
    (Continuation.decode (completion false).advanced).1 =
      (Continuation.decode (completion true).advanced).1 ∧
    chosenIndex (positivePrefix true head).decision 0#usize 1#usize ≠
      chosenIndex (positivePrefix false head).decision 0#usize 1#usize ∧
    completion false ≠ completion true ∧
    ¬ Nonempty (SuccessPrefix .One 5#usize guard 0#usize 1#usize head (captures true)
      8#usize (completion true) 2#usize) := by
  refine ⟨⟨positivePrefix true head⟩, ⟨positivePrefix false head⟩, rfl, rfl, ?_, ?_, ?_⟩
  · intro same
    have values := congrArg (fun (index : Usize) => index.val) same
    norm_num [chosenIndex, positivePrefix] at values
  · intro same
    have selected := congrArg dependent_payload.continuation.Completion.selected same
    cases selected
  · rintro ⟨wrong⟩
    have returned := success_prefix_execution wrong
    rw [success_prefix_execution (positivePrefix true head)] at returned
    have same := congrArg Prod.fst (Result.ok.inj returned)
    cases same

end Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.captured_branches_retain_actual_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.captured_branches_retain_actual_success

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.maximum_index_retains_selection_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.maximum_index_retains_selection_refusal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.exhausted_tail_retains_actual_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.exhausted_tail_retains_actual_prefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.collection_refusal_bypasses_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.collection_refusal_bypasses_child

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.admission_refusal_preserves_effect_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.admission_refusal_preserves_effect_work

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.coarse_observations_do_not_erase_slot_and_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturnExamples.coarse_observations_do_not_erase_slot_and_packet
