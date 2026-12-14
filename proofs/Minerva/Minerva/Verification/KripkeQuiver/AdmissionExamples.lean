import Minerva.Verification.KripkeQuiver.Admission

/-! Finite controls for actual generated matching and closed-view admission.
The unlawful equality instance is a supplied-model counterexample, not a claim
about native Rust behavior or compiler adequacy. -/

namespace Minerva.Verification.KripkeQuiver.AdmissionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private def poisonedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def poisonedModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := poisonedEq Unit
  initial _ _ := fail .panic
  successor _ _ _ := div

private abbrev labels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev incidences : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev repeatedIncidences : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨0#usize, 1#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]

private theorem count_step (count nextCount : Std.Usize)
    (value : nextCount.val = count.val + 1) : count + 1#usize = ok nextCount := by
  obtain ⟨result, returned, resultValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
  have same : result = nextCount := by scalar_tac
  simpa only [same] using returned

private theorem loop_one {S R : Type} (body : S → Result (ControlFlow S R))
    (s0 s1 : S) (answer : R) (step : body s0 = ok (.cont s1))
    (finish : body s1 = ok (.done answer)) : loop body s0 = ok answer := by
  calc
    loop body s0 = loop body s1 := by rw [loop.eq_1, step]
    _ = ok answer := by rw [loop.eq_1, finish]

private theorem loop_two {S R : Type} (body : S → Result (ControlFlow S R))
    (s0 s1 s2 : S) (answer : R) (first : body s0 = ok (.cont s1))
    (second : body s1 = ok (.cont s2)) (finish : body s2 = ok (.done answer)) :
    loop body s0 = ok answer := by
  calc
    loop body s0 = loop body s1 := by rw [loop.eq_1, first]
    _ = ok answer := loop_one body s1 s2 answer second finish

private abbrev MatchIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter potentia.quiver.Incidence)

private abbrev matchIter {A : Std.Usize} (arrows : Array potentia.quiver.Incidence A)
    (position : Nat) (count : Std.Usize) : MatchIter :=
  ⟨⟨Array.to_slice arrows, position⟩, count⟩

private def matchBody {A : Std.Usize} (occurrenceSlots : Array Std.Usize A)
    (vertex slot : Std.Usize) (state : MatchIter × Option Std.Usize) :=
  kripke_quiver.ClosedView.matching_arrow_loop.body Unit occurrenceSlots vertex slot
    state.1 state.2

private theorem matching_two (MI : kripke.Model Unit Unit Std.Usize Unit)
    (AE : core.cmp.Eq Std.Usize) (arrows : Array potentia.quiver.Incidence 2#usize)
    (vertex slot : Std.Usize) (selected1 selected2 : Option Std.Usize)
    (answer : core.result.Result Std.Usize (kripke_quiver.AdmissionError Unit))
    (first : matchBody slots vertex slot (matchIter arrows 0 0#usize, none) =
      ok (.cont (matchIter arrows 1 1#usize, selected1)))
    (second : matchBody slots vertex slot (matchIter arrows 1 1#usize, selected1) =
      ok (.cont (matchIter arrows 2 2#usize, selected2)))
    (finish : matchBody slots vertex slot (matchIter arrows 2 2#usize, selected2) =
      ok (.done answer)) :
    kripke_quiver.ClosedView.matching_arrow 2#usize MI AE arrows slots vertex slot =
      ok answer := by
  unfold kripke_quiver.ClosedView.matching_arrow
    kripke_quiver.ClosedView.matching_arrow_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact loop_two (matchBody slots vertex slot) _ _ _ answer first second finish

private theorem matching_zero (MI : kripke.Model Unit Unit Std.Usize Unit)
    (AE : core.cmp.Eq Std.Usize) :
    kripke_quiver.ClosedView.matching_arrow 2#usize MI AE incidences slots 0#usize 0#usize =
      ok (.Ok 0#usize) := by
  apply matching_two MI AE incidences 0#usize 0#usize (some 0#usize) (some 0#usize) (.Ok 0#usize)
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, slots,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Incidence.impl.source,
      Array.index_usize, core.option.Option.is_some]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences,
      Array.make, count_step 1#usize 2#usize rfl, potentia.quiver.Incidence.impl.source]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, Array.make]

private theorem matching_one (MI : kripke.Model Unit Unit Std.Usize Unit)
    (AE : core.cmp.Eq Std.Usize) :
    kripke_quiver.ClosedView.matching_arrow 2#usize MI AE incidences slots 1#usize 0#usize =
      ok (.Ok 1#usize) := by
  apply matching_two MI AE incidences 1#usize 0#usize none (some 1#usize) (.Ok 1#usize)
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Incidence.impl.source]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, slots,
      Array.make, count_step 1#usize 2#usize rfl, potentia.quiver.Incidence.impl.source,
      Array.index_usize, core.option.Option.is_some]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, Array.make]

/-- Matching uses numeric source occurrences even with poisoned unused callbacks. -/
theorem distinct_source_matching :
    kripke_quiver.ClosedView.matching_arrow 2#usize poisonedModel (poisonedEq Std.Usize)
      incidences slots 0#usize 0#usize = ok (.Ok 0#usize) ∧
    kripke_quiver.ClosedView.matching_arrow 2#usize poisonedModel (poisonedEq Std.Usize)
      incidences slots 1#usize 0#usize = ok (.Ok 1#usize) :=
  ⟨matching_zero _ _, matching_one _ _⟩

/-- The exact missing source/slot pair is returned without inspecting the model. -/
theorem missing_matching :
    kripke_quiver.ClosedView.matching_arrow 2#usize poisonedModel (poisonedEq Std.Usize)
      incidences slots 0#usize 1#usize =
      ok (.Err (kripke_quiver.AdmissionError.MissingOccurrence 0#usize 1#usize)) := by
  apply matching_two poisonedModel (poisonedEq Std.Usize) incidences 0#usize 1#usize none none
    (.Err (.MissingOccurrence 0#usize 1#usize))
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, slots,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Incidence.impl.source,
      Array.index_usize]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences,
      Array.make, count_step 1#usize 2#usize rfl, potentia.quiver.Incidence.impl.source]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, Array.make]

/-- A second occurrence at the same numeric source/slot gives the exact refusal. -/
theorem repeated_matching :
    kripke_quiver.ClosedView.matching_arrow 2#usize poisonedModel (poisonedEq Std.Usize)
      repeatedIncidences slots 0#usize 0#usize =
      ok (.Err (kripke_quiver.AdmissionError.RepeatedOccurrence 0#usize 0#usize)) := by
  unfold kripke_quiver.ClosedView.matching_arrow
    kripke_quiver.ClosedView.matching_arrow_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  change loop (matchBody slots 0#usize 0#usize)
    (matchIter repeatedIncidences 0 0#usize, none) = _
  apply loop_one _ _ (matchIter repeatedIncidences 1 1#usize, some 0#usize)
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, repeatedIncidences, slots,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Incidence.impl.source,
      Array.index_usize, core.option.Option.is_some]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, repeatedIncidences, slots,
      Array.make, count_step 1#usize 2#usize rfl, potentia.quiver.Incidence.impl.source,
      Array.index_usize, core.option.Option.is_some]

private abbrev range (start finish : Std.Usize) : core.ops.range.Range Std.Usize :=
  ⟨start, finish⟩

private theorem range_step (start finish nextStart : Std.Usize)
    (before : start.val < finish.val) (value : nextStart.val = start.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (range start finish) =
      ok (some start, range nextStart finish) := by
  obtain ⟨⟨selected, next⟩, returned, selectedValue, nextValue, nextEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec (range start finish) before)
  have sameStart : next.start = nextStart :=
    UScalar.eq_of_val_eq (by simpa only [range] using nextValue.trans value.symm)
  have sameNext : next = range nextStart finish := by
    cases next
    simp_all only [range]
  simpa only [selectedValue, sameNext] using returned

private theorem range_done (start finish : Std.Usize) (after : finish.val ≤ start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (range start finish) =
      ok (none, range start finish) := by
  obtain ⟨⟨selected, next⟩, returned, selectedValue, nextValue⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec (range start finish) after)
  simpa only [selectedValue, nextValue] using returned

private abbrev quiver : potentia.quiver.Quiv Unit 2#usize 2#usize :=
  ⟨labels, incidences, 0#u8⟩

private def quiverBody {S : Type} {V A : Std.Usize} (vertices : Array S V)
    (arrows : Array potentia.quiver.Incidence A) (iter : MatchIter) :=
  potentia.quiver.Quiv.new_loop.body vertices arrows iter

private theorem quiver_new : potentia.quiver.Quiv.new labels incidences = ok (.Ok quiver) := by
  unfold potentia.quiver.Quiv.new potentia.quiver.Quiv.new_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  change loop (quiverBody labels incidences) (matchIter incidences 0 0#usize) = _
  apply loop_two _ _ (matchIter incidences 1 1#usize) (matchIter incidences 2 2#usize)
  · simp [quiverBody, potentia.quiver.Quiv.new_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, matchIter, Array.to_slice, incidences,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Quiv.validate_endpoint,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [quiverBody, potentia.quiver.Quiv.new_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, matchIter, Array.to_slice, incidences,
      Array.make, count_step 1#usize 2#usize rfl, potentia.quiver.Quiv.validate_endpoint,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [quiverBody, potentia.quiver.Quiv.new_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, incidences, Array.make, quiver]

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private def equalLabelModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := unitEq
  initial _ _ := fail .panic
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private abbrev initialObserved : Array (Option Std.Usize) 2#usize := Array.repeat 2#usize none
private abbrev firstObserved : Array (Option Std.Usize) 2#usize :=
  Array.make 2#usize [some 7#usize, none]
private abbrev fullObserved : Array (Option Std.Usize) 2#usize :=
  Array.make 2#usize [some 7#usize, some 7#usize]

private def rowBody {M S Action E : Type} {V A : Std.Usize}
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action) (model : M)
    (carrier : potentia.quiver.Quiv S V A) (occurrenceSlots : Array Std.Usize A)
    (vertex inspections : Std.Usize)
    (state : core.ops.range.Range Std.Usize × Array (Option Action) A) :=
  kripke_quiver.ClosedView.admit_row_loop.body MI AE model carrier occurrenceSlots
    vertex inspections state.1 state.2

private theorem first_row (MI : kripke.Model Unit Unit Std.Usize Unit)
    (inspections : Std.Usize) (enough : 1 < inspections.val)
    (stepped : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ())))
    (ended : MI.successor () () 1#usize = ok (.Ok .End))
    (neFalse : MI.corecmpEqInst.partialEqInst.ne () () = ok false) :
    kripke_quiver.ClosedView.admit_row MI (poisonedEq Std.Usize) ()
      quiver slots initialObserved 0#usize inspections = ok (.Ok firstObserved) := by
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  change loop (rowBody MI (poisonedEq Std.Usize) () quiver slots 0#usize inspections)
    (range 0#usize inspections, initialObserved) = _
  apply loop_one _ _ (range 1#usize inspections, firstObserved)
  · have matched := matching_zero MI (poisonedEq Std.Usize)
    simp only [incidences, slots, Array.make] at matched
    simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 0#usize inspections 1#usize (by change 0 < inspections.val; omega) rfl,
      potentia.quiver.Quiv.labels, potentia.quiver.Quiv.incidences, labels,
      Array.make, Array.index_usize, stepped, matched, incidences,
      potentia.quiver.Incidence.impl.target, core.result.Result.Insts.CoreOpsTry.branch,
      neFalse, Array.index_mut_usize, Array.update,
      initialObserved, firstObserved, Array.repeat]
  · simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 1#usize inspections 2#usize enough rfl,
      potentia.quiver.Quiv.labels, quiver, labels, Array.make, Array.index_usize,
      ended]

private theorem second_row (MI : kripke.Model Unit Unit Std.Usize Unit)
    (inspections : Std.Usize) (enough : 1 < inspections.val)
    (stepped : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ())))
    (ended : MI.successor () () 1#usize = ok (.Ok .End))
    (neFalse : MI.corecmpEqInst.partialEqInst.ne () () = ok false) :
    kripke_quiver.ClosedView.admit_row MI (poisonedEq Std.Usize) ()
      quiver slots firstObserved 1#usize inspections = ok (.Ok fullObserved) := by
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  change loop (rowBody MI (poisonedEq Std.Usize) () quiver slots 1#usize inspections)
    (range 0#usize inspections, firstObserved) = _
  apply loop_one _ _ (range 1#usize inspections, fullObserved)
  · have matched := matching_one MI (poisonedEq Std.Usize)
    simp only [incidences, slots, Array.make] at matched
    simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 0#usize inspections 1#usize (by change 0 < inspections.val; omega) rfl,
      potentia.quiver.Quiv.labels, potentia.quiver.Quiv.incidences, labels,
      Array.make, Array.index_usize, stepped, matched, incidences,
      potentia.quiver.Incidence.impl.target, core.result.Result.Insts.CoreOpsTry.branch,
      neFalse, Array.index_mut_usize, Array.update, firstObserved, fullObserved]
  · simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 1#usize inspections 2#usize enough rfl,
      potentia.quiver.Quiv.labels, quiver, labels, Array.make, Array.index_usize,
      ended]

private def rowsBody {M S Action E : Type} {V A : Std.Usize}
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action) (model : M)
    (carrier : potentia.quiver.Quiv S V A) (occurrenceSlots : Array Std.Usize A)
    (inspections : Std.Usize)
    (state : core.ops.range.Range Std.Usize × Array (Option Action) A) :=
  kripke_quiver.ClosedView.admit_rows_loop.body MI AE model carrier occurrenceSlots
    inspections state.1 state.2

private theorem both_rows (MI : kripke.Model Unit Unit Std.Usize Unit)
    (inspections : Std.Usize) (enough : 1 < inspections.val)
    (stepped : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ())))
    (ended : MI.successor () () 1#usize = ok (.Ok .End))
    (neFalse : MI.corecmpEqInst.partialEqInst.ne () () = ok false) :
    kripke_quiver.ClosedView.admit_rows MI (poisonedEq Std.Usize) ()
      quiver slots inspections = ok (.Ok fullObserved) := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
  change loop (rowsBody MI (poisonedEq Std.Usize) () quiver slots inspections)
    (range 0#usize 2#usize, initialObserved) = _
  apply loop_two _ _ (range 1#usize 2#usize, firstObserved)
    (range 2#usize 2#usize, fullObserved)
  · simp [rowsBody, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl,
      first_row MI inspections enough stepped ended neFalse,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [rowsBody, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 1#usize 2#usize 2#usize (by simp) rfl,
      second_row MI inspections enough stepped ended neFalse,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [rowsBody, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_done 2#usize 2#usize (by simp)]

private abbrev CollectIter (Action : Type) (A : Std.Usize) :=
  core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter (Option Action) A)

private abbrev collectIter {Action : Type} {A : Std.Usize}
    (rest : List (Option Action)) (count : Std.Usize) : CollectIter Action A :=
  ⟨⟨rest⟩, count⟩

private def collectBody {Action : Type} (E : Type) {A : Std.Usize}
    (occurrenceSlots : Array Std.Usize A)
    (state : CollectIter Action A × alloc.vec.Vec Action) :=
  kripke_quiver.ClosedView.collect_actions_loop.body E occurrenceSlots state.1 state.2

private theorem push_step {Action : Type} (before after : alloc.vec.Vec Action) (action : Action)
    (contents : after.val = before.val ++ [action])
    (within : before.val.length < Usize.max) : alloc.vec.Vec.push before action = ok after := by
  obtain ⟨result, returned, resultValue⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec before action within)
  have same : result = after := Subtype.ext (resultValue.trans contents.symm)
  simpa only [same] using returned

private theorem collect_step {Action : Type} (E : Type) {A : Std.Usize}
    (occurrenceSlots : Array Std.Usize A) (rest : List (Option Action))
    (count nextCount : Std.Usize) (action : Action) (before after : alloc.vec.Vec Action)
    (added : count + 1#usize = ok nextCount)
    (pushed : alloc.vec.Vec.push before action = ok after) :
    collectBody E occurrenceSlots (collectIter (some action :: rest) count, before) =
      ok (.cont (collectIter rest nextCount, after)) := by
  simp [collectBody, kripke_quiver.ClosedView.collect_actions_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, added, pushed]

private theorem collect_done {Action : Type} (E : Type) {A : Std.Usize}
    (occurrenceSlots : Array Std.Usize A) (count : Std.Usize) (actions : alloc.vec.Vec Action) :
    collectBody E occurrenceSlots (collectIter [] count, actions) = ok (.done (.Ok actions)) := by
  simp [collectBody, kripke_quiver.ClosedView.collect_actions_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

private abbrev firstActions : alloc.vec.Vec Std.Usize := ⟨[7#usize], by simp; scalar_tac⟩
private abbrev fullActions : alloc.vec.Vec Std.Usize := ⟨[7#usize, 7#usize], by simp; scalar_tac⟩

private theorem both_actions (MI : kripke.Model Unit Unit Std.Usize Unit) :
    kripke_quiver.ClosedView.collect_actions 2#usize MI (poisonedEq Std.Usize)
      fullObserved slots = ok (.Ok fullActions) := by
  unfold kripke_quiver.ClosedView.collect_actions kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  change loop (collectBody Unit slots)
    (collectIter [some 7#usize, some 7#usize] 0#usize, alloc.vec.Vec.new Std.Usize) = _
  exact loop_two _ _ (collectIter [some 7#usize] 1#usize, firstActions)
    (collectIter [] 2#usize, fullActions) _
    (collect_step Unit slots _ _ _ _ _ _ (count_step _ _ rfl)
      (push_step _ _ _ rfl (by simp; scalar_tac)))
    (collect_step Unit slots _ _ _ _ _ _ (count_step _ _ rfl)
      (push_step _ _ _ rfl (by simp; scalar_tac)))
    (collect_done Unit slots _ _)

private abbrev equalLabelView : kripke_quiver.ClosedView Unit Unit Std.Usize Unit 2#usize 2#usize :=
  ⟨(), quiver, slots, fullActions⟩

/-- Both equal-labelled numeric rows are admitted; their repeated actions remain
in occurrence order, and no initial-state or action-equality callback is used. -/
theorem equal_labels_constructor :
    kripke_quiver.ClosedView.new equalLabelModel (poisonedEq Std.Usize) () labels
      incidences slots 2#usize = ok (.Ok equalLabelView) ∧
    equalLabelView.quiver.vertices.val = [(), ()] ∧
    equalLabelView.quiver.arrows.val = [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩] ∧
    equalLabelView.actions.val = [7#usize, 7#usize] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold kripke_quiver.ClosedView.new
  rw [quiver_new]
  simp only [bind_tc_ok]
  rw [both_rows equalLabelModel 2#usize (by simp) rfl rfl rfl]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [both_actions equalLabelModel]
  rfl

private theorem unit_ne_sound (MI : kripke.Model Unit Unit Std.Usize Unit) :
    NeAcceptSound MI := by
  intro x y _
  cases x
  cases y
  rfl

private theorem open_zero (MI : kripke.Model Unit Unit Std.Usize Unit) :
    Kripke.Open MI () () 0#usize := by
  intro earlier before
  simp at before

private def CachedOccurrence (vertex arrow : Std.Usize) : Prop :=
  MatchesOccurrence equalLabelView.quiver.arrows equalLabelView.slots vertex 0#usize arrow ∧
    equalLabelView.actions.val[arrow.val]? = some 7#usize ∧
    ∀ other, MatchesOccurrence equalLabelView.quiver.arrows equalLabelView.slots
      vertex 0#usize other → other = arrow

private theorem covered_row (MI : kripke.Model Unit Unit Std.Usize Unit)
    (covered : EnabledCoverage MI equalLabelView) (vertex arrow : Std.Usize)
    (within : vertex.val < (2#usize).val)
    (sourceRead : equalLabelView.quiver.vertices.val[vertex.val]? = some ())
    (stepped : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ())))
    (matching : MatchesOccurrence equalLabelView.quiver.arrows equalLabelView.slots
      vertex 0#usize arrow) : CachedOccurrence vertex arrow := by
  obtain ⟨found, incidence, bound, incidenceRead, source, _, slotRead, _, actionRead, unique⟩ :=
    covered vertex () 0#usize 7#usize () within sourceRead stepped (open_zero MI)
  have same : found = arrow := (unique arrow matching).symm
  subst found
  exact ⟨⟨incidence, bound, incidenceRead, source, slotRead⟩, actionRead, unique⟩

private theorem distinct_covered_rows (MI : kripke.Model Unit Unit Std.Usize Unit)
    (covered : EnabledCoverage MI equalLabelView)
    (stepped : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ()))) :
    CachedOccurrence 0#usize 0#usize ∧ CachedOccurrence 1#usize 1#usize ∧
      (0#usize : Std.Usize) ≠ 1#usize := by
  refine ⟨covered_row MI covered 0#usize 0#usize (by simp) rfl stepped ?_,
    covered_row MI covered 1#usize 1#usize (by simp) rfl stepped ?_, by decide⟩
  · exact ⟨⟨0#usize, 1#usize⟩, by simp, rfl, rfl, rfl⟩
  · exact ⟨⟨1#usize, 0#usize⟩, by simp, rfl, rfl, rfl⟩

/-- Actual admitted coverage selects distinct numeric occurrences and cached
actions for the two rows even though their state labels are equal. -/
theorem equal_labels_coverage :
    EnabledCoverage equalLabelModel equalLabelView ∧
    CachedOccurrence 0#usize 0#usize ∧ CachedOccurrence 1#usize 1#usize ∧
    (0#usize : Std.Usize) ≠ 1#usize := by
  have witness := (view_new_success equalLabelModel (poisonedEq Std.Usize) () labels
    incidences slots 2#usize (unit_ne_sound equalLabelModel) equalLabelView
    equal_labels_constructor.1).2.2.2.2
  have covered := witness.coverage equalLabelModel equalLabelView 2#usize
  exact ⟨covered, distinct_covered_rows equalLabelModel covered rfl⟩

private def afterEndModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := unitEq
  initial _ _ := fail .panic
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok .End)
    else if slot = 2#usize then ok (.Ok (.Step 9#usize ()))
    else div

private theorem after_end_constructor :
    kripke_quiver.ClosedView.new afterEndModel (poisonedEq Std.Usize) () labels
      incidences slots 3#usize = ok (.Ok equalLabelView) := by
  unfold kripke_quiver.ClosedView.new
  rw [quiver_new]
  simp only [bind_tc_ok]
  rw [both_rows afterEndModel 3#usize (by simp) rfl rfl rfl]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [both_actions afterEndModel]
  rfl

private theorem after_end_not_open : ¬ Kripke.Open afterEndModel () () 2#usize := by
  intro opened
  obtain ⟨reply, queried, notEnd⟩ := opened 1#usize (by simp)
  exact notEnd (Kripke.Slot.unique afterEndModel () queried
    (show Kripke.Slot afterEndModel () () 1#usize .End from rfl))

/-- With three inspections available, the actual constructor stops at End at
slot 1. Coverage retains both earlier occurrences; the later Step is not open. -/
theorem step_after_end_excluded :
    kripke_quiver.ClosedView.new afterEndModel (poisonedEq Std.Usize) () labels
      incidences slots 3#usize = ok (.Ok equalLabelView) ∧
    EnabledCoverage afterEndModel equalLabelView ∧
    CachedOccurrence 0#usize 0#usize ∧ CachedOccurrence 1#usize 1#usize ∧
    afterEndModel.successor () () 2#usize = ok (.Ok (.Step 9#usize ())) ∧
    ¬ Kripke.Open afterEndModel () () 2#usize := by
  have covered := view_new_covers afterEndModel (poisonedEq Std.Usize) () labels
    incidences slots 3#usize (unit_ne_sound afterEndModel) equalLabelView after_end_constructor
  have rows := distinct_covered_rows afterEndModel covered rfl
  exact ⟨after_end_constructor, covered, rows.1, rows.2.1, rfl, after_end_not_open⟩

private def unlawfulEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun _ _ => ok false, ne := fun _ _ => ok false }
  assert_fields_are_eq _ := div

private def unlawfulModel : kripke.Model Unit Std.Usize Unit Unit where
  corecmpEqInst := unlawfulEq
  initial _ _ := fail .panic
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step () 1#usize))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private abbrev oneLabel : Array Std.Usize 1#usize := Array.make 1#usize [0#usize]
private abbrev oneIncidence : Array potentia.quiver.Incidence 1#usize :=
  Array.make 1#usize [⟨0#usize, 0#usize⟩]
private abbrev oneSlot : Array Std.Usize 1#usize := Array.make 1#usize [0#usize]
private abbrev oneQuiver : potentia.quiver.Quiv Std.Usize 1#usize 1#usize :=
  ⟨oneLabel, oneIncidence, 0#u8⟩
private abbrev oneObserved : Array (Option Unit) 1#usize := Array.make 1#usize [some ()]
private abbrev oneActions : alloc.vec.Vec Unit := ⟨[()], by simp; scalar_tac⟩
private abbrev unlawfulView : kripke_quiver.ClosedView Unit Std.Usize Unit Unit 1#usize 1#usize :=
  ⟨(), oneQuiver, oneSlot, oneActions⟩

private theorem one_quiver_new :
    potentia.quiver.Quiv.new oneLabel oneIncidence = ok (.Ok oneQuiver) := by
  unfold potentia.quiver.Quiv.new potentia.quiver.Quiv.new_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  change loop (quiverBody oneLabel oneIncidence) (matchIter oneIncidence 0 0#usize) = _
  apply loop_one _ _ (matchIter oneIncidence 1 1#usize)
  · simp [quiverBody, potentia.quiver.Quiv.new_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, matchIter, Array.to_slice, oneIncidence,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Quiv.validate_endpoint,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [quiverBody, potentia.quiver.Quiv.new_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, oneIncidence, Array.make, oneQuiver]

private theorem one_match :
    kripke_quiver.ClosedView.matching_arrow 1#usize unlawfulModel (poisonedEq Unit)
      oneIncidence oneSlot 0#usize 0#usize = ok (.Ok 0#usize) := by
  unfold kripke_quiver.ClosedView.matching_arrow kripke_quiver.ClosedView.matching_arrow_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  change loop (matchBody oneSlot 0#usize 0#usize) (matchIter oneIncidence 0 0#usize, none) = _
  apply loop_one _ _ (matchIter oneIncidence 1 1#usize, some 0#usize)
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body, matchIter,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, oneIncidence, oneSlot,
      Array.make, count_step 0#usize 1#usize rfl, potentia.quiver.Incidence.impl.source,
      Array.index_usize, core.option.Option.is_some]
  · simp [matchBody, kripke_quiver.ClosedView.matching_arrow_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Array.to_slice, oneIncidence, Array.make]

private theorem unlawful_row :
    kripke_quiver.ClosedView.admit_row unlawfulModel (poisonedEq Unit) ()
      oneQuiver oneSlot (Array.repeat 1#usize none) 0#usize 2#usize = ok (.Ok oneObserved) := by
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  change loop (rowBody unlawfulModel (poisonedEq Unit) () oneQuiver oneSlot 0#usize 2#usize)
    (range 0#usize 2#usize, Array.repeat 1#usize none) = _
  apply loop_one _ _ (range 1#usize 2#usize, oneObserved)
  · have matched := one_match
    simp only [unlawfulModel, unlawfulEq, oneIncidence, oneSlot, Array.make] at matched
    simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl,
      potentia.quiver.Quiv.labels, potentia.quiver.Quiv.incidences, oneLabel,
      Array.make, Array.index_usize, unlawfulModel, matched, oneIncidence,
      potentia.quiver.Incidence.impl.target, core.result.Result.Insts.CoreOpsTry.branch,
      unlawfulEq, Array.index_mut_usize, Array.update, oneObserved, Array.repeat]
  · simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 1#usize 2#usize 2#usize (by simp) rfl,
      potentia.quiver.Quiv.labels, oneQuiver, oneLabel, Array.make, Array.index_usize,
      unlawfulModel]

private theorem unlawful_rows :
    kripke_quiver.ClosedView.admit_rows unlawfulModel (poisonedEq Unit) ()
      oneQuiver oneSlot 2#usize = ok (.Ok oneObserved) := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
  change loop (rowsBody unlawfulModel (poisonedEq Unit) () oneQuiver oneSlot 2#usize)
    (range 0#usize 1#usize, Array.repeat 1#usize none) = _
  apply loop_one _ _ (range 1#usize 1#usize, oneObserved)
  · simp [rowsBody, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, unlawful_row,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [rowsBody, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_done 1#usize 1#usize (by simp)]

private theorem unlawful_actions :
    kripke_quiver.ClosedView.collect_actions 1#usize unlawfulModel (poisonedEq Unit)
      oneObserved oneSlot = ok (.Ok oneActions) := by
  unfold kripke_quiver.ClosedView.collect_actions kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  change loop (collectBody Unit oneSlot)
    (collectIter [some ()] 0#usize, alloc.vec.Vec.new Unit) = _
  exact loop_one _ _ (collectIter [] 1#usize, oneActions) _
    (collect_step Unit oneSlot _ _ _ _ _ _ (count_step _ _ rfl)
      (push_step _ _ _ rfl (by simp; scalar_tac)))
    (collect_done Unit oneSlot _ _)

/-- True-equality soundness is vacuous here. The unlawful overridden `ne` still
admits a callback target 1 for the sole incidence 0→0 and sole label 0. -/
theorem false_eq_cannot_replace_ne_soundness :
    (∀ x y, unlawfulModel.corecmpEqInst.partialEqInst.eq x y = ok true → x = y) ∧
    ¬ NeAcceptSound unlawfulModel ∧
    unlawfulModel.successor () 0#usize 0#usize = ok (.Ok (.Step () 1#usize)) ∧
    unlawfulView.quiver.vertices.val = [0#usize] ∧
    unlawfulView.quiver.arrows.val = [⟨0#usize, 0#usize⟩] ∧
    kripke_quiver.ClosedView.new unlawfulModel (poisonedEq Unit) () oneLabel
      oneIncidence oneSlot 2#usize = ok (.Ok unlawfulView) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
  · intro x y returned
    simp [unlawfulModel, unlawfulEq] at returned
  · intro sound
    have same : 1#usize = 0#usize := sound 1#usize 0#usize rfl
    have values := congrArg UScalar.val same
    simp at values
  · unfold kripke_quiver.ClosedView.new
    rw [one_quiver_new]
    simp only [bind_tc_ok]
    rw [unlawful_rows]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [unlawful_actions]
    rfl

private theorem zero_budget_row :
    kripke_quiver.ClosedView.admit_row poisonedModel (poisonedEq Std.Usize) ()
      quiver slots initialObserved 0#usize 0#usize =
      ok (.Err (kripke_quiver.AdmissionError.RowBudget 0#usize 0#usize)) := by
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_row_loop.body, range_done 0#usize 0#usize (by simp)]

private theorem zero_budget_rows :
    kripke_quiver.ClosedView.admit_rows poisonedModel (poisonedEq Std.Usize) ()
      quiver slots 0#usize =
      ok (.Err (kripke_quiver.AdmissionError.RowBudget 0#usize 0#usize)) := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_rows_loop.body,
    range_step 0#usize 2#usize 1#usize (by simp) rfl, zero_budget_row,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- Zero inspections refuse at the first row even though successor diverges;
the generated constructor never invokes that callback on this branch. -/
theorem zero_budget_constructor :
    kripke_quiver.ClosedView.new poisonedModel (poisonedEq Std.Usize) () labels incidences
      slots 0#usize = ok (.Err (kripke_quiver.AdmissionError.RowBudget 0#usize 0#usize)) := by
  unfold kripke_quiver.ClosedView.new
  rw [quiver_new]
  simp only [bind_tc_ok]
  rw [zero_budget_rows]
  rfl

end Minerva.Verification.KripkeQuiver.AdmissionExamples

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.distinct_source_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.distinct_source_matching

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.missing_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.missing_matching

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.repeated_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.repeated_matching

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.equal_labels_constructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.equal_labels_constructor

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.false_eq_cannot_replace_ne_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.false_eq_cannot_replace_ne_soundness

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.zero_budget_constructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.zero_budget_constructor

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.equal_labels_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.equal_labels_coverage

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionExamples.step_after_end_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionExamples.step_after_end_excluded
