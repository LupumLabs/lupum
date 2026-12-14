import Minerva.Verification.KripkeQuiver.Collection

/-! Finite controls for the actual generated owned-action collection loop. -/

namespace Minerva.Verification.KripkeQuiver.CollectionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private def poisonedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def poisonedModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := poisonedEq Unit
  initial _ _ := fail .panic
  successor _ _ _ := div

private abbrev CollectIter (A : Std.Usize) :=
  core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter (Option Std.Usize) A)

private abbrev CollectState (A : Std.Usize) := CollectIter A × alloc.vec.Vec Std.Usize

private def body {A : Std.Usize} (slots : Array Std.Usize A)
    (state : CollectState A) :=
  kripke_quiver.ClosedView.collect_actions_loop.body Unit slots state.1 state.2

private abbrev iter {A : Std.Usize} (rest : List (Option Std.Usize)) (count : Std.Usize) :
    CollectIter A := ⟨⟨rest⟩, count⟩

private abbrev emptyActions : alloc.vec.Vec Std.Usize := alloc.vec.Vec.new Std.Usize
private abbrev firstActions : alloc.vec.Vec Std.Usize := ⟨[7#usize], by simp; scalar_tac⟩
private abbrev secondActions : alloc.vec.Vec Std.Usize :=
  ⟨[7#usize, 3#usize], by simp; scalar_tac⟩
private abbrev fullActions : alloc.vec.Vec Std.Usize :=
  ⟨[7#usize, 3#usize, 7#usize], by simp; scalar_tac⟩

private abbrev emptyObserved : Array (Option Std.Usize) 0#usize := Array.make 0#usize []
private abbrev emptySlots : Array Std.Usize 0#usize := Array.make 0#usize []
private abbrev completeObserved : Array (Option Std.Usize) 3#usize :=
  Array.make 3#usize [some 7#usize, some 3#usize, some 7#usize]
private abbrev missingObserved : Array (Option Std.Usize) 3#usize :=
  Array.make 3#usize [some 7#usize, none, some 3#usize]
private abbrev slots : Array Std.Usize 3#usize :=
  Array.make 3#usize [9#usize, 42#usize, 9#usize]

private theorem count_step (count nextCount : Std.Usize)
    (value : nextCount.val = count.val + 1) : count + 1#usize = ok nextCount := by
  obtain ⟨result, returned, resultValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
  have same : result = nextCount := by scalar_tac
  simpa only [same] using returned

private theorem push_step (before after : alloc.vec.Vec Std.Usize) (action : Std.Usize)
    (contents : after.val = before.val ++ [action])
    (within : before.val.length < Usize.max) : alloc.vec.Vec.push before action = ok after := by
  obtain ⟨result, returned, resultValue⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec before action within)
  have same : result = after := Subtype.ext (resultValue.trans contents.symm)
  simpa only [same] using returned

private theorem body_step {A : Std.Usize} (slots : Array Std.Usize A)
    (rest : List (Option Std.Usize)) (count nextCount action : Std.Usize)
    (before after : alloc.vec.Vec Std.Usize)
    (added : count + 1#usize = ok nextCount)
    (pushed : alloc.vec.Vec.push before action = ok after) :
    body slots (iter (some action :: rest) count, before) =
      ok (.cont (iter rest nextCount, after)) := by
  simp [body, kripke_quiver.ClosedView.collect_actions_loop.body, iter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, added, pushed]

private theorem body_done {A : Std.Usize} (slots : Array Std.Usize A)
    (count : Std.Usize) (actions : alloc.vec.Vec Std.Usize) :
    body slots (iter [] count, actions) = ok (.done (.Ok actions)) := by
  simp [body, kripke_quiver.ClosedView.collect_actions_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

/-- Empty collection returns an empty action word despite poisoned callbacks. -/
theorem empty_collection :
    kripke_quiver.ClosedView.collect_actions 1#usize poisonedModel (poisonedEq Std.Usize)
      emptyObserved emptySlots = ok (.Ok emptyActions) := by
  unfold kripke_quiver.ClosedView.collect_actions
    kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  change loop (body emptySlots) (iter [] 0#usize, emptyActions) = _
  rw [loop.eq_1, body_done]

/-- The generated loop retains both order and repeated equal action values. -/
theorem ordered_repeated_collection :
    kripke_quiver.ClosedView.collect_actions 1#usize poisonedModel (poisonedEq Std.Usize)
      completeObserved slots = ok (.Ok fullActions) := by
  unfold kripke_quiver.ClosedView.collect_actions
    kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  change loop (body slots)
    (iter [some 7#usize, some 3#usize, some 7#usize] 0#usize, emptyActions) = _
  have step0 := body_step slots [some 3#usize, some 7#usize] 0#usize 1#usize 7#usize
    emptyActions firstActions (count_step _ _ rfl) (push_step _ _ _ rfl (by simp; scalar_tac))
  have step1 := body_step slots [some 7#usize] 1#usize 2#usize 3#usize
    firstActions secondActions (count_step _ _ rfl) (push_step _ _ _ rfl (by simp; scalar_tac))
  have step2 := body_step slots [] 2#usize 3#usize 7#usize
    secondActions fullActions (count_step _ _ rfl) (push_step _ _ _ rfl (by simp; scalar_tac))
  calc
    loop (body slots)
        (iter [some 7#usize, some 3#usize, some 7#usize] 0#usize, emptyActions) =
      loop (body slots) (iter [some 3#usize, some 7#usize] 1#usize, firstActions) := by
        rw [loop.eq_1, step0]
    _ = loop (body slots) (iter [some 7#usize] 2#usize, secondActions) := by
      rw [loop.eq_1, step1]
    _ = loop (body slots) (iter [] 3#usize, fullActions) := by rw [loop.eq_1, step2]
    _ = ok (.Ok fullActions) := by rw [loop.eq_1, body_done]

/-- Refusal identifies the first missing position and its actual slot value. -/
theorem first_missing_occurrence :
    kripke_quiver.ClosedView.collect_actions 1#usize poisonedModel (poisonedEq Std.Usize)
      missingObserved slots =
      ok (.Err (kripke_quiver.AdmissionError.UnobservedOccurrence 1#usize 42#usize)) := by
  unfold kripke_quiver.ClosedView.collect_actions
    kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  change loop (body slots) (iter [some 7#usize, none, some 3#usize] 0#usize, emptyActions) = _
  have step0 := body_step slots [none, some 3#usize] 0#usize 1#usize 7#usize
    emptyActions firstActions (count_step _ _ rfl) (push_step _ _ _ rfl (by simp; scalar_tac))
  have refusal : body slots (iter [none, some 3#usize] 1#usize, firstActions) =
      ok (.done (.Err (kripke_quiver.AdmissionError.UnobservedOccurrence 1#usize 42#usize))) := by
    simp [body, kripke_quiver.ClosedView.collect_actions_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      count_step 1#usize 2#usize rfl, Array.index_usize, slots, Array.make]
  calc
    loop (body slots) (iter [some 7#usize, none, some 3#usize] 0#usize, emptyActions) =
      loop (body slots) (iter [none, some 3#usize] 1#usize, firstActions) := by
        rw [loop.eq_1, step0]
    _ = ok (.Err (kripke_quiver.AdmissionError.UnobservedOccurrence 1#usize 42#usize)) := by
      rw [loop.eq_1, refusal]

end Minerva.Verification.KripkeQuiver.CollectionExamples

/--
info: 'Minerva.Verification.KripkeQuiver.CollectionExamples.empty_collection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CollectionExamples.empty_collection

/--
info: 'Minerva.Verification.KripkeQuiver.CollectionExamples.ordered_repeated_collection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CollectionExamples.ordered_repeated_collection

/--
info: 'Minerva.Verification.KripkeQuiver.CollectionExamples.first_missing_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CollectionExamples.first_missing_occurrence
