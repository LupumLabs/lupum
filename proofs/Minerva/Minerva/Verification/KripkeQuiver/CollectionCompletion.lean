import Minerva.Verification.KripkeQuiver.Collection

/-! A fully observed finite action array completes generated collection. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

private abbrev CollectionIterator (Action : Type) (A : Std.Usize) :=
  core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter (Option Action) A)

private abbrev collectionIterator {Action : Type} {A : Std.Usize}
    (remaining : List (Option Action)) (count : Std.Usize) :
    CollectionIterator Action A :=
  ⟨⟨remaining⟩, count⟩

private theorem collect_actions_loop_complete {Action E : Type} {A : Std.Usize}
    (slots : Array Std.Usize A) (actions : List Action) :
    ∀ (remaining : List Action) (collected : List Action) (count : Std.Usize)
      (before : alloc.vec.Vec Action),
      collected ++ remaining = actions → before.val = collected →
      count.val = collected.length → collected.length + remaining.length = A.val →
      ∃ returned : alloc.vec.Vec Action,
        kripke_quiver.ClosedView.collect_actions_loop E
          (collectionIterator (remaining.map some) count) slots before =
            ok (.Ok returned) ∧ returned.val = actions := by
  intro remaining
  induction remaining with
  | nil =>
      intro collected count before partition beforeValue countValue lengthValue
      have collectedActions : collected = actions := by
        simpa only [List.append_nil] using partition
      have done : kripke_quiver.ClosedView.collect_actions_loop.body E slots
          (collectionIterator [] count) before = ok (.done (.Ok before)) := by
        simp [kripke_quiver.ClosedView.collect_actions_loop.body,
          core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
      refine ⟨before, ?_, ?_⟩
      · unfold kripke_quiver.ClosedView.collect_actions_loop
        rw [loop.eq_1]
        dsimp! only
        rw [done]
      · exact beforeValue.trans collectedActions
  | cons action rest ih =>
      intro collected count before partition beforeValue countValue lengthValue
      have arrayBound : A.val ≤ Usize.max := by scalar_tac
      have collectedBound : collected.length < A.val := by
        have h := lengthValue
        simp only [List.length_cons] at h
        omega
      have beforeMaximum : before.val.length < Usize.max := by
        rw [beforeValue]
        omega
      obtain ⟨nextCount, incremented, nextCountValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
      obtain ⟨nextActions, pushed, appendActions⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec before action beforeMaximum)
      have bodyStep : kripke_quiver.ClosedView.collect_actions_loop.body E slots
          (collectionIterator (some action :: rest.map some) count) before =
            ok (.cont (collectionIterator (rest.map some) nextCount, nextActions)) := by
        simp [collectionIterator, kripke_quiver.ClosedView.collect_actions_loop.body,
          core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
          incremented, pushed]
      have nextPartition : (collected ++ [action]) ++ rest = actions := by
        rw [List.append_assoc, List.cons_append]
        exact partition
      have nextBeforeValue : nextActions.val = collected ++ [action] := by
        rw [appendActions, beforeValue]
      have nextCountValue' : nextCount.val = (collected ++ [action]).length := by
        rw [nextCountValue, countValue]
        simp
      have nextLengthValue : (collected ++ [action]).length + rest.length = A.val := by
        have h := lengthValue
        simp only [List.length_cons] at h
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      obtain ⟨returned, finished, exactActions⟩ :=
        ih (collected ++ [action]) nextCount nextActions nextPartition nextBeforeValue
          nextCountValue' nextLengthValue
      refine ⟨returned, ?_, exactActions⟩
      unfold kripke_quiver.ClosedView.collect_actions_loop
      rw [loop.eq_1]
      dsimp! only
      rw [bodyStep]
      exact finished

/-- If every array entry contains its corresponding action, actual generated
collection returns that ordered action list, including repeats. -/
theorem collect_actions_complete (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (observed : Array (Option Action) A)
    (slots : Array Std.Usize A) (actions : List Action)
    (complete : observed.val = actions.map some) :
    ∃ returned : alloc.vec.Vec Action,
      kripke_quiver.ClosedView.collect_actions V MI AE observed slots =
        ok (.Ok returned) ∧ returned.val = actions := by
  have actionLength : actions.length = A.val := by
    have length := congrArg List.length complete
    simpa only [List.length_map, observed.property] using length.symm
  obtain ⟨returned, completed, exactActions⟩ := collect_actions_loop_complete
    (Action := Action) (E := E) (A := A) (slots := slots) (actions := actions)
    (remaining := actions) (collected := []) (count := 0#usize)
    (before := alloc.vec.Vec.with_capacity Action A)
    (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp) (by simpa using actionLength)
  refine ⟨returned, ?_, exactActions⟩
  unfold kripke_quiver.ClosedView.collect_actions
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  rw [complete]
  exact completed

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.collect_actions_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.collect_actions_complete
