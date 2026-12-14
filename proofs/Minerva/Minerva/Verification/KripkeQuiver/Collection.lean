import Kripke.Funs
import ArrayIntoIterModel
import Minerva.Verification.KripkeQuiver.Basic

/-! Successful collection preserves every observed owned action in array order.
    Refusal, outer failure, and divergence carry no successful witness. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

private abbrev CollectionIterator (Action : Type) (A : Std.Usize) :=
  core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter (Option Action) A)

private def CollectionInvariant (observed : Array (Option Action) A)
    (state : CollectionIterator Action A × alloc.vec.Vec Action) : Prop :=
  observed.val = state.2.val.map some ++ state.1.iter.remaining

private def CollectionResult (observed : Array (Option Action) A)
    (result : core.result.Result (alloc.vec.Vec Action)
      (kripke_quiver.AdmissionError E)) : Prop :=
  match result with
  | .Err _ => True
  | .Ok actions => actions.val.map some = observed.val

private theorem collection_body (observed : Array (Option Action) A)
    (slots : Array Std.Usize A) (iter : CollectionIterator Action A)
    (actions : alloc.vec.Vec Action)
    (valid : CollectionInvariant observed (iter, actions)) :
    Returns (kripke_quiver.ClosedView.collect_actions_loop.body E slots iter actions)
      (fun result => match result with
        | .cont next => CollectionInvariant observed next
        | .done value => CollectionResult observed value) := by
  change observed.val = actions.val.map some ++ iter.iter.remaining at valid
  unfold kripke_quiver.ClosedView.collect_actions_loop.body
  cases remaining : iter.iter.remaining with
  | nil =>
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      remaining, bind_tc_ok]
    dsimp! only
    rw [returns_ok]
    change actions.val.map some = observed.val
    simpa only [remaining, List.append_nil] using valid.symm
  | cons observedAction rest =>
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      remaining, bind_assoc, bind_tc_ok]
    dsimp! only
    rw [returns_bind]
    intro nextCount _
    cases observedAction with
    | none =>
      rw [returns_bind]
      intro slot _
      simp [Returns, CollectionResult]
    | some action =>
      rw [returns_bind]
      intro nextActions pushed
      rw [returns_ok]
      change observed.val = nextActions.val.map some ++ rest
      have lengthEquation := congrArg List.length valid
      simp only [remaining, List.length_append, List.length_map, List.length_cons]
        at lengthEquation
      have arrayLength := observed.property
      have maximum : A.val ≤ Usize.max := by scalar_tac
      have beforeMaximum : actions.val.length < Usize.max := by omega
      have appendActions : nextActions.val = actions.val ++ [action] := by
        have specification := alloc.vec.Vec.push_spec actions action beforeMaximum
        simpa only [pushed, WP.spec_ok] using specification
      rw [appendActions, List.map_append]
      simpa only [remaining, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] using valid

private theorem collection_loop (observed : Array (Option Action) A)
    (slots : Array Std.Usize A)
    (state : CollectionIterator Action A × alloc.vec.Vec Action)
    (valid : CollectionInvariant observed state) :
    Returns (kripke_quiver.ClosedView.collect_actions_loop E state.1 slots state.2)
      (CollectionResult observed) := by
  unfold kripke_quiver.ClosedView.collect_actions_loop
  apply returns_loop (inv := CollectionInvariant observed)
  · rintro ⟨iter, actions⟩ valid
    dsimp only
    intro result returned
    have preserved := collection_body observed slots iter actions valid result returned
    cases result <;> exact preserved
  · exact valid

/-- Successful actual generated collection returns exactly the observed action
word, in order, with no equality, callback-totality, or cloning premise. -/
theorem collect_actions_success (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (observed : Array (Option Action) A)
    (slots : Array Std.Usize A) (actions : alloc.vec.Vec Action)
    (returned : kripke_quiver.ClosedView.collect_actions V MI AE observed slots =
      ok (.Ok actions)) : actions.val.map some = observed.val := by
  unfold kripke_quiver.ClosedView.collect_actions at returned
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok] at returned
  have valid : CollectionInvariant observed
      (⟨⟨observed.val⟩, 0#usize⟩, alloc.vec.Vec.with_capacity Action A) := by
    simp [CollectionInvariant, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  exact collection_loop observed slots _ valid _ returned

/-- Successful collection has exactly one owned action for each array position. -/
theorem collect_actions_length (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (observed : Array (Option Action) A)
    (slots : Array Std.Usize A) (actions : alloc.vec.Vec Action)
    (returned : kripke_quiver.ClosedView.collect_actions V MI AE observed slots =
      ok (.Ok actions)) : actions.val.length = A.val := by
  have exactWord := collect_actions_success MI AE observed slots actions returned
  have exactLength := congrArg List.length exactWord
  simpa only [List.length_map, observed.property] using exactLength

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.collect_actions_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.collect_actions_success

/-- info: 'Minerva.Verification.KripkeQuiver.collect_actions_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.collect_actions_length
