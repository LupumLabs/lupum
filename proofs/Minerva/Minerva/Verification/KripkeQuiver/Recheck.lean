import Kripke.Funs
import Minerva.Verification.KripkeQuiver.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.TakeDrop

/-! Successful rechecks retain the requested occurrence positions and the actions
    returned by those very callbacks. Equality soundness is conditional on a
    successful true answer; neither callback totality nor initiality is assumed. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- An occurrence retains its array index, callback slot, endpoints, and cache
agreement. All bounds come from the successful indexing operations. -/
def Rechecked (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (arrow : Std.Usize) (action : Action) : Prop :=
  ∃ incidence source target slot cached,
    arrow.val < A.val ∧ incidence.source.val < V.val ∧ incidence.target.val < V.val ∧
    arrow.val < cache.val.length ∧
    quiver.arrows.val[arrow.val]? = some incidence ∧
    quiver.vertices.val[incidence.source.val]? = some source ∧
    quiver.vertices.val[incidence.target.val]? = some target ∧
    slots.val[arrow.val]? = some slot ∧ cache.val[arrow.val]? = some cached ∧
    MI.successor model source slot = ok (.Ok (.Step action target)) ∧ action = cached

private theorem array_read {T : Type} {N : Std.Usize} (array : Array T N)
    (index : Std.Usize) (value : T) (returned : Array.index_usize array index = ok value) :
    index.val < N.val ∧ array.val[index.val]? = some value := by
  cases read : array[index]? with
  | none => simp [Array.index_usize, read] at returned
  | some found =>
    have same : found = value := by simpa [Array.index_usize, read] using returned
    subst value
    have readValue : array.val[index.val]? = some found := by simpa using read
    have bound := (List.getElem?_eq_some_iff.mp readValue).choose
    exact ⟨by simpa only [array.property] using bound, rfl⟩

private theorem slice_read {T : Type} (slice : Slice T) (index : Std.Usize) (value : T)
    (returned : Slice.index_usize slice index = ok value) :
    index.val < slice.val.length ∧ slice.val[index.val]? = some value := by
  cases read : slice[index]? with
  | none => simp [Slice.index_usize, read] at returned
  | some found =>
    have same : found = value := by simpa [Slice.index_usize, read] using returned
    subst value
    have readValue : slice.val[index.val]? = some found := by simpa using read
    exact ⟨(List.getElem?_eq_some_iff.mp readValue).choose, rfl⟩

private theorem push_read {T : Type} (before after : alloc.vec.Vec T) (value : T)
    (returned : alloc.vec.Vec.push before value = ok after) :
    after.val = before.val ++ [value] := by
  unfold alloc.vec.Vec.push at returned
  dsimp only at returned
  split at returned
  · cases returned
    simp
  · simp at returned

private def RecheckInvariant (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize)
    (state : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Action) : Prop :=
  state.1.slice = word ∧ state.1.i ≤ word.val.length ∧
    List.Forall₂ (Rechecked MI model quiver slots cache)
      (word.val.take state.1.i) state.2.val

private def RecheckResult (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize)
    (result : core.result.Result (alloc.vec.Vec Action) (kripke_quiver.RecheckError E)) : Prop :=
  match result with
  | .Err _ => True
  | .Ok actions => List.Forall₂ (Rechecked MI model quiver slots cache) word.val actions.val

private theorem recheck_body (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize)
    (stateSound : ∀ x y, MI.corecmpEqInst.partialEqInst.eq x y = ok true → x = y)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (iter : core.slice.iter.Iter Std.Usize) (actions : alloc.vec.Vec Action)
    (valid : RecheckInvariant MI model quiver slots cache word (iter, actions)) :
    Returns (kripke_quiver.ClosedView.recheck_actions_loop.body MI AE model quiver slots
      cache iter actions) (fun result => match result with
      | .cont next => RecheckInvariant MI model quiver slots cache word next
      | .done value => RecheckResult MI model quiver slots cache word value) := by
  obtain ⟨sameSlice, within, pairs⟩ := valid
  change iter.slice = word at sameSlice
  change iter.i ≤ word.val.length at within
  change List.Forall₂ (Rechecked MI model quiver slots cache)
    (word.val.take iter.i) actions.val at pairs
  unfold kripke_quiver.ClosedView.recheck_actions_loop.body
  simp only [core.slice.iter.IteratorSliceIter.next]
  split
  · rename_i before
    simp only [bind_tc_ok, potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
      potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target]
    dsimp! only
    rw [returns_bind]
    intro incidence indexedIncidence
    rw [returns_bind]
    intro source indexedSource
    rw [returns_bind]
    intro slot indexedSlot
    rw [returns_bind]
    intro reply queried
    cases reply with
    | Err error => simp [Returns, RecheckResult]
    | Ok reply =>
      cases reply with
      | Disabled => simp [Returns, RecheckResult]
      | End => simp [Returns, RecheckResult]
      | Step action state =>
        rw [returns_bind]
        intro target indexedTarget
        rw [returns_bind]
        intro stateEqual checkedState
        cases stateEqual with
        | false => simp [Returns, RecheckResult]
        | true =>
          simp only [↓reduceIte]
          rw [returns_bind]
          intro cached indexedCache
          rw [returns_bind]
          intro actionEqual checkedAction
          cases actionEqual with
          | false => simp [Returns, RecheckResult]
          | true =>
            simp only [↓reduceIte]
            rw [returns_bind]
            intro nextActions pushed
            rw [returns_ok]
            have ⟨arrowBound, readIncidence⟩ :=
              array_read quiver.arrows _ incidence indexedIncidence
            have ⟨sourceBound, readSource⟩ :=
              array_read quiver.vertices incidence.source source indexedSource
            have ⟨targetBound, readTarget⟩ :=
              array_read quiver.vertices incidence.target target indexedTarget
            have ⟨_, readSlot⟩ := array_read slots _ slot indexedSlot
            have ⟨cacheBound, readCache⟩ := slice_read cache _ cached indexedCache
            have occurrence : Rechecked MI model quiver slots cache iter.slice[iter.i] action := by
              refine ⟨incidence, source, target, slot, cached, arrowBound, sourceBound,
                targetBound, cacheBound, readIncidence, readSource, readTarget,
                readSlot, readCache, ?_, actionSound _ _ checkedAction⟩
              simpa only [stateSound _ _ checkedState] using queried
            have appendActions := push_read actions nextActions action pushed
            have beforeWord : iter.i < word.val.length := by
              simpa only [Slice.len_val, Slice.length, sameSlice] using before
            have takeNext : word.val.take (iter.i + 1) =
                word.val.take iter.i ++ [iter.slice[iter.i]] := by
              rw [← sameSlice]
              change iter.slice.val.take (iter.i + 1) =
                iter.slice.val.take iter.i ++ [iter.slice.val[iter.i]]
              exact (List.take_concat_get' iter.slice.val iter.i
                (by simpa only [Slice.len_val, Slice.length] using before)).symm
            refine ⟨sameSlice, ?_, ?_⟩
            · change iter.i + 1 ≤ word.val.length
              omega
            · change List.Forall₂ (Rechecked MI model quiver slots cache)
                (word.val.take (iter.i + 1)) nextActions.val
              rw [takeNext, appendActions]
              exact List.rel_append pairs (.cons occurrence .nil)
  · rename_i exhausted
    simp only [bind_tc_ok]
    dsimp! only
    rw [returns_ok]
    change List.Forall₂ (Rechecked MI model quiver slots cache) word.val actions.val
    have doneWord : word.val.length ≤ iter.i := by
      simpa only [Slice.len_val, Slice.length, sameSlice, Nat.not_lt] using exhausted
    simpa only [List.take_of_length_le doneWord] using pairs

private theorem recheck_loop (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize)
    (stateSound : ∀ x y, MI.corecmpEqInst.partialEqInst.eq x y = ok true → x = y)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (state : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Action)
    (valid : RecheckInvariant MI model quiver slots cache word state) :
    Returns (kripke_quiver.ClosedView.recheck_actions_loop MI AE state.1 model quiver slots
      cache state.2) (RecheckResult MI model quiver slots cache word) := by
  unfold kripke_quiver.ClosedView.recheck_actions_loop
  apply returns_loop (inv := RecheckInvariant MI model quiver slots cache word)
  · rintro ⟨iter, actions⟩ valid
    dsimp only
    intro result returned
    have checked := recheck_body MI AE model quiver slots cache word stateSound actionSound
      iter actions valid result returned
    cases result <;> exact checked
  · exact valid

/-- Every successful generated recheck returns one actual callback action per
requested occurrence, in order, with literal agreement with the admitted cache. -/
theorem recheck_actions_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize)
    (stateSound : ∀ x y, MI.corecmpEqInst.partialEqInst.eq x y = ok true → x = y)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (actions : alloc.vec.Vec Action)
    (returned : kripke_quiver.ClosedView.recheck_actions MI AE model quiver slots cache word =
      ok (.Ok actions)) :
    List.Forall₂ (Rechecked MI model quiver slots cache) word.val actions.val := by
  unfold kripke_quiver.ClosedView.recheck_actions at returned
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok] at returned
  have valid : RecheckInvariant MI model quiver slots cache word
      (⟨word, 0⟩, alloc.vec.Vec.with_capacity Action (Slice.len word)) := by
    simp [RecheckInvariant, alloc.vec.Vec.with_capacity]
  exact recheck_loop MI AE model quiver slots cache word stateSound actionSound _ valid _ returned

/-- Repetition and cycles preserve multiplicity: success returns exactly as many
actions as the input occurrence word contains. -/
theorem recheck_actions_length (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize)
    (stateSound : ∀ x y, MI.corecmpEqInst.partialEqInst.eq x y = ok true → x = y)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (actions : alloc.vec.Vec Action)
    (returned : kripke_quiver.ClosedView.recheck_actions MI AE model quiver slots cache word =
      ok (.Ok actions)) : actions.val.length = word.val.length :=
  (recheck_actions_success MI AE model quiver slots cache word stateSound actionSound actions
    returned).length_eq.symm

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.recheck_actions_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.recheck_actions_success

/-- info: 'Minerva.Verification.KripkeQuiver.recheck_actions_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.recheck_actions_length
