import Minerva.Verification.KripkeQuiver.ExecutionCompletion

/-! Exact action-comparison stops in the generated recheck. Readiness covers
only the accepted prefix and the stopping target comparison. Full interpretation
still admits the entire incidence word before making any successor call. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine

variable {M S Action E : Type} {V A CAP : Std.Usize}

/-- Interpret a denied action comparison using an existing normal refusal type.
The proof argument excludes accepted true; outer failure and divergence remain
outer outcomes rather than becoming normal refusals. -/
def actionComparisonStop {Value Err : Type} (refusal : Err) (outcome : Result Bool)
    (denied : outcome ≠ ok true) : Result (core.result.Result Value Err) :=
  match outcome, denied with
  | ok false, _ => ok (.Err refusal)
  | ok true, impossible => False.elim (impossible rfl)
  | fail error, _ => fail error
  | div, _ => div

/-- Literal reads and the actual successor reach this action comparison after an
accepted target comparison. The returned action need not equal the cache value. -/
def ActionComparisonAt (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (arrow : Std.Usize) (outcome : Result Bool) : Prop :=
  ∃ incidence source target actualTarget slot action cached,
    quiver.arrows.val[arrow.val]? = some incidence ∧
    quiver.vertices.val[incidence.source.val]? = some source ∧
    quiver.vertices.val[incidence.target.val]? = some target ∧
    slots.val[arrow.val]? = some slot ∧ cache.val[arrow.val]? = some cached ∧
    MI.successor model source slot = ok (.Ok (.Step action actualTarget)) ∧
    MI.corecmpEqInst.partialEqInst.eq actualTarget target = ok true ∧
    AE.partialEqInst.eq action cached = outcome

/-- A literal rechecked occurrence supplies the comparison inputs. Only its
target self-comparison and the exact action self-comparison answer are needed. -/
theorem ActionComparisonAt.of_rechecked (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (quiver : potentia.quiver.Quiv S V A)
    (slots : Array Std.Usize A) (cache : Slice Action) (arrow : Std.Usize)
    (action : Action) (outcome : Result Bool)
    (occurrence : Rechecked MI model quiver slots cache arrow action)
    (targets : ∀ (incidence : potentia.quiver.Incidence) (target : S),
      quiver.arrows.val[arrow.val]? = some incidence →
      quiver.vertices.val[incidence.target.val]? = some target →
      MI.corecmpEqInst.partialEqInst.eq target target = ok true)
    (compared : AE.partialEqInst.eq action action = outcome) :
    ActionComparisonAt MI AE model quiver slots cache arrow outcome := by
  obtain ⟨incidence, source, target, slot, cached, _, _, _, _, incidenceRead,
    sourceRead, targetRead, slotRead, cacheRead, queried, sameAction⟩ := occurrence
  subst cached
  exact ⟨incidence, source, target, target, slot, action, action, incidenceRead,
    sourceRead, targetRead, slotRead, cacheRead, queried,
    targets incidence target incidenceRead targetRead, compared⟩

private theorem recheck_body_stop (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (quiver : potentia.quiver.Quiv S V A)
    (slots : Array Std.Usize A) (cache : Slice Action) (word : Slice Std.Usize)
    (k : Nat) (arrow : Std.Usize) (outcome : Result Bool)
    (arrowAt : word.val[k]? = some arrow)
    (stopping : ActionComparisonAt MI AE model quiver slots cache arrow outcome)
    (denied : outcome ≠ ok true) (observed : alloc.vec.Vec Action) :
    kripke_quiver.ClosedView.recheck_actions_loop.body MI AE model quiver slots cache
      ⟨word, k⟩ observed = (do
        let reply ← actionComparisonStop (.ChangedOccurrence arrow) outcome denied
        ok (.done reply)) := by
  obtain ⟨before, selected⟩ := List.getElem?_eq_some_iff.mp arrowAt
  have advanced : core.slice.iter.IteratorSliceIter.next
      (⟨word, k⟩ : core.slice.iter.Iter Std.Usize) = ok (some arrow, ⟨word, k + 1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, before]
    exact selected
  obtain ⟨incidence, source, target, actualTarget, slot, action, cached,
    incidenceRead, sourceRead, targetRead, slotRead, cacheRead, queried,
    targetAccepted, compared⟩ := stopping
  have incidenceIndexed : Array.index_usize quiver.arrows arrow = ok incidence := by
    simp [Array.index_usize, incidenceRead]
  have sourceIndexed : Array.index_usize quiver.vertices incidence.source = ok source := by
    simp [Array.index_usize, sourceRead]
  have targetIndexed : Array.index_usize quiver.vertices incidence.target = ok target := by
    simp [Array.index_usize, targetRead]
  have slotIndexed : Array.index_usize slots arrow = ok slot := by
    simp [Array.index_usize, slotRead]
  have cacheIndexed : Slice.index_usize cache arrow = ok cached := by
    simp [Slice.index_usize, cacheRead]
  unfold kripke_quiver.ClosedView.recheck_actions_loop.body
  rw [advanced]
  simp only [bind_tc_ok, potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target]
  dsimp! only
  rw [incidenceIndexed]
  simp only [bind_tc_ok]
  rw [sourceIndexed]
  simp only [bind_tc_ok]
  rw [slotIndexed]
  simp only [bind_tc_ok]
  rw [queried]
  simp only [bind_tc_ok]
  rw [targetIndexed]
  simp only [bind_tc_ok]
  rw [targetAccepted]
  simp only [bind_tc_ok, ↓reduceIte]
  rw [cacheIndexed]
  simp only [bind_tc_ok]
  rw [compared]
  cases outcome with
  | ok accepted =>
      cases accepted with
      | false => rfl
      | true => exact False.elim (denied rfl)
  | fail _ => rfl
  | div => rfl

private theorem recheck_loop_stop (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (quiver : potentia.quiver.Quiv S V A)
    (slots : Array Std.Usize A) (cache : Slice Action) (word : Slice Std.Usize)
    (k : Nat) (arrow : Std.Usize) (prefixActions : List Action) (outcome : Result Bool)
    (arrowAt : word.val[k]? = some arrow)
    (pairs : List.Forall₂ (Rechecked MI model quiver slots cache) (word.val.take k) prefixActions)
    (comparisons : WordComparisons MI AE quiver cache (word.val.take k))
    (stopping : ActionComparisonAt MI AE model quiver slots cache arrow outcome)
    (denied : outcome ≠ ok true)
    (index : Nat) (within : index ≤ k) (observed : alloc.vec.Vec Action)
    (prefixValue : observed.val = prefixActions.take index) :
    kripke_quiver.ClosedView.recheck_actions_loop MI AE ⟨word, index⟩ model quiver slots
      cache observed = actionComparisonStop (.ChangedOccurrence arrow) outcome denied := by
  obtain ⟨stopBefore, _⟩ := List.getElem?_eq_some_iff.mp arrowAt
  have prefixLength : prefixActions.length = k := by
    have length := pairs.length_eq.symm
    simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt stopBefore)] using length
  by_cases before : index < k
  · have beforeWord : index < word.val.length := by omega
    have beforePrefix : index < (word.val.take k).length := by
      simp only [List.length_take]
      omega
    have actionBound : index < prefixActions.length := by omega
    let selectedArrow := word.val[index]
    let action := prefixActions[index]
    have occurrence : Rechecked MI model quiver slots cache selectedArrow action := by
      have selectedPair := pairs.get beforePrefix actionBound
      change Rechecked MI model quiver slots cache ((word.val.take k)[index])
        (prefixActions[index]) at selectedPair
      simpa only [List.getElem_take] using selectedPair
    obtain ⟨incidence, source, target, slot, cached, _, _, _, _, incidenceRead,
      sourceRead, targetRead, slotRead, cacheRead, queried, sameAction⟩ := occurrence
    subst cached
    have selected : selectedArrow ∈ word.val.take k := by
      simpa only [List.getElem_take] using List.getElem_mem beforePrefix
    obtain ⟨targetComparisons, actionComparisons⟩ := comparisons selectedArrow selected
    have targetAccepted := targetComparisons incidence target incidenceRead targetRead
    have actionAccepted := actionComparisons action cacheRead
    have incidenceIndexed : Array.index_usize quiver.arrows selectedArrow = ok incidence := by
      simp [Array.index_usize, incidenceRead]
    have sourceIndexed : Array.index_usize quiver.vertices incidence.source = ok source := by
      simp [Array.index_usize, sourceRead]
    have targetIndexed : Array.index_usize quiver.vertices incidence.target = ok target := by
      simp [Array.index_usize, targetRead]
    have slotIndexed : Array.index_usize slots selectedArrow = ok slot := by
      simp [Array.index_usize, slotRead]
    have cacheIndexed : Slice.index_usize cache selectedArrow = ok action := by
      simp [Slice.index_usize, cacheRead]
    have beforeMaximum : observed.val.length < Usize.max := by
      have wordBound := word.property
      have prefixObserved := congrArg List.length prefixValue
      simp only [List.length_take] at prefixObserved
      omega
    obtain ⟨nextActions, pushed, appendActions⟩ :=
      spec_imp_exists (alloc.vec.Vec.push_spec observed action beforeMaximum)
    have nextPrefix : nextActions.val = prefixActions.take (index + 1) := by
      rw [appendActions, prefixValue]
      exact List.take_concat_get' prefixActions index actionBound
    have advanced : core.slice.iter.IteratorSliceIter.next
        (⟨word, index⟩ : core.slice.iter.Iter Std.Usize) =
        ok (some selectedArrow, ⟨word, index + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, beforeWord, selectedArrow]
      rfl
    have step : kripke_quiver.ClosedView.recheck_actions_loop.body MI AE model quiver slots
        cache ⟨word, index⟩ observed = ok (.cont (⟨word, index + 1⟩, nextActions)) := by
      unfold kripke_quiver.ClosedView.recheck_actions_loop.body
      rw [advanced]
      simp only [bind_tc_ok, potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
        potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target]
      dsimp! only
      rw [incidenceIndexed]
      simp only [bind_tc_ok]
      rw [sourceIndexed]
      simp only [bind_tc_ok]
      rw [slotIndexed]
      simp only [bind_tc_ok]
      rw [queried]
      simp only [bind_tc_ok]
      rw [targetIndexed]
      simp only [bind_tc_ok]
      rw [targetAccepted]
      simp only [bind_tc_ok, ↓reduceIte]
      rw [cacheIndexed]
      simp only [bind_tc_ok]
      rw [actionAccepted]
      simp only [bind_tc_ok, ↓reduceIte]
      rw [pushed]
      simp only [bind_tc_ok]
    have continued := recheck_loop_stop MI AE model quiver slots cache word k arrow prefixActions
      outcome arrowAt pairs comparisons stopping denied (index + 1) (by omega) nextActions nextPrefix
    unfold kripke_quiver.ClosedView.recheck_actions_loop
    rw [loop.eq_1]
    dsimp! only
    rw [step]
    exact continued
  · have atStop : index = k := by omega
    subst index
    have stopped := recheck_body_stop MI AE model quiver slots cache word k arrow outcome
      arrowAt stopping denied observed
    unfold kripke_quiver.ClosedView.recheck_actions_loop
    rw [loop.eq_1]
    dsimp! only
    rw [stopped]
    cases outcome with
    | ok accepted =>
        cases accepted with
        | false => rfl
        | true => exact False.elim (denied rfl)
    | fail _ => rfl
    | div => rfl
termination_by k - index
decreasing_by omega

/-- Accepted prefix comparisons reach the exact stopping occurrence. No suffix
callback or comparison readiness is required for the actual generated recheck. -/
theorem recheck_actions_action_stop (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (quiver : potentia.quiver.Quiv S V A)
    (slots : Array Std.Usize A) (cache : Slice Action) (word : Slice Std.Usize)
    (k : Nat) (arrow : Std.Usize) (prefixActions : List Action) (outcome : Result Bool)
    (arrowAt : word.val[k]? = some arrow)
    (pairs : List.Forall₂ (Rechecked MI model quiver slots cache) (word.val.take k) prefixActions)
    (comparisons : WordComparisons MI AE quiver cache (word.val.take k))
    (stopping : ActionComparisonAt MI AE model quiver slots cache arrow outcome)
    (denied : outcome ≠ ok true) :
    kripke_quiver.ClosedView.recheck_actions MI AE model quiver slots cache word =
      actionComparisonStop (.ChangedOccurrence arrow) outcome denied := by
  have completed := recheck_loop_stop MI AE model quiver slots cache word k arrow prefixActions
    outcome arrowAt pairs comparisons stopping denied 0 (by omega)
    (alloc.vec.Vec.with_capacity Action (Slice.len word))
    (by simp [alloc.vec.Vec.with_capacity])
  simpa only [kripke_quiver.ClosedView.recheck_actions,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok] using completed

/-- The full incidence word is validated first. Once it fits capacity, the
generated interpreter preserves the exact later comparison refusal or outer stop. -/
theorem interpret_word_action_stop (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (view : View M S Action E V A)
    (source target : Std.Usize) (word : Slice Std.Usize)
    (k : Nat) (arrow : Std.Usize) (prefixActions : List Action) (outcome : Result Bool)
    (sourceBound : source.val < V.val) (capacity : word.val.length ≤ CAP.val)
    (path : (incidenceSystem view.quiver.arrows.val).Path word.val source target)
    (arrowAt : word.val[k]? = some arrow)
    (pairs : List.Forall₂
      (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
      (word.val.take k) prefixActions)
    (comparisons : WordComparisons MI AE view.quiver (alloc.vec.Vec.deref view.actions) (word.val.take k))
    (stopping : ActionComparisonAt MI AE view.model view.quiver view.slots
      (alloc.vec.Vec.deref view.actions) arrow outcome)
    (denied : outcome ≠ ok true) :
    kripke_quiver.ClosedView.interpret_word CAP MI AE view source word =
      actionComparisonStop (.Recheck (.ChangedOccurrence arrow)) outcome denied := by
  obtain ⟨nativePath, pathReturned, _, _, _, _, _, _, indices⟩ :=
    view_path_complete CAP MI AE view source target word sourceBound capacity path
  have stopped := recheck_actions_action_stop MI AE view.model view.quiver view.slots
    (alloc.vec.Vec.deref view.actions) word k arrow prefixActions outcome arrowAt pairs comparisons stopping denied
  simp only [kripke_quiver.ClosedView.interpret_word, pathReturned, indices, bind_tc_ok]
  rw [stopped]
  cases outcome with
  | ok accepted =>
      cases accepted with
      | false => rfl
      | true => exact False.elim (denied rfl)
  | fail _ => rfl
  | div => rfl

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.actionComparisonStop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.actionComparisonStop

/-- info: 'Minerva.Verification.KripkeQuiver.ActionComparisonAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ActionComparisonAt

/-- info: 'Minerva.Verification.KripkeQuiver.ActionComparisonAt.of_rechecked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ActionComparisonAt.of_rechecked

/-- info: 'Minerva.Verification.KripkeQuiver.recheck_actions_action_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.recheck_actions_action_stop

/-- info: 'Minerva.Verification.KripkeQuiver.interpret_word_action_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_word_action_stop
