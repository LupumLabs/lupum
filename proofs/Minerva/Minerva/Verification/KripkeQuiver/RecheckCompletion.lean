import Minerva.Verification.KripkeQuiver.Recheck

/-! Exact occurrence evidence and accepted local comparisons make the generated
    recheck terminate successfully. No global callback or equality law is needed. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- Only represented targets and cached actions selected by this word must
answer their reflexive comparisons normally and accept. -/
def WordComparisons (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (quiver : potentia.quiver.Quiv S V A) (cache : Slice Action)
    (word : List Std.Usize) : Prop :=
  ∀ arrow ∈ word,
    (∀ (incidence : potentia.quiver.Incidence) (target : S),
      quiver.arrows.val[arrow.val]? = some incidence →
      quiver.vertices.val[incidence.target.val]? = some target →
      MI.corecmpEqInst.partialEqInst.eq target target = ok true) ∧
    (∀ action, cache.val[arrow.val]? = some action →
      AE.partialEqInst.eq action action = ok true)

/-- Accepted comparisons at all actual target/cache reads suffice for any word. -/
theorem WordComparisons.of_reads (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (quiver : potentia.quiver.Quiv S V A)
    (cache : Slice Action) (word : List Std.Usize)
    (targets : ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence) (target : S),
      quiver.arrows.val[arrow.val]? = some incidence →
      quiver.vertices.val[incidence.target.val]? = some target →
      MI.corecmpEqInst.partialEqInst.eq target target = ok true)
    (cached : ∀ (arrow : Std.Usize) (action : Action), cache.val[arrow.val]? = some action →
      AE.partialEqInst.eq action action = ok true) :
    WordComparisons MI AE quiver cache word := by
  intro arrow _
  exact ⟨targets arrow, cached arrow⟩

private theorem recheck_loop_complete (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (quiver : potentia.quiver.Quiv S V A)
    (slots : Array Std.Usize A) (cache : Slice Action) (word : Slice Std.Usize)
    (actions : List Action)
    (pairs : List.Forall₂ (Rechecked MI model quiver slots cache) word.val actions)
    (comparisons : WordComparisons MI AE quiver cache word.val)
    (index : Nat) (within : index ≤ word.val.length) (observed : alloc.vec.Vec Action)
    (prefixValue : observed.val = actions.take index) :
    ∃ returned : alloc.vec.Vec Action,
      kripke_quiver.ClosedView.recheck_actions_loop MI AE ⟨word, index⟩ model quiver slots
        cache observed = ok (.Ok returned) ∧ returned.val = actions := by
  by_cases before : index < word.val.length
  · have actionBound : index < actions.length := by rw [← pairs.length_eq]; exact before
    let arrow := word.val[index]
    let action := actions[index]
    have occurrence : Rechecked MI model quiver slots cache arrow action :=
      pairs.get before actionBound
    obtain ⟨incidence, source, target, slot, cached, _, _, _, _, incidenceRead,
      sourceRead, targetRead, slotRead, cacheRead, queried, sameAction⟩ := occurrence
    subst cached
    have selected : arrow ∈ word.val := List.getElem_mem before
    obtain ⟨targetComparisons, actionComparisons⟩ := comparisons arrow selected
    have targetAccepted := targetComparisons incidence target incidenceRead targetRead
    have actionAccepted := actionComparisons action cacheRead
    have incidenceIndexed : Array.index_usize quiver.arrows arrow = ok incidence := by
      simp [Array.index_usize, incidenceRead]
    have sourceIndexed : Array.index_usize quiver.vertices incidence.source = ok source := by
      simp [Array.index_usize, sourceRead]
    have targetIndexed : Array.index_usize quiver.vertices incidence.target = ok target := by
      simp [Array.index_usize, targetRead]
    have slotIndexed : Array.index_usize slots arrow = ok slot := by
      simp [Array.index_usize, slotRead]
    have cacheIndexed : Slice.index_usize cache arrow = ok action := by
      simp [Slice.index_usize, cacheRead]
    have beforeMaximum : observed.val.length < Usize.max := by
      have wordBound := word.property
      have prefixLength := congrArg List.length prefixValue
      simp only [List.length_take] at prefixLength
      omega
    obtain ⟨nextActions, pushed, appendActions⟩ :=
      spec_imp_exists (alloc.vec.Vec.push_spec observed action beforeMaximum)
    have nextPrefix : nextActions.val = actions.take (index + 1) := by
      rw [appendActions, prefixValue]
      exact List.take_concat_get' actions index actionBound
    have advanced : core.slice.iter.IteratorSliceIter.next (⟨word, index⟩ :
        core.slice.iter.Iter Std.Usize) = ok (some arrow, ⟨word, index + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, before, arrow]
      rfl
    have step : kripke_quiver.ClosedView.recheck_actions_loop.body MI AE model quiver slots
        cache ⟨word, index⟩ observed = ok (.cont (⟨word, index + 1⟩, nextActions)) := by
      unfold kripke_quiver.ClosedView.recheck_actions_loop.body
      rw [advanced]
      simp only [bind_tc_ok,
        potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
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
    obtain ⟨returned, continued, exactActions⟩ :=
      recheck_loop_complete MI AE model quiver slots cache word actions pairs comparisons
        (index + 1) (by omega) nextActions nextPrefix
    refine ⟨returned, ?_, exactActions⟩
    unfold kripke_quiver.ClosedView.recheck_actions_loop
    rw [loop.eq_1]
    dsimp! only
    rw [step]
    exact continued
  · have fullPrefix : actions.take index = actions :=
      List.take_of_length_le (by rw [← pairs.length_eq]; omega)
    refine ⟨observed, ?_, prefixValue.trans fullPrefix⟩
    unfold kripke_quiver.ClosedView.recheck_actions_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
      core.slice.iter.IteratorSliceIter.next, before]
termination_by word.val.length - index
decreasing_by omega

/-- The actual generated recheck returns exactly the supplied ordered actions,
including repeated occurrences, from literal callback/cache evidence. -/
theorem recheck_actions_complete (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (cache : Slice Action) (word : Slice Std.Usize) (actions : List Action)
    (pairs : List.Forall₂ (Rechecked MI model quiver slots cache) word.val actions)
    (comparisons : WordComparisons MI AE quiver cache word.val) :
    ∃ returned : alloc.vec.Vec Action,
      kripke_quiver.ClosedView.recheck_actions MI AE model quiver slots cache word =
        ok (.Ok returned) ∧ returned.val = actions := by
  obtain ⟨returned, completed, exactActions⟩ :=
    recheck_loop_complete MI AE model quiver slots cache word actions pairs comparisons 0
      (by omega) (alloc.vec.Vec.with_capacity Action (Slice.len word))
      (by simp [alloc.vec.Vec.with_capacity])
  refine ⟨returned, ?_, exactActions⟩
  simpa only [kripke_quiver.ClosedView.recheck_actions,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok] using completed

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.WordComparisons.of_reads' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.WordComparisons.of_reads

/-- info: 'Minerva.Verification.KripkeQuiver.recheck_actions_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.recheck_actions_complete
