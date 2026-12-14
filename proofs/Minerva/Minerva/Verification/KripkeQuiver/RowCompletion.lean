import Minerva.Verification.KripkeQuiver.Admission
import Minerva.Verification.KripkeQuiver.MatchingCompletion

/-! A supplied admission witness and normal represented-target comparisons
    complete the actual row loop, preserving incoming observations elsewhere. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- Only targets read from actual incidences must answer self-inequality normally. -/
def AdmissionComparisons (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) : Prop :=
  ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence) (target : S),
    view.quiver.arrows.val[arrow.val]? = some incidence →
    view.quiver.vertices.val[incidence.target.val]? = some target →
    MI.corecmpEqInst.partialEqInst.ne target target = ok false

/-- A completed row fills its own cached actions and preserves every other row. -/
def RowFilled (view : View M S Action E V A) (vertex : Std.Usize)
    (before after : Array (Option Action) A) : Prop :=
  ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence) (action : Action),
    view.quiver.arrows.val[arrow.val]? = some incidence →
    view.actions.val[arrow.val]? = some action →
    after.val[arrow.val]? = if incidence.source = vertex then some (some action)
      else before.val[arrow.val]?

private def RowPrefix (view : View M S Action E V A) (vertex : Std.Usize)
    (before observed : Array (Option Action) A) (count : Nat) : Prop :=
  ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence)
    (action : Action) (slot : Std.Usize),
    view.quiver.arrows.val[arrow.val]? = some incidence →
    view.actions.val[arrow.val]? = some action →
    view.slots.val[arrow.val]? = some slot →
    observed.val[arrow.val]? =
      if incidence.source = vertex ∧ slot.val < count then some (some action)
      else before.val[arrow.val]?

private theorem cached_occurrence (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (arrow : Std.Usize) (incidence : potentia.quiver.Incidence) (action : Action)
    (incidenceRead : view.quiver.arrows.val[arrow.val]? = some incidence)
    (actionRead : view.actions.val[arrow.val]? = some action) :
    ∃ source target slot,
      view.quiver.vertices.val[incidence.source.val]? = some source ∧
      view.quiver.vertices.val[incidence.target.val]? = some target ∧
      view.slots.val[arrow.val]? = some slot ∧
      Kripke.Slot MI view.model source slot (.Step action target) ∧
      Kripke.Open MI view.model source slot := by
  obtain ⟨found, source, target, slot, _, _, _, foundRead, sourceRead,
    targetRead, slotRead, queried, opened, _⟩ := admitted.occurrences arrow action actionRead
  have same : found = incidence := Option.some.inj (foundRead.symm.trans incidenceRead)
  subst found
  exact ⟨source, target, slot, sourceRead, targetRead, slotRead, queried, opened⟩

private theorem row_prefix_skip (view : View M S Action E V A) (vertex slot next : Std.Usize)
    (before observed : Array (Option Action) A)
    (prefixValue : RowPrefix view vertex before observed slot.val)
    (nextValue : next.val = slot.val + 1)
    (absent : ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence)
      (action : Action) (foundSlot : Std.Usize),
      view.quiver.arrows.val[arrow.val]? = some incidence →
      view.actions.val[arrow.val]? = some action →
      view.slots.val[arrow.val]? = some foundSlot →
      incidence.source = vertex → foundSlot ≠ slot) :
    RowPrefix view vertex before observed next.val := by
  intro arrow incidence action foundSlot incidenceRead actionRead slotRead
  have unchanged :
      (incidence.source = vertex ∧ foundSlot.val < next.val) ↔
      (incidence.source = vertex ∧ foundSlot.val < slot.val) := by
    constructor
    · rintro ⟨sameSource, foundBefore⟩
      refine ⟨sameSource, ?_⟩
      have different := absent arrow incidence action foundSlot incidenceRead actionRead slotRead
        sameSource
      have differentValue : foundSlot.val ≠ slot.val :=
        fun same => different (UScalar.eq_of_val_eq same)
      omega
    · rintro ⟨sameSource, foundBefore⟩
      exact ⟨sameSource, by omega⟩
  simpa only [unchanged] using
    prefixValue arrow incidence action foundSlot incidenceRead actionRead slotRead

private theorem row_prefix_set (view : View M S Action E V A)
    (vertex slot next selected : Std.Usize) (action : Action)
    (before observed : Array (Option Action) A)
    (prefixValue : RowPrefix view vertex before observed slot.val)
    (nextValue : next.val = slot.val + 1)
    (matching : MatchesOccurrence view.quiver.arrows view.slots vertex slot selected)
    (unique : ∀ other, MatchesOccurrence view.quiver.arrows view.slots vertex slot other →
      other = selected)
    (selectedAction : view.actions.val[selected.val]? = some action) :
    RowPrefix view vertex before (observed.set selected (some action)) next.val := by
  obtain ⟨selectedIncidence, selectedBound, selectedRead, selectedSource, selectedSlot⟩ := matching
  intro arrow incidence cached foundSlot incidenceRead actionRead slotRead
  by_cases same : arrow = selected
  · subst arrow
    have sameIncidence : incidence = selectedIncidence :=
      Option.some.inj (incidenceRead.symm.trans selectedRead)
    have sameAction : cached = action := Option.some.inj (actionRead.symm.trans selectedAction)
    have sameSlot : foundSlot = slot := Option.some.inj (slotRead.symm.trans selectedSlot)
    have within : selected.val < observed.val.length := by
      simpa only [observed.property] using selectedBound
    have filled : incidence.source = vertex ∧ foundSlot.val < next.val := by
      exact ⟨sameIncidence ▸ selectedSource, by simpa only [sameSlot] using
        (show slot.val < next.val from by omega)⟩
    simp only [Array.set_val_eq, List.getElem?_set_self within, if_pos filled, sameAction]
  · have different : selected.val ≠ arrow.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal.symm)
    have unchanged :
        (incidence.source = vertex ∧ foundSlot.val < next.val) ↔
        (incidence.source = vertex ∧ foundSlot.val < slot.val) := by
      constructor
      · rintro ⟨sameSource, foundBefore⟩
        refine ⟨sameSource, ?_⟩
        by_contra notBefore
        have sameSlot : foundSlot = slot := UScalar.eq_of_val_eq (by omega)
        have bound : arrow.val < A.val := by
          have readBound := (List.getElem?_eq_some_iff.mp incidenceRead).choose
          simpa only [view.quiver.arrows.property] using readBound
        exact same (unique arrow ⟨incidence, bound, incidenceRead, sameSource,
          by simpa only [sameSlot] using slotRead⟩)
      · rintro ⟨sameSource, foundBefore⟩
        exact ⟨sameSource, by omega⟩
    simpa only [Array.set_val_eq, List.getElem?_set_ne different, unchanged] using
      prefixValue arrow incidence cached foundSlot incidenceRead actionRead slotRead

private theorem row_prefix_full (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (vertex stop : Std.Usize) (source : S) (before observed : Array (Option Action) A)
    (sourceRead : view.quiver.vertices.val[vertex.val]? = some source)
    (ended : Kripke.Slot MI view.model source stop .End)
    (prefixValue : RowPrefix view vertex before observed stop.val) :
    RowFilled view vertex before observed := by
  intro arrow incidence action incidenceRead actionRead
  obtain ⟨foundSource, target, slot, foundSourceRead, _, slotRead, queried, opened⟩ :=
    cached_occurrence MI view inspections admitted arrow incidence action incidenceRead actionRead
  have filled := prefixValue arrow incidence action slot incidenceRead actionRead slotRead
  by_cases sameSource : incidence.source = vertex
  · have sameLabel : foundSource = source := by
      rw [sameSource] at foundSourceRead
      exact Option.some.inj (foundSourceRead.symm.trans sourceRead)
    subst foundSource
    have beforeEnd := Kripke.step_lt_end MI view.model queried opened ended
    simpa only [sameSource, beforeEnd, and_self, if_true] using filled
  · simpa only [sameSource, false_and, if_false] using filled

private theorem row_loop_complete (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (comparisons : AdmissionComparisons MI view)
    (vertex : Std.Usize) (source : S) (vertexBound : vertex.val < V.val)
    (sourceRead : view.quiver.vertices.val[vertex.val]? = some source)
    (stop : Std.Usize) (stopBound : stop.val < inspections.val)
    (ended : Kripke.Slot MI view.model source stop .End)
    (openStop : Kripke.Open MI view.model source stop)
    (before observed : Array (Option Action) A) (iter : core.ops.range.Range Std.Usize)
    (ending : iter.end = inspections) (within : iter.start.val ≤ stop.val)
    (prefixValue : RowPrefix view vertex before observed iter.start.val) :
    ∃ after : Array (Option Action) A,
      kripke_quiver.ClosedView.admit_row_loop MI AE iter view.model view.quiver view.slots
        observed vertex inspections = ok (.Ok after) ∧ RowFilled view vertex before after := by
  have beforeBudget : iter.start.val < iter.end.val := by
    rw [ending]
    omega
  obtain ⟨⟨selected, next⟩, advanced, chosen, nextValue, nextEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec iter beforeBudget)
  subst selected
  have nextEnding : next.end = inspections := nextEnd.trans ending
  have sourceIndexed : Array.index_usize view.quiver.vertices vertex = ok source := by
    simp [Array.index_usize, sourceRead]
  by_cases beforeEnd : iter.start.val < stop.val
  · obtain ⟨reply, queried, notEnd⟩ := openStop iter.start beforeEnd
    have opened : Kripke.Open MI view.model source iter.start := by
      intro earlier beforeCurrent
      exact openStop earlier (by omega)
    have nextWithin : next.start.val ≤ stop.val := by omega
    cases reply with
    | End => exact False.elim (notEnd rfl)
    | Disabled =>
      have nextPrefix : RowPrefix view vertex before observed next.start.val := by
        apply row_prefix_skip view vertex iter.start next.start before observed prefixValue nextValue
        intro arrow incidence action slot incidenceRead actionRead slotRead sameSource sameSlot
        obtain ⟨foundSource, target, foundSlot, foundSourceRead, _, foundSlotRead, stepped, _⟩ :=
          cached_occurrence MI view inspections admitted arrow incidence action incidenceRead actionRead
        have sameLabel : foundSource = source := by
          rw [sameSource] at foundSourceRead
          exact Option.some.inj (foundSourceRead.symm.trans sourceRead)
        have sameFoundSlot : foundSlot = iter.start :=
          (Option.some.inj (foundSlotRead.symm.trans slotRead)).trans sameSlot
        have currentStep : Kripke.Slot MI view.model source iter.start (.Step action target) := by
          simpa only [sameLabel, sameFoundSlot] using stepped
        cases Kripke.Slot.unique MI view.model currentStep queried
      have step : kripke_quiver.ClosedView.admit_row_loop.body MI AE view.model view.quiver
          view.slots vertex inspections iter observed = ok (.cont (next, observed)) := by
        unfold kripke_quiver.ClosedView.admit_row_loop.body
        rw [advanced]
        simp only [bind_tc_ok, potentia.quiver.Quiv.labels]
        dsimp! only
        rw [sourceIndexed]
        simp only [bind_tc_ok]
        rw [queried]
        simp only [bind_tc_ok]
      obtain ⟨after, continued, filled⟩ := row_loop_complete MI AE view inspections admitted
        comparisons vertex source vertexBound sourceRead stop stopBound ended openStop
        before observed next nextEnding nextWithin nextPrefix
      refine ⟨after, ?_, filled⟩
      unfold kripke_quiver.ClosedView.admit_row_loop
      rw [loop.eq_1]
      dsimp! only
      rw [step]
      exact continued
    | Step action target =>
      obtain ⟨arrow, incidence, arrowBound, incidenceRead, incidenceSource, _, slotRead,
        targetRead, actionRead, unique⟩ :=
        admitted.coverage MI view inspections vertex source iter.start action target
          vertexBound sourceRead queried opened
      have matching : MatchesOccurrence view.quiver.arrows view.slots vertex iter.start arrow :=
        ⟨incidence, arrowBound, incidenceRead, incidenceSource, slotRead⟩
      have matched := matching_arrow_complete (V := V) MI AE view.quiver.arrows view.slots
        vertex iter.start arrow matching unique
      have targetAccepted := comparisons arrow incidence target incidenceRead targetRead
      have incidenceIndexed : Array.index_usize view.quiver.arrows arrow = ok incidence := by
        simp [Array.index_usize, incidenceRead]
      have targetIndexed : Array.index_usize view.quiver.vertices incidence.target = ok target := by
        simp [Array.index_usize, targetRead]
      have observedBound : arrow.val < observed.length := by
        simpa only [Array.length, observed.property] using arrowBound
      obtain ⟨⟨old, back⟩, mutableRead, oldValue, backValue⟩ := spec_imp_exists
        (Array.index_mut_usize_spec observed arrow observedBound)
      have restored : back old = observed := by
        rw [backValue, oldValue]
        exact Array.set_getElem_eq observed arrow observedBound
      obtain ⟨updated, updateRead, updatedValue⟩ := spec_imp_exists
        (Array.update_spec observed arrow (some action) observedBound)
      have nextPrefix : RowPrefix view vertex before updated next.start.val := by
        rw [updatedValue]
        exact row_prefix_set view vertex iter.start next.start arrow action before observed
          prefixValue nextValue matching unique actionRead
      have step : kripke_quiver.ClosedView.admit_row_loop.body MI AE view.model view.quiver
          view.slots vertex inspections iter observed = ok (.cont (next, updated)) := by
        unfold kripke_quiver.ClosedView.admit_row_loop.body
        rw [advanced]
        simp only [bind_tc_ok, potentia.quiver.Quiv.labels]
        dsimp! only
        rw [sourceIndexed]
        simp only [bind_tc_ok]
        rw [queried]
        simp only [bind_tc_ok, potentia.quiver.Quiv.incidences]
        rw [matched]
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        rw [incidenceIndexed]
        simp only [bind_tc_ok, potentia.quiver.Incidence.impl.target]
        rw [targetIndexed]
        simp only [bind_tc_ok]
        rw [targetAccepted]
        simp only [Bool.false_or, UScalar.lt_equiv, arrowBound, decide_true,
          massert, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
        rw [mutableRead]
        simp only [bind_tc_ok]
        dsimp! only
        rw [restored, updateRead]
        simp only [bind_tc_ok]
      obtain ⟨after, continued, filled⟩ := row_loop_complete MI AE view inspections admitted
        comparisons vertex source vertexBound sourceRead stop stopBound ended openStop
        before updated next nextEnding nextWithin nextPrefix
      refine ⟨after, ?_, filled⟩
      unfold kripke_quiver.ClosedView.admit_row_loop
      rw [loop.eq_1]
      dsimp! only
      rw [step]
      exact continued
  · have sameStop : iter.start = stop := UScalar.eq_of_val_eq (by omega)
    have queried : MI.successor view.model source iter.start = ok (.Ok .End) := by
      simpa only [Kripke.Slot, sameStop] using ended
    have step : kripke_quiver.ClosedView.admit_row_loop.body MI AE view.model view.quiver
        view.slots vertex inspections iter observed = ok (.done (.Ok observed)) := by
      unfold kripke_quiver.ClosedView.admit_row_loop.body
      rw [advanced]
      simp only [bind_tc_ok, potentia.quiver.Quiv.labels]
      dsimp! only
      rw [sourceIndexed]
      simp only [bind_tc_ok]
      rw [queried]
      simp only [bind_tc_ok]
    refine ⟨observed, ?_, row_prefix_full MI view inspections admitted vertex stop source
      before observed sourceRead ended (by simpa only [sameStop] using prefixValue)⟩
    unfold kripke_quiver.ClosedView.admit_row_loop
    rw [loop.eq_1]
    dsimp! only
    rw [step]
termination_by stop.val - iter.start.val
decreasing_by all_goals omega

/-- The generated row admission succeeds and fills exactly its own occurrences
from the supplied witness, with arbitrary incoming observations elsewhere. -/
theorem admit_row_complete (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (comparisons : AdmissionComparisons MI view)
    (observed : Array (Option Action) A) (vertex : Std.Usize) (source : S)
    (vertexBound : vertex.val < V.val)
    (sourceRead : view.quiver.vertices.val[vertex.val]? = some source) :
    ∃ after : Array (Option Action) A,
      kripke_quiver.ClosedView.admit_row MI AE view.model view.quiver view.slots
        observed vertex inspections = ok (.Ok after) ∧ RowFilled view vertex observed after := by
  obtain ⟨stop, stopBound, ended, opened⟩ := admitted.rows vertex source vertexBound sourceRead
  have initial : RowPrefix view vertex observed observed 0 := by
    intro arrow incidence action slot _ _ _
    simp only [Nat.not_lt_zero, and_false, if_false]
  simpa only [kripke_quiver.ClosedView.admit_row] using
    row_loop_complete MI AE view inspections admitted comparisons vertex source vertexBound
      sourceRead stop stopBound ended opened observed observed ⟨0#usize, inspections⟩ rfl
      (by simp) (by simpa using initial)

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.admit_row_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_row_complete
