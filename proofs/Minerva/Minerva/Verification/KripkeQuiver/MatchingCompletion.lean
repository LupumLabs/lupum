import Minerva.Verification.KripkeQuiver.Matching

/-! A unique numeric source/slot occurrence completes the actual generated
finite matching scan. No model callback or equality law is needed. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private abbrev IncidenceIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter potentia.quiver.Incidence)

private theorem matching_loop_complete {E : Type} {A : Std.Usize}
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot selected : Std.Usize)
    (matching : MatchesOccurrence incidences slots vertex slot selected)
    (unique : ∀ other, MatchesOccurrence incidences slots vertex slot other → other = selected) :
    ∀ (remaining : Nat) (position : Std.Usize),
      position.val + remaining = incidences.val.length →
      kripke_quiver.ClosedView.matching_arrow_loop E
        (⟨⟨Array.to_slice incidences, position.val⟩, position⟩ : IncidenceIter)
        slots vertex slot (if selected.val < position.val then some selected else none) =
          ok (.Ok selected) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position suffix
      have exhausted : position.val = incidences.val.length := by omega
      have selectedBefore : selected.val < position.val := by
        obtain ⟨_, bound, _⟩ := matching
        have := incidences.property
        omega
      simp only [if_pos selectedBefore]
      unfold kripke_quiver.ClosedView.matching_arrow_loop
      rw [loop.eq_1]
      simp [kripke_quiver.ClosedView.matching_arrow_loop.body,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Array.to_slice, exhausted]
  | succ remaining ih =>
      intro position suffix
      have before : position.val < incidences.val.length := by omega
      have beforeCapacity : position.val < A.val := by simpa only [incidences.property] using before
      obtain ⟨nextPosition, added, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by
          have := (Array.to_slice incidences).property
          scalar_tac))
      change nextPosition.val = position.val + 1 at nextValue
      have nextIter :
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter potentia.quiver.Incidence)
            (⟨⟨Array.to_slice incidences, position.val⟩, position⟩ : IncidenceIter) =
              ok (some (position, incidences.val[position.val]),
                (⟨⟨Array.to_slice incidences, nextPosition.val⟩, nextPosition⟩ : IncidenceIter)) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, Array.to_slice, beforeCapacity, added, nextValue]
      have currentRead := List.getElem?_eq_getElem before
      have slotBound : position.val < slots.val.length := by
        have := incidences.property
        have := slots.property
        omega
      have slotRead := List.getElem?_eq_getElem slotBound
      have indexedSlot : Array.index_usize slots position = ok slots.val[position.val] := by
        simp [Array.index_usize, slotRead]
      have currentMatch :
          (incidences.val[position.val].source = vertex ∧ slots.val[position.val] = slot) ↔
            position = selected := by
        constructor
        · rintro ⟨sourceEq, slotEq⟩
          apply unique position
          refine ⟨incidences.val[position.val], ?_, currentRead, sourceEq, ?_⟩
          · have := incidences.property
            omega
          · simpa only [slotEq] using slotRead
        · intro same
          subst selected
          obtain ⟨incidence, _, read, sourceEq, selectedSlot⟩ := matching
          have sameIncidence : incidence = incidences.val[position.val] :=
            Option.some.inj (read.symm.trans currentRead)
          have sameSlot : slots.val[position.val] = slot :=
            Option.some.inj (slotRead.symm.trans selectedSlot)
          exact ⟨sameIncidence ▸ sourceEq, sameSlot⟩
      have executed :
          kripke_quiver.ClosedView.matching_arrow_loop.body E slots vertex slot
            (⟨⟨Array.to_slice incidences, position.val⟩, position⟩ : IncidenceIter)
            (if selected.val < position.val then some selected else none) =
              ok (.cont
                ((⟨⟨Array.to_slice incidences, nextPosition.val⟩, nextPosition⟩ : IncidenceIter),
                  if selected.val < nextPosition.val then some selected else none)) := by
        unfold kripke_quiver.ClosedView.matching_arrow_loop.body
        rw [nextIter]
        by_cases same : position = selected
        · obtain ⟨sourceEq, slotEq⟩ := currentMatch.mpr same
          have previous : ¬ selected.val < position.val := by simp [same]
          have nextSelected : selected.val < nextPosition.val := by
            have := congrArg UScalar.val same
            omega
          simpa [potentia.quiver.Incidence.impl.source, sourceEq, indexedSlot, slotEq,
            previous, nextSelected, core.option.Option.is_some] using same
        · have differentValues : position.val ≠ selected.val := by
            intro equal
            exact same (UScalar.eq_of_val_eq equal)
          have unchanged : (selected.val < nextPosition.val) ↔ (selected.val < position.val) := by
            omega
          by_cases sourceEq : incidences.val[position.val].source = vertex
          · have slotDifferent : slots.val[position.val] ≠ slot := by
              intro slotEq
              exact same (currentMatch.mp ⟨sourceEq, slotEq⟩)
            simp [potentia.quiver.Incidence.impl.source, sourceEq, indexedSlot,
              slotDifferent, unchanged]
          · simp [potentia.quiver.Incidence.impl.source, sourceEq, unchanged]
      have returned := ih nextPosition (by omega)
      unfold kripke_quiver.ClosedView.matching_arrow_loop at returned ⊢
      rw [loop.eq_1]
      dsimp! only
      rw [executed]
      exact returned

/-- One unique numeric occurrence gives an actual generated normal return,
independently of state labels, model callbacks or action equality. -/
theorem matching_arrow_complete {M S Action E : Type} {V A : Std.Usize}
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot selected : Std.Usize)
    (matching : MatchesOccurrence incidences slots vertex slot selected)
    (unique : ∀ other, MatchesOccurrence incidences slots vertex slot other → other = selected) :
    kripke_quiver.ClosedView.matching_arrow V MI AE incidences slots vertex slot =
      ok (.Ok selected) := by
  have returned := matching_loop_complete (E := E) incidences slots vertex slot selected matching unique
    incidences.val.length 0#usize (by simp)
  simpa [kripke_quiver.ClosedView.matching_arrow, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using returned

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.matching_arrow_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.matching_arrow_complete
