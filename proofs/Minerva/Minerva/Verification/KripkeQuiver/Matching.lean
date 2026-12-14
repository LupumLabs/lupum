import Kripke.Funs
import Minerva.Verification.KripkeQuiver.Basic

/-! Numeric source/slot matching identifies occurrence indices independently of
    equal state labels. These are partial-correctness laws of the generated matcher. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- A numeric source and callback slot identify an occurrence in this array. -/
def MatchesOccurrence (incidences : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (vertex slot arrow : Std.Usize) : Prop :=
  ∃ incidence, arrow.val < A.val ∧ incidences.val[arrow.val]? = some incidence ∧
    incidence.source = vertex ∧ slots.val[arrow.val]? = some slot

private abbrev MatchingIterator :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter potentia.quiver.Incidence)

private structure MatchingPrefix (incidences : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (vertex slot : Std.Usize)
    (iter : MatchingIterator) (selected : Option Std.Usize) : Prop where
  slice : iter.iter.slice = Array.to_slice incidences
  position : iter.count.val = iter.iter.i
  bound : iter.iter.i ≤ incidences.val.length
  examined : ∀ arrow, (MatchesOccurrence incidences slots vertex slot arrow ∧
    arrow.val < iter.iter.i) ↔ selected = some arrow

private def MatchingResult (incidences : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (vertex slot : Std.Usize)
    (result : core.result.Result Std.Usize (kripke_quiver.AdmissionError E)) : Prop :=
  match result with
  | .Ok arrow => MatchesOccurrence incidences slots vertex slot arrow ∧
      ∀ other, MatchesOccurrence incidences slots vertex slot other → other = arrow
  | .Err (.MissingOccurrence foundVertex foundSlot) =>
      foundVertex = vertex ∧ foundSlot = slot ∧
        ∀ arrow, ¬ MatchesOccurrence incidences slots vertex slot arrow
  | .Err (.RepeatedOccurrence foundVertex foundSlot) =>
      foundVertex = vertex ∧ foundSlot = slot ∧
        ∃ first second, MatchesOccurrence incidences slots vertex slot first ∧
          MatchesOccurrence incidences slots vertex slot second ∧ first ≠ second
  | .Err _ => False

private theorem array_read (slots : Array Std.Usize A) (arrow value : Std.Usize)
    (returned : Array.index_usize slots arrow = ok value) :
    slots.val[arrow.val]? = some value := by
  cases read : slots[arrow]? with
  | none => simp [Array.index_usize, read] at returned
  | some found =>
    have same : found = value := by simpa [Array.index_usize, read] using returned
    subst value
    rfl

private theorem enumerate_next (iter : MatchingIterator) (word : Slice potentia.quiver.Incidence)
    (slice : iter.iter.slice = word) (position : iter.count.val = iter.iter.i)
    (before : iter.iter.i < word.val.length) :
    ∃ count, count.val = iter.iter.i + 1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter potentia.quiver.Incidence) iter =
        ok (some (iter.count, word.val[iter.iter.i]),
          ⟨⟨word, iter.iter.i + 1⟩, count⟩) := by
  have bound := word.property
  obtain ⟨count, added, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := iter.count) (y := 1#usize) (by scalar_tac))
  refine ⟨count, by scalar_tac, ?_⟩
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, slice, before, added]

private theorem advance_without_match
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot current : Std.Usize) (position : Nat) (selected : Option Std.Usize)
    (index : current.val = position)
    (examined : ∀ arrow, (MatchesOccurrence incidences slots vertex slot arrow ∧
      arrow.val < position) ↔ selected = some arrow)
    (absent : ¬ MatchesOccurrence incidences slots vertex slot current) :
    ∀ arrow, (MatchesOccurrence incidences slots vertex slot arrow ∧
      arrow.val < position + 1) ↔ selected = some arrow := by
  intro arrow
  constructor
  · rintro ⟨matching, beforeNext⟩
    by_cases before : arrow.val < position
    · exact (examined arrow).mp ⟨matching, before⟩
    · have same : arrow = current := UScalar.eq_of_val_eq (by omega)
      exact False.elim (absent (same ▸ matching))
  · intro chosen
    have previous := (examined arrow).mpr chosen
    exact ⟨previous.1, by omega⟩

private theorem advance_first_match
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot current : Std.Usize) (position : Nat)
    (index : current.val = position)
    (examined : ∀ arrow, (MatchesOccurrence incidences slots vertex slot arrow ∧
      arrow.val < position) ↔ none = some arrow)
    (matching : MatchesOccurrence incidences slots vertex slot current) :
    ∀ arrow, (MatchesOccurrence incidences slots vertex slot arrow ∧
      arrow.val < position + 1) ↔ some current = some arrow := by
  intro arrow
  constructor
  · rintro ⟨matched, beforeNext⟩
    by_cases before : arrow.val < position
    · cases (examined arrow).mp ⟨matched, before⟩
    · have same : arrow = current := UScalar.eq_of_val_eq (by omega)
      exact congrArg some same.symm
  · intro chosen
    have same : current = arrow := Option.some.inj chosen
    subst arrow
    exact ⟨matching, by omega⟩

private theorem matching_body (incidences : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (vertex slot : Std.Usize)
    (iter : MatchingIterator) (selected : Option Std.Usize)
    (valid : MatchingPrefix incidences slots vertex slot iter selected) :
    Returns (kripke_quiver.ClosedView.matching_arrow_loop.body E slots vertex slot iter selected)
      (fun result => match result with
        | .cont (next, selected) => MatchingPrefix incidences slots vertex slot next selected
        | .done value => MatchingResult incidences slots vertex slot value) := by
  unfold kripke_quiver.ClosedView.matching_arrow_loop.body
  by_cases before : iter.iter.i < incidences.val.length
  · obtain ⟨count, countValue, next⟩ := enumerate_next iter (Array.to_slice incidences)
      valid.slice valid.position (by simpa [Array.to_slice] using before)
    rw [next]
    simp only [bind_tc_ok]
    dsimp! only
    simp only [potentia.quiver.Incidence.impl.source, bind_tc_ok]
    have currentRead : incidences.val[iter.count.val]? =
        some (incidences.val[iter.iter.i]) := by
      simp only [valid.position]
      exact List.getElem?_eq_getElem before
    have currentBound : iter.count.val < A.val := by
      have length := incidences.property
      have position := valid.position
      omega
    split
    · rename_i sourceEqual
      have source : (incidences.val[iter.iter.i]).source = vertex := by
        simpa only [Array.to_slice] using sourceEqual
      rw [returns_bind]
      intro storedSlot indexedSlot
      have slotRead := array_read slots iter.count storedSlot indexedSlot
      split
      · rename_i slotEqual
        have slotEq : storedSlot = slot := by scalar_tac
        have matching : MatchesOccurrence incidences slots vertex slot iter.count :=
          ⟨incidences.val[iter.iter.i], currentBound, currentRead, source, slotEq ▸ slotRead⟩
        cases selected with
        | none =>
          simp [core.option.Option.is_some]
          rw [returns_ok]
          refine ⟨rfl, countValue, by dsimp only; omega, ?_⟩
          exact advance_first_match incidences slots vertex slot iter.count iter.iter.i
            valid.position valid.examined matching
        | some first =>
          simp [core.option.Option.is_some]
          rw [returns_ok]
          have previous := (valid.examined first).mpr rfl
          refine ⟨rfl, rfl, first, iter.count, previous.1, matching, ?_⟩
          intro same
          have value := congrArg UScalar.val same
          have position := valid.position
          omega
      · rename_i slotDifferent
        rw [returns_ok]
        refine ⟨rfl, countValue, by dsimp only; omega, ?_⟩
        apply advance_without_match incidences slots vertex slot iter.count iter.iter.i
          selected valid.position valid.examined
        rintro ⟨incidence, _, read, _, matchingSlot⟩
        have same : storedSlot = slot := Option.some.inj (slotRead.symm.trans matchingSlot)
        subst storedSlot
        simp at slotDifferent
    · rename_i sourceDifferent
      rw [returns_ok]
      refine ⟨rfl, countValue, by dsimp only; omega, ?_⟩
      apply advance_without_match incidences slots vertex slot iter.count iter.iter.i
        selected valid.position valid.examined
      rintro ⟨incidence, _, read, matchingSource, _⟩
      have same : incidence = incidences.val[iter.iter.i] :=
        Option.some.inj (read.symm.trans currentRead)
      subst incidence
      have noSource : (incidences.val[iter.iter.i]).source ≠ vertex := by
        simpa only [Array.to_slice] using sourceDifferent
      exact noSource matchingSource
  · have exhausted : iter.iter.i = incidences.val.length := by have := valid.bound; omega
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, valid.slice, Slice.len_val,
      Array.to_slice, before, ↓reduceDIte, bind_tc_ok]
    dsimp! only
    cases selected with
    | none =>
      rw [returns_ok]
      refine ⟨rfl, rfl, ?_⟩
      intro arrow matching
      have within : arrow.val < iter.iter.i := by
        obtain ⟨_, bound, _⟩ := matching
        simpa only [exhausted, incidences.property] using bound
      cases (valid.examined arrow).mp ⟨matching, within⟩
    | some arrow =>
      rw [returns_ok]
      have chosen := (valid.examined arrow).mpr rfl
      refine ⟨chosen.1, ?_⟩
      intro other matching
      have within : other.val < iter.iter.i := by
        obtain ⟨_, bound, _⟩ := matching
        simpa only [exhausted, incidences.property] using bound
      exact (Option.some.inj ((valid.examined other).mp ⟨matching, within⟩)).symm

private theorem matching_loop (incidences : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (vertex slot : Std.Usize)
    (state : MatchingIterator × Option Std.Usize)
    (valid : MatchingPrefix incidences slots vertex slot state.1 state.2) :
    Returns (kripke_quiver.ClosedView.matching_arrow_loop E state.1 slots vertex slot state.2)
      (MatchingResult incidences slots vertex slot) := by
  unfold kripke_quiver.ClosedView.matching_arrow_loop
  apply returns_loop (inv := fun state =>
    MatchingPrefix incidences slots vertex slot state.1 state.2)
  · rintro ⟨iter, selected⟩ valid result returned
    have preserved := matching_body incidences slots vertex slot iter selected valid result returned
    cases result with
    | cont next => rcases next with ⟨iter, selected⟩; exact preserved
    | done value => exact preserved
  · exact valid

private theorem matching_result (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot : Std.Usize)
    (result : core.result.Result Std.Usize (kripke_quiver.AdmissionError E))
    (returned : kripke_quiver.ClosedView.matching_arrow V MI AE incidences slots vertex slot =
      ok result) : MatchingResult incidences slots vertex slot result := by
  unfold kripke_quiver.ClosedView.matching_arrow at returned
  simp only [lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok] at returned
  have valid : MatchingPrefix incidences slots vertex slot
      ⟨⟨Array.to_slice incidences, 0⟩, 0#usize⟩ none := by
    refine ⟨rfl, rfl, by simp, ?_⟩
    simp
  exact matching_loop incidences slots vertex slot
    (⟨⟨Array.to_slice incidences, 0⟩, 0#usize⟩, none) valid _ returned

/-- Successful generated matching identifies the unique numeric source/slot occurrence. -/
theorem matching_arrow_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot arrow : Std.Usize)
    (returned : kripke_quiver.ClosedView.matching_arrow V MI AE incidences slots vertex slot =
      ok (.Ok arrow)) : MatchesOccurrence incidences slots vertex slot arrow ∧
      ∀ other, MatchesOccurrence incidences slots vertex slot other → other = arrow :=
  matching_result MI AE incidences slots vertex slot (.Ok arrow) returned

/-- Missing-occurrence refusal excludes every numeric source/slot match. -/
theorem matching_arrow_missing (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot : Std.Usize)
    (returned : kripke_quiver.ClosedView.matching_arrow V MI AE incidences slots vertex slot =
      ok (.Err (.MissingOccurrence vertex slot))) :
    ∀ arrow, ¬ MatchesOccurrence incidences slots vertex slot arrow :=
  (matching_result MI AE incidences slots vertex slot _ returned).2.2

/-- Repeated-occurrence refusal exhibits two different matching array indices. -/
theorem matching_arrow_repeated (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (incidences : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (vertex slot : Std.Usize)
    (returned : kripke_quiver.ClosedView.matching_arrow V MI AE incidences slots vertex slot =
      ok (.Err (.RepeatedOccurrence vertex slot))) :
    ∃ first second, MatchesOccurrence incidences slots vertex slot first ∧
      MatchesOccurrence incidences slots vertex slot second ∧ first ≠ second :=
  (matching_result MI AE incidences slots vertex slot _ returned).2.2

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.matching_arrow_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.matching_arrow_success

/-- info: 'Minerva.Verification.KripkeQuiver.matching_arrow_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.matching_arrow_missing

/-- info: 'Minerva.Verification.KripkeQuiver.matching_arrow_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.matching_arrow_repeated
