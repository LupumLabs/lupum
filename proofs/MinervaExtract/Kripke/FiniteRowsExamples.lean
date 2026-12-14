import Kripke.FiniteRows

/-! Concrete callback bindings retain slot positions and collapse duplicate records by identity. -/

namespace Kripke.FiniteRowsExamples

open Aeneas Aeneas.Std Result minerva
open MinervaOrder.Intuitionistic

private def callback : kripke.Model Unit Unit Unit Unit where
  corecmpEqInst.partialEqInst.eq _ _ := ok true
  initial _ _ := ok (.Ok none)
  successor _ _ i := ok (.Ok (if i.val = 0 then .Disabled
    else if i.val < 3 then .Step () () else .End))

private def nodes : List (kripke.search.Node Unit Unit) := [⟨(), none⟩, ⟨(), none⟩]

private def exhausted : ReadRows callback () nodes where
  next _ := 3#usize
  read _ := by
    constructor
    · intro i hi
      have bound : i.val < 3 := by simpa using hi
      by_cases zero : i.val = 0
      · exact ⟨.Disabled, by simp [Slot, callback, zero], by simp⟩
      · exact ⟨.Step () (), by simp [Slot, callback, zero, bound], by simp⟩
    · intro _ _ _ target _
      cases target
      exact ⟨0, by decide, rfl⟩

private def frame : Finite.Frame 1 where
  access _ _ := true
  refl _ := rfl
  trans _ _ := rfl

private def presentation : Finite.Presentation frame where
  rows _ := ⟨[none, some 0, some 0], true⟩
  access_iff_reach w v := by
    fin_cases w
    fin_cases v
    exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩

private def world : Fin 1 ≃ Known nodes where
  toFun _ := ⟨(), 0, by decide, rfl⟩
  invFun _ := 0
  left_inv w := by fin_cases w; rfl
  right_inv _ := Subtype.ext (Subsingleton.elim _ _)

private def binding : FiniteRows exhausted presentation where
  world := world
  length _ := rfl
  slot w i hi := by
    have bound : i.val < 3 := by simpa [presentation] using hi
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with h | h | h <;> simp [FiniteSlot, presentation, h, Slot, callback]
  closed _ := by simp [presentation, ReadRows.closed, exhausted, Slot, callback]

theorem duplicate_records_have_one_indexed_world :
    nodes.length = 2 ∧ Nonempty (FiniteRows exhausted presentation) := ⟨rfl, ⟨binding⟩⟩

theorem bound_slots_match_the_actual_callback :
    (presentation.rows 0).slots = [none, some 0, some 0] ∧ presentation.closedCone 0 = true ∧
      Slot callback () () 0#usize .Disabled ∧ Slot callback () () 3#usize .End := by
  exact ⟨rfl, rfl, by simp [Slot, callback], by simp [Slot, callback]⟩

private def shifted : Finite.Presentation frame where
  rows _ := ⟨[some 0, none, some 0], true⟩
  access_iff_reach w v := by
    fin_cases w
    fin_cases v
    exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩

theorem changing_a_disabled_slot_is_rejected : ¬Nonempty (FiniteRows exhausted shifted) := by
  rintro ⟨bad⟩
  have slot := bad.slot 0 0#usize (by decide)
  simp [FiniteSlot, shifted, Slot, callback] at slot

private def pending : ReadRows callback () nodes where
  next _ := 0#usize
  read _ := ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩

private def premature : Finite.Presentation frame where
  rows _ := ⟨[], true⟩
  access_iff_reach w v := by
    fin_cases w
    fin_cases v
    exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩

theorem a_disabled_cursor_cannot_certify_closure : ¬Nonempty (FiniteRows pending premature) := by
  rintro ⟨bad⟩
  have closed := bad.closed 0 rfl
  simp [ReadRows.closed, pending, Slot, callback] at closed

private def unmarked : Finite.Presentation frame where
  rows _ := ⟨[none, some 0, some 0], false⟩
  access_iff_reach w v := by
    fin_cases w
    fin_cases v
    exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩

theorem an_uncertified_end_may_remain_pending :
    Nonempty (FiniteRows exhausted unmarked) ∧ unmarked.closedCone 0 = false ∧
      exhausted.closed (world 0) := by
  refine ⟨⟨⟨world, fun _ => rfl, fun w i hi => binding.slot w i hi, ?_⟩⟩, rfl, ?_⟩
  · intro _ closed
    cases closed
  · simp [ReadRows.closed, exhausted, Slot, callback]

end Kripke.FiniteRowsExamples

/-- info: 'Kripke.FiniteRowsExamples.duplicate_records_have_one_indexed_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRowsExamples.duplicate_records_have_one_indexed_world
/-- info: 'Kripke.FiniteRowsExamples.bound_slots_match_the_actual_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRowsExamples.bound_slots_match_the_actual_callback
/-- info: 'Kripke.FiniteRowsExamples.changing_a_disabled_slot_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRowsExamples.changing_a_disabled_slot_is_rejected
/-- info: 'Kripke.FiniteRowsExamples.a_disabled_cursor_cannot_certify_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRowsExamples.a_disabled_cursor_cannot_certify_closure
/-- info: 'Kripke.FiniteRowsExamples.an_uncertified_end_may_remain_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRowsExamples.an_uncertified_end_may_remain_pending
