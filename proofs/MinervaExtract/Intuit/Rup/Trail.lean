import Intuit.Rup.Buffer

/-! Only distinct nonbaseline cells enter the live rollback prefix. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def entry (trail : Slice Std.Usize) (index : ℕ) : ℕ :=
  (trail.val.getD index 0#usize).val

structure Trail (count : ℕ) (base : CNF.Rup.Partial) (used : ℕ)
    (storage : Assignments) (trail : Slice Std.Usize) : Prop where
  assignments : count ≤ storage.val.length
  capacity : count ≤ trail.val.length
  bounded : used ≤ count
  live : ∀ index, index < used → entry trail index < count ∧
    base (entry trail index) = none ∧ storage.val.getD (entry trail index) none ≠ none
  distinct : ∀ left right, left < used → right < used → entry trail left = entry trail right → left = right
  outside : ∀ index, index < count → (∀ position, position < used → entry trail position ≠ index) →
    storage.val.getD index none = base index

theorem trail_empty (count : ℕ) (base : CNF.Rup.Partial)
    (storage : Assignments) (trail : Slice Std.Usize)
    (assignments : count ≤ storage.val.length) (capacity : count ≤ trail.val.length)
    (initialized : ∀ index, index < count → storage.val.getD index none = base index) :
    Trail count base 0 storage trail := by
  refine ⟨assignments, capacity, Nat.zero_le _, ?_, ?_, ?_⟩
  · intro index impossible; omega
  · intro left right impossible; omega
  · exact fun index inside _ => initialized index inside

theorem trail_unset {count used : ℕ} {base : CNF.Rup.Partial}
    {storage : Assignments} {trail : Slice Std.Usize}
    (valid : Trail count base used storage trail) (index : ℕ) (active : index < count)
    (unset : storage.val.getD index none = none) :
    base index = none ∧ ∀ position, position < used → entry trail position ≠ index := by
  have absent : ∀ position, position < used → entry trail position ≠ index := by
    intro position inside same
    have assigned := (valid.live position inside).2.2
    rw [same, unset] at assigned
    contradiction
  exact ⟨(valid.outside index active absent).symm.trans unset, absent⟩

theorem trail_room {count used : ℕ} {base : CNF.Rup.Partial}
    {storage : Assignments} {trail : Slice Std.Usize}
    (valid : Trail count base used storage trail) (index : ℕ) (active : index < count)
    (unset : storage.val.getD index none = none) : used < count := by
  have absent := (trail_unset valid index active unset).2
  let positions : Fin used → Fin count := fun i => ⟨entry trail i.val, (valid.live i.val i.isLt).1⟩
  have injective : Function.Injective positions := by
    intro left right same
    apply Fin.ext
    exact valid.distinct left.val right.val left.isLt right.isLt (congrArg (fun value : Fin count => value.val) same)
  have notSurjective : ¬Function.Surjective positions := by
    intro onto
    obtain ⟨position, same⟩ := onto ⟨index, active⟩
    exact absent position.val position.isLt (congrArg (fun value : Fin count => value.val) same)
  have strict := Fintype.card_lt_of_injective_not_surjective positions injective notSurjective
  simpa using strict

theorem trail_push {count used : ℕ} {base : CNF.Rup.Partial}
    {storage : Assignments} {trail : Slice Std.Usize}
    (valid : Trail count base used storage trail) (index : Std.Usize) (value : Bool)
    (active : index.val < count) (unset : storage.val.getD index.val none = none) :
    Trail count base (used + 1) (storage.setAtNat index.val (some value)) (trail.setAtNat used index) := by
  have storageCapacity := valid.assignments
  have trailCapacity := valid.capacity
  have room := trail_room valid index.val active unset
  obtain ⟨baseUnset, absent⟩ := trail_unset valid index.val active unset
  have writtenEntry (position : ℕ) : entry (trail.setAtNat used index) position =
      if used = position then index.val else entry trail position := by
    unfold entry
    rw [point_value 0#usize trail used position index (by omega)]
    split <;> rfl
  have changed (queried : ℕ) := point_value none storage index.val queried (some value) (by omega)
  refine ⟨by simpa [Slice.setAtNat] using valid.assignments,
    by simpa [Slice.setAtNat] using valid.capacity, by omega, ?_, ?_, ?_⟩
  · intro position inside
    rw [writtenEntry]
    by_cases last : used = position
    · subst position
      simp only [ite_true]
      exact ⟨active, baseUnset, by rw [changed, if_pos rfl]; simp⟩
    · rw [if_neg last]
      have prior : position < used := by omega
      obtain ⟨bound, baseline, assigned⟩ := valid.live position prior
      exact ⟨bound, baseline, by rw [changed, if_neg (Ne.symm (absent position prior))]; exact assigned⟩
  · intro left right hl hr same
    rw [writtenEntry, writtenEntry] at same
    by_cases leftLast : used = left <;> by_cases rightLast : used = right
    · omega
    · rw [if_pos leftLast, if_neg rightLast] at same
      exact False.elim (absent right (by omega) same.symm)
    · rw [if_neg leftLast, if_pos rightLast] at same
      exact False.elim (absent left (by omega) same)
    · rw [if_neg leftLast, if_neg rightLast] at same
      exact valid.distinct left right (by omega) (by omega) same
  · intro queried inside absentNext
    have different : index.val ≠ queried := by
      simpa only [writtenEntry, ite_true] using absentNext used (by omega)
    rw [changed, if_neg different]
    apply valid.outside queried inside
    intro position prior
    simpa only [writtenEntry, if_neg (show used ≠ position from by omega)] using absentNext position (by omega)

theorem trail_pop {count used : ℕ} {base : CNF.Rup.Partial}
    {storage : Assignments} {trail : Slice Std.Usize}
    (valid : Trail count base (used + 1) storage trail) :
    Trail count base used (storage.setAtNat (entry trail used) none) trail := by
  have storageCapacity := valid.assignments
  obtain ⟨active, baseUnset, _⟩ := valid.live used (by omega)
  have changed (queried : ℕ) := point_value none storage (entry trail used) queried none (by omega)
  refine ⟨by simpa [Slice.setAtNat] using valid.assignments, valid.capacity, by have := valid.bounded; omega,
    ?_, ?_, ?_⟩
  · intro position inside
    obtain ⟨bound, baseline, assigned⟩ := valid.live position (by omega)
    have different : entry trail used ≠ entry trail position := by
      intro same
      have := valid.distinct used position (by omega) (by omega) same
      omega
    exact ⟨bound, baseline, by rw [changed, if_neg different]; exact assigned⟩
  · exact fun left right hl hr same => valid.distinct left right (by omega) (by omega) same
  · intro queried inside absent
    rw [changed]
    by_cases last : entry trail used = queried
    · rw [if_pos last]
      exact last ▸ baseUnset.symm
    · rw [if_neg last]
      apply valid.outside queried inside
      intro position prior
      by_cases earlier : position < used
      · exact absent position earlier
      · have equal : position = used := by omega
        exact equal ▸ last

end Intuit.Rup

/-- info: 'Intuit.Rup.trail_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.trail_empty

/-- info: 'Intuit.Rup.trail_unset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.trail_unset

/-- info: 'Intuit.Rup.trail_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.trail_room

/-- info: 'Intuit.Rup.trail_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.trail_push

/-- info: 'Intuit.Rup.trail_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.trail_pop
