import Intuit.Memory
import Intuit.Cnf.Spec
import MinervaOrder.IntuitionisticRUP

/-! Point writes preserve caller storage outside the active assignment region. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

abbrev Assignments := Slice (Option Bool)

def assignment (count : ℕ) (storage : Assignments) : CNF.Rup.Partial :=
  fun index => if index < count then storage.val.getD index none else none

def baseline (assumptions : Slice Bool) : CNF.Rup.Partial :=
  fun index => if assumptions.val.getD index false then some true else none

def Frame {α : Type} (fallback : α) (before after : Slice α) (count : ℕ) : Prop :=
  after.val.length = before.val.length ∧
    ∀ index, count ≤ index → after.val.getD index fallback = before.val.getD index fallback

theorem frame_refl {α : Type} (fallback : α) (storage : Slice α) (count : ℕ) :
    Frame fallback storage storage count := ⟨rfl, fun _ _ => rfl⟩

theorem frame_trans {α : Type} {fallback : α} {before middle after : Slice α} {count : ℕ}
    (first : Frame fallback before middle count) (second : Frame fallback middle after count) :
    Frame fallback before after count :=
  ⟨second.1.trans first.1, fun index bound => (second.2 index bound).trans (first.2 index bound)⟩

theorem point_value {α : Type} (fallback : α) (storage : Slice α) (index queried : ℕ)
    (value : α) (inside : index < storage.val.length) :
    (storage.setAtNat index value).val.getD queried fallback =
      if index = queried then value else storage.val.getD queried fallback := by
  simp only [Slice.setAtNat, List.getD, List.getElem?_set, inside, ite_true]
  split <;> simp_all

theorem frame_point {α : Type} (fallback : α) (storage : Slice α) (count index : ℕ)
    (value : α) (active : index < count) (capacity : count ≤ storage.val.length) :
    Frame fallback storage (storage.setAtNat index value) count := by
  refine ⟨by simp [Slice.setAtNat], ?_⟩
  intro queried outside
  rw [point_value fallback storage index queried value (by omega), if_neg (by omega)]

theorem assignment_point (count : ℕ) (storage : Assignments) (index : ℕ) (value : Option Bool)
    (active : index < count) (capacity : count ≤ storage.val.length) :
    assignment count (storage.setAtNat index value) =
      Function.update (assignment count storage) index value := by
  funext queried
  by_cases same : index = queried
  · subst queried
    simp only [assignment, active, ite_true, Function.update_self]
    rw [point_value none storage index index value (by omega), if_pos rfl]
  · rw [Function.update_of_ne (Ne.symm same)]
    unfold assignment
    split
    · rw [point_value none storage index queried value (by omega), if_neg same]
    · rfl

theorem baseline_true (assumptions : Slice Bool) (values : ℕ → Bool) :
    CNF.Rup.Compatible (baseline assumptions) values ↔
      ∀ index, assumptions.val.getD index false = true → values index = true := by
  constructor
  · intro agrees index known
    exact agrees index true (by unfold baseline; rw [known]; rfl)
  · intro agrees index value stored
    unfold baseline at stored
    split at stored
    · rename_i known
      cases Option.some.inj stored
      exact agrees index known
    · contradiction

end Intuit.Rup

/-- info: 'Intuit.Rup.frame_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.frame_refl

/-- info: 'Intuit.Rup.frame_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.frame_trans

/-- info: 'Intuit.Rup.point_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.point_value

/-- info: 'Intuit.Rup.frame_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.frame_point

/-- info: 'Intuit.Rup.assignment_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.assignment_point

/-- info: 'Intuit.Rup.baseline_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.baseline_true
