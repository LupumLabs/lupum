import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! Positive finite acquisition costs and the largest affordable critical sum.
Critical sums identify equal subset costs; raw budgets remain arbitrary naturals. -/

namespace Minerva.Intuit.WeightedObserver

variable {Atom : Type*}

structure Cost (Atom : Type*) where
  weight : Atom → Nat
  positive : ∀ a, 0 < weight a

namespace Cost

variable [DecidableEq Atom] (w : Cost Atom)

def sum (S : Finset Atom) : Nat := ∑ a ∈ S, w.weight a

omit [DecidableEq Atom] in
@[simp] theorem sum_empty : w.sum ∅ = 0 := by simp [sum]

theorem sum_insert {S : Finset Atom} {a : Atom} (missing : a ∉ S) :
    w.sum (insert a S) = w.weight a + w.sum S := by
  exact Finset.sum_insert missing

omit [DecidableEq Atom] in
theorem sum_mono {S T : Finset Atom} (nested : S ⊆ T) : w.sum S ≤ w.sum T :=
  Finset.sum_mono_set w.weight nested

theorem sum_union {S T : Finset Atom} (disjoint : Disjoint S T) :
    w.sum (S ∪ T) = w.sum S + w.sum T :=
  Finset.sum_union disjoint

theorem sum_sdiff_add {S T U : Finset Atom} (first : S ⊆ T) (second : T ⊆ U) :
    w.sum (U \ S) = w.sum (T \ S) + w.sum (U \ T) := by
  have disjoint : Disjoint (T \ S) (U \ T) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
  have joined : (T \ S) ∪ (U \ T) = U \ S := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨ht, hs⟩ | ⟨hu, ht⟩)
      · exact ⟨second ht, hs⟩
      · exact ⟨hu, fun hs => ht (first hs)⟩
    · intro h
      by_cases ht : a ∈ T
      · exact Or.inl ⟨ht, h.2⟩
      · exact Or.inr ⟨h.1, ht⟩
  rw [← joined]
  exact w.sum_union disjoint

variable [Fintype Atom]

def critical (S : Finset Atom) : Finset Nat :=
  ((Finset.univ \ S).powerset).image w.sum

theorem mem_critical_iff {S : Finset Atom} {t : Nat} :
    t ∈ w.critical S ↔ ∃ A : Finset Atom, A ⊆ Finset.univ \ S ∧ w.sum A = t := by
  simp only [critical, Finset.mem_image, Finset.mem_powerset]

@[simp] theorem zero_mem_critical (S : Finset Atom) : 0 ∈ w.critical S := by
  exact (w.mem_critical_iff).mpr ⟨∅, Finset.empty_subset _, w.sum_empty⟩

def floor (S : Finset Atom) (k : Nat) : Nat :=
  ((w.critical S).filter (· ≤ k)).max' ⟨0, by simp⟩

theorem floor_mem (S : Finset Atom) (k : Nat) : w.floor S k ∈ w.critical S := by
  have membership : w.floor S k ∈ (w.critical S).filter (· ≤ k) := Finset.max'_mem _ _
  exact (Finset.mem_filter.mp membership).1

theorem floor_le (S : Finset Atom) (k : Nat) : w.floor S k ≤ k := by
  have membership : w.floor S k ∈ (w.critical S).filter (· ≤ k) := Finset.max'_mem _ _
  exact (Finset.mem_filter.mp membership).2

theorem floor_critical_iff {S : Finset Atom} {t k : Nat} (critical : t ∈ w.critical S) :
    t ≤ w.floor S k ↔ t ≤ k := by
  constructor
  · intro h
    exact h.trans (w.floor_le S k)
  · intro h
    exact Finset.le_max' _ t (Finset.mem_filter.mpr ⟨critical, h⟩)

theorem floor_eq_of_mem {S : Finset Atom} {t : Nat} (critical : t ∈ w.critical S) :
    w.floor S t = t := by
  exact le_antisymm (w.floor_le S t) ((w.floor_critical_iff critical).mpr le_rfl)

@[simp] theorem floor_zero (S : Finset Atom) : w.floor S 0 = 0 := by
  exact Nat.eq_zero_of_le_zero (w.floor_le S 0)

theorem critical_le {S : Finset Atom} {t : Nat} (critical : t ∈ w.critical S) :
    t ≤ w.sum (Finset.univ \ S) := by
  obtain ⟨A, hA, rfl⟩ := (w.mem_critical_iff).mp critical
  exact w.sum_mono hA

theorem translate_mem {S T : Finset Atom} {t : Nat} (nested : S ⊆ T)
    (critical : t ∈ w.critical T) : w.sum (T \ S) + t ∈ w.critical S := by
  obtain ⟨A, hA, rfl⟩ := (w.mem_critical_iff).mp critical
  have disjoint : Disjoint (T \ S) A := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp (hA hb)).2 (Finset.mem_sdiff.mp ha).1
  apply (w.mem_critical_iff).mpr
  refine ⟨(T \ S) ∪ A, ?_, w.sum_union disjoint⟩
  intro a ha
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · exact (Finset.mem_sdiff.mp ha).2
  · exact fun hs => (Finset.mem_sdiff.mp (hA ha)).2 (nested hs)

end Cost
end Minerva.Intuit.WeightedObserver

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.sum_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.sum_empty

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.sum_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.sum_insert

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.sum_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.sum_mono

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.sum_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.sum_union

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.sum_sdiff_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.sum_sdiff_add

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.mem_critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.mem_critical_iff

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.zero_mem_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.zero_mem_critical

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.floor_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_mem

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.floor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_le

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.floor_critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_critical_iff

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.floor_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_eq_of_mem

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.floor_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.floor_zero

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.critical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.critical_le

/-- info: 'Minerva.Intuit.WeightedObserver.Cost.translate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Cost.translate_mem
