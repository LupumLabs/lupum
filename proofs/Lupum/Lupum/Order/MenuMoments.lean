import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Menu counts under uniform seeds

Each seed contributes a single row, so equal rows keep their multiplicities.
Projecting a constant menu count onto smaller sets forces the arithmetic
denominator in the sixteen-point, eight-per-row problem.
-/

namespace Lupum.Order.Menu

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Count seed occurrences whose rows contain the entire menu. -/
def hits (rows : ι → Finset α) (Q : Finset α) : ℕ :=
  (univ.filter fun i => Q ⊆ rows i).card

/-- Every menu of the specified size occurs equally often. -/
def Uniform (rows : ι → Finset α) (t n : ℕ) : Prop :=
  ∀ Q : Finset α, Q.card = t → hits rows Q = n

theorem hits_eq_sum (rows : ι → Finset α) (Q : Finset α) :
    hits rows Q = ∑ i, if Q ⊆ rows i then 1 else 0 :=
  card_filter _ _

variable {rows : ι → Finset α} {t n k : ℕ}

/-- Double-count extensions of a fixed subset to a menu in a row.
No division is needed, even when the requested menu exceeds the row size. -/
theorem Uniform.project [Fintype α] (h : Uniform rows t n)
    (full : ∀ i, (rows i).card = k) (Q : Finset α) (le : Q.card ≤ t) :
    (Fintype.card α - Q.card).choose (t - Q.card) * n =
      hits rows Q * (k - Q.card).choose (t - Q.card) := by
  let menus := ((univ : Finset α).powersetCard t).filter (Q ⊆ ·)
  have left : (∑ T ∈ menus, hits rows T) = menus.card * n :=
    sum_const_nat fun T hT => h T (mem_powersetCard.mp (mem_filter.mp hT).1).2
  have count : menus.card = (Fintype.card α - Q.card).choose (t - Q.card) := by
    simpa only [card_univ] using
      card_filter_powersetCard_subset Q univ t (subset_univ _) le
  rw [← count, ← left]
  simp_rw [hits_eq_sum]
  rw [sum_comm, ← card_filter]
  rw [← sum_const_nat (s := univ.filter fun i => Q ⊆ rows i)
    (f := fun _ => (k - Q.card).choose (t - Q.card)) (fun _ _ => rfl), sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  by_cases sub : Q ⊆ rows i
  · have eq : menus.filter (· ⊆ rows i) = ((rows i).powersetCard t).filter (Q ⊆ ·) := by
      ext T
      simp only [menus, mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨c,a⟩,b⟩, fun ⟨⟨c,a⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩
    rw [if_pos sub, eq, card_filter_powersetCard_subset _ _ _ sub le, full]
  · have eq : menus.filter (· ⊆ rows i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      exact sub ((mem_filter.mp (mem_filter.mp hT).1).2.trans (mem_filter.mp hT).2)
    rw [if_neg sub, eq, card_empty]

/-- The total seed count is constrained by uniform coverage alone. -/
theorem Uniform.total [Fintype α] (h : Uniform rows t n)
    (full : ∀ i, (rows i).card = k) :
    (Fintype.card α).choose t * n = Fintype.card ι * k.choose t := by
  simpa [hits] using h.project full ∅ (by simp)

/-- Count submenus of a fixed test set first by menu, then by seed. -/
theorem menu_incidence (rows : ι → Finset α) (t : ℕ) (T : Finset α) :
    (∑ i, ((T ∩ rows i).card).choose t) = ∑ Q ∈ T.powersetCard t, hits rows Q := by
  simp_rw [hits_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have eq : (T.powersetCard t).filter (· ⊆ rows i) = (T ∩ rows i).powersetCard t := by
    ext Q
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩
  rw [← card_filter, eq, card_powersetCard]

/-- A uniform schedule fixes every intersection moment up to its strength. -/
theorem Uniform.intersections (h : Uniform rows t n) (T : Finset α) :
    (∑ i, ((T ∩ rows i).card).choose t) = T.card.choose t * n := by
  have count : (∑ Q ∈ T.powersetCard t, hits rows Q) = (T.powersetCard t).card * n :=
    sum_const_nat fun Q hQ => h Q (mem_powersetCard.mp hQ).2
  rw [card_powersetCard] at count
  rw [menu_incidence, count]

section Sixteen

variable {rows : ι → Finset (Fin 16)}

/-- The fifth moment forces the fourth without increasing the seed count. -/
theorem five_to_four (full : ∀ i, (rows i).card = 8) (h : Uniform rows 5 n) :
    Uniform rows 4 (3 * n) := by
  intro Q hQ
  have eq := h.project full Q (by omega)
  rw [Fintype.card_fin, hQ] at eq
  change 12 * n = hits rows Q * 4 at eq
  omega

/-- The pair equation forces the fourth index to be a multiple of fifteen.
All remaining indices and the total population then follow. -/
theorem four_parameters (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 n) :
    ∃ m : ℕ, n = 15 * m ∧ Fintype.card ι = 390 * m ∧
      Uniform rows 1 (195 * m) ∧ Uniform rows 2 (91 * m) ∧ Uniform rows 3 (39 * m) := by
  have pair (Q : Finset (Fin 16)) (hQ : Q.card = 2) : 91 * n = hits rows Q * 15 := by
    have eq := h.project full Q (by omega)
    rw [Fintype.card_fin, hQ] at eq
    exact eq
  have witness := pair {0, 1} (by decide)
  have div : 15 ∣ n := by omega
  obtain ⟨m, rfl⟩ := div
  refine ⟨m, rfl, ?_, ?_, ?_, ?_⟩
  · have eq := h.total full
    rw [Fintype.card_fin] at eq
    change 1820 * (15 * m) = Fintype.card ι * 70 at eq
    omega
  · intro Q hQ
    have eq := h.project full Q (by omega)
    rw [Fintype.card_fin, hQ] at eq
    change 455 * (15 * m) = hits rows Q * 35 at eq
    omega
  · intro Q hQ
    have eq := pair Q hQ
    omega
  · intro Q hQ
    have eq := h.project full Q (by omega)
    rw [Fintype.card_fin, hQ] at eq
    change 13 * (15 * m) = hits rows Q * 5 at eq
    omega

/-- The arithmetic obstruction for arbitrary uniform seed populations. -/
theorem four_dvd (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 n) :
    390 ∣ Fintype.card ι := by
  obtain ⟨m, _, size, _⟩ := four_parameters full h
  exact ⟨m, size⟩

end Sixteen

end Lupum.Order.Menu

/-- info: 'Lupum.Order.Menu.hits_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.hits_eq_sum

/-- info: 'Lupum.Order.Menu.Uniform.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.Uniform.project

/-- info: 'Lupum.Order.Menu.Uniform.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.Uniform.total

/-- info: 'Lupum.Order.Menu.menu_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.menu_incidence

/-- info: 'Lupum.Order.Menu.Uniform.intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.Uniform.intersections

/-- info: 'Lupum.Order.Menu.five_to_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.five_to_four

/-- info: 'Lupum.Order.Menu.four_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.four_parameters

/-- info: 'Lupum.Order.Menu.four_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.four_dvd

/-- info: 'Lupum.Order.Menu.hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.hits

/-- info: 'Lupum.Order.Menu.Uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.Uniform
