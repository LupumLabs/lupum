import Lupum.Order.MenuMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A menu is fixed before a seed is drawn

Only the choice within the menu can depend on the seed. All counts are over
seed occurrences. Cross multiplication keeps fractional targets exact.
-/

namespace Lupum.Order.Menu

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι] (rows : ι → Finset α)

/-- Every seed-dependent choice succeeds with probability at least 1 / d
under the uniform distribution on a nonempty seed type. -/
def Guarantees (t d : ℕ) : Prop :=
  ∀ Q : Finset α, Q.card = t → ∀ pick : ι → ↥Q,
    Fintype.card ι ≤ d * (univ.filter fun i => (pick i).val ∈ rows i).card

theorem guarantees_iff {t d : ℕ} (positive : 0 < t) :
    Guarantees rows t d ↔ ∀ Q : Finset α, Q.card = t → Fintype.card ι ≤ d * hits rows Q := by
  constructor
  · intro h Q size
    have select (i : ι) : ∃ x : ↥Q, x.val ∈ rows i → Q ⊆ rows i := by
      by_cases sub : Q ⊆ rows i
      · obtain ⟨x,hx⟩ := card_pos.mp (positive.trans_eq size.symm)
        exact ⟨⟨x,hx⟩, fun _ => sub⟩
      obtain ⟨x,hx,miss⟩ := not_subset.mp sub
      exact ⟨⟨x,hx⟩, fun hit => (miss hit).elim⟩
    choose pick hp using select
    exact (h Q size pick).trans (Nat.mul_le_mul_left _ (card_le_card
      (fun {i} hi => mem_filter.mpr ⟨mem_univ _, hp i (mem_filter.mp hi).2⟩)))
  · intro h Q size pick
    exact (h Q size).trans (Nat.mul_le_mul_left _ (card_le_card
      (fun {i} hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 (pick i).property⟩)))

variable [Fintype α] {rows} {t k d : ℕ}

/-- At the counting bound there is no slack in either the row sizes or the
menu counts. The strict step rules out the zero-strength case. -/
theorem sharp_iff (cap : ∀ i, (rows i).card ≤ k)
    (positive : 0 < t) (den : 0 < d)
    (strict : (k - 1).choose t < k.choose t)
    (rate : (Fintype.card α).choose t = d * k.choose t) :
    Guarantees rows t d ↔ (∀ i, (rows i).card = k) ∧
      ∀ Q : Finset α, Q.card = t → d * hits rows Q = Fintype.card ι := by
  rw [guarantees_iff rows positive]
  refine ⟨fun h => ?_, fun h Q size => (h.2 Q size).ge⟩
  let menus := (univ : Finset α).powersetCard t
  have low : ∀ Q ∈ menus, Fintype.card ι ≤ d * hits rows Q :=
    fun Q mem => h Q (mem_powersetCard.mp mem).2
  have high : ∀ i ∈ univ, (rows i).card.choose t ≤ k.choose t :=
    fun i _ => Nat.choose_le_choose t (cap i)
  have count : ∑ Q ∈ menus, d * hits rows Q = d * ∑ i, (rows i).card.choose t := by
    rw [← Finset.mul_sum, ← menu_incidence]
    simp
  have eq : ∑ _Q ∈ menus, Fintype.card ι = d * ∑ _i : ι, k.choose t := by
    simp only [menus, sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, card_univ, rate]
    ac_rfl
  have upper := Nat.mul_le_mul_left d (sum_le_sum high)
  rw [← count, ← eq] at upper
  have tight := le_antisymm (sum_le_sum low) upper
  constructor
  · rw [count, eq] at tight
    have e := (sum_eq_sum_iff_of_le high).mp (Nat.eq_of_mul_eq_mul_left den tight.symm)
    intro i
    by_contra ne
    have lt := lt_of_le_of_ne (cap i) ne
    have le := Nat.choose_le_choose t (show (rows i).card ≤ k - 1 by omega)
    exact (lt_of_le_of_lt le strict).ne (e i (mem_univ _))
  · intro Q size
    exact ((sum_eq_sum_iff_of_le low).mp tight Q
      (mem_powersetCard.mpr ⟨subset_univ Q, size⟩)).symm

/-- The exact adaptive target forces the arithmetic seed divisor even
when the input contract only gives an upper bound on each row. -/
theorem four_iff {rows : ι → Finset (Fin 16)} (cap : ∀ i, (rows i).card ≤ 8) :
    Guarantees rows 4 26 ↔ (∀ i, (rows i).card = 8) ∧
      ∃ m, Fintype.card ι = 390 * m ∧ Uniform rows 4 (15 * m) := by
  rw [sharp_iff cap (by decide) (by decide) (by decide) (by decide)]
  constructor
  · rintro ⟨full, exactCount⟩
    have balance : Uniform rows 4 (Fintype.card ι / 26) := by
      intro Q size
      have := exactCount Q size
      omega
    obtain ⟨m, index, seeds, _⟩ := four_parameters full balance
    exact ⟨full, m, seeds, index ▸ balance⟩
  · rintro ⟨full, m, seeds, h⟩
    exact ⟨full, fun Q size => by rw [h Q size, seeds]; omega⟩

/-- Achieving the five-choice rate also achieves the four-choice rate
with the very same rows and seed multiplicities. -/
theorem five_iff {rows : ι → Finset (Fin 16)} (cap : ∀ i, (rows i).card ≤ 8) :
    Guarantees rows 5 78 ↔ (∀ i, (rows i).card = 8) ∧
      ∃ m, Fintype.card ι = 390 * m ∧ Uniform rows 5 (5 * m) := by
  rw [sharp_iff cap (by decide) (by decide) (by decide) (by decide)]
  constructor
  · rintro ⟨full, counts⟩
    have h : Uniform rows 5 (Fintype.card ι / 78) := by
      intro Q size
      have := counts Q size
      omega
    obtain ⟨m, _, seeds, _⟩ := four_parameters full (five_to_four full h)
    exact ⟨full, m, seeds, by rwa [show 5 * m = Fintype.card ι / 78 by omega]⟩
  · rintro ⟨full, m, seeds, h⟩
    exact ⟨full, fun Q size => by rw [h Q size, seeds]; omega⟩

theorem five_implies_four {rows : ι → Finset (Fin 16)} (cap : ∀ i, (rows i).card ≤ 8)
    (h : Guarantees rows 5 78) : Guarantees rows 4 26 := by
  obtain ⟨full, m, seeds, counts⟩ := (five_iff cap).mp h
  refine (four_iff cap).mpr ⟨full, m, seeds, ?_⟩
  simpa only [← Nat.mul_assoc, show 3 * 5 = 15 by decide] using five_to_four full counts

/-- Even an arbitrary deterministic decoding of a fixed number of uniform
bits is a schedule indexed by a power of two. -/
theorem fixed_bits_fail {rows : ι → Finset (Fin 16)} (cap : ∀ i, (rows i).card ≤ 8)
    {bits : ℕ} (size : Fintype.card ι = 2 ^ bits) : ¬ Guarantees rows 4 26 := by
  intro h
  obtain ⟨_, m, count, _⟩ := (four_iff cap).mp h
  have divides : 3 ∣ 2 ^ bits := ⟨130 * m, by omega⟩
  have coprime := Nat.Coprime.pow_right bits (show Nat.Coprime 3 2 by decide)
  exact absurd (coprime.eq_one_of_dvd divides) (by decide)

end Lupum.Order.Menu

/-- info: 'Lupum.Order.Menu.Guarantees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.Guarantees

/-- info: 'Lupum.Order.Menu.guarantees_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.guarantees_iff

/-- info: 'Lupum.Order.Menu.sharp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.sharp_iff

/-- info: 'Lupum.Order.Menu.four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.four_iff

/-- info: 'Lupum.Order.Menu.five_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.five_iff

/-- info: 'Lupum.Order.Menu.five_implies_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.five_implies_four

/-- info: 'Lupum.Order.Menu.fixed_bits_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.fixed_bits_fail
