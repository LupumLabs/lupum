import Lupum.Order.MenuMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Complement pairing and multiplicity bounds

The binomial moments of the intersection with a test set determine the
combined coverage of a five-menu by rows and their complements. Testing
against eight-sets also bounds each individual row multiplicity.
-/

namespace Lupum.Order.Menu

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

private theorem inter_full_iff (Q B : Finset α) :
    (Q ∩ B).card = Q.card ↔ Q ⊆ B := by
  constructor
  · exact fun h => inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h.ge)
  · exact fun h => congrArg card (inter_eq_left.mpr h)

section Pairing

variable [Fintype α]

/-- Keep one copy of each seed and add one copy protecting its complement. -/
def paired (rows : ι → Finset α) : ι ⊕ ι → Finset α :=
  Sum.elim rows (fun i => (rows i)ᶜ)

theorem hits_paired (rows : ι → Finset α) (Q : Finset α) :
    hits (paired rows) Q = hits rows Q + hits (fun i => (rows i)ᶜ) Q := by
  rw [hits_eq_sum, Fintype.sum_sum_type, hits_eq_sum, hits_eq_sum]
  rfl

private theorem five_row (Q B : Finset α) (hQ : Q.card = 5) :
    (if Q ⊆ B then 1 else 0) + (if Q ⊆ Bᶜ then 1 else 0) +
      (Q ∩ B).card.choose 1 + (Q ∩ B).card.choose 3 =
      1 + (Q ∩ B).card.choose 2 + (Q ∩ B).card.choose 4 := by
  have zero : (Q ∩ B).card = 0 ↔ Q ⊆ Bᶜ := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, subset_compl_iff_disjoint_right]
  have top := inter_full_iff Q B
  rw [hQ] at top
  have bound : (Q ∩ B).card ≤ 5 := (card_le_card inter_subset_left).trans hQ.le
  simp only [← top, ← zero]
  generalize (Q ∩ B).card = j at bound ⊢
  have check : ∀ x : Fin 6, (if x.val = 5 then 1 else 0) + (if x.val = 0 then 1 else 0) +
      x.val.choose 1 + x.val.choose 3 = 1 + x.val.choose 2 + x.val.choose 4 := by decide
  exact check ⟨j, Nat.lt_succ_of_le bound⟩

/-- The two extreme intersection counts on a five-set have a determined
sum, even though the individual fifth moments may vary. -/
theorem paired_identity {rows : ι → Finset α} {a b c d : ℕ}
    (one : Uniform rows 1 a) (two : Uniform rows 2 b)
    (three : Uniform rows 3 c) (four : Uniform rows 4 d)
    (Q : Finset α) (hQ : Q.card = 5) :
    hits (paired rows) Q + 5 * a + 10 * c = Fintype.card ι + 10 * b + 5 * d := by
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => five_row Q (rows i) hQ)
  simp only [sum_add_distrib, one.intersections, two.intersections, three.intersections,
    four.intersections, ← hits_eq_sum, ← hits_paired, ← Fintype.card_eq_sum_ones, hQ] at eq
  exact eq

end Pairing

section Sixteen

variable {rows : ι → Finset (Fin 16)} {m : ℕ}

/-- A four-design gives a five-design on twice as many seeds. -/
theorem paired_five (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 (15 * m)) :
    (∀ i, (paired rows i).card = 8) ∧ Uniform (paired rows) 5 (10 * m) := by
  obtain ⟨r, e, size, one, two, three⟩ := four_parameters full h
  have : r = m := by omega
  subst r
  constructor
  · rintro (i | i)
    · exact full i
    · change (rows i)ᶜ.card = 8
      rw [card_compl, Fintype.card_fin, full]
  · intro Q hQ
    have eq := paired_identity one two three h Q hQ
    omega

end Sixteen

/-- Number of seed occurrences of one particular row. -/
def multiplicity (rows : ι → Finset α) (B : Finset α) : ℕ :=
  (univ.filter fun i => rows i = B).card

/-- Intersection distribution of the rows against an arbitrary test set. -/
def overlap (rows : ι → Finset α) (W : Finset α) (j : ℕ) : ℕ :=
  (univ.filter fun i => (W ∩ rows i).card = j).card

theorem overlap_top {rows : ι → Finset α} {k : ℕ} (full : ∀ i, (rows i).card = k)
    (W : Finset α) (hW : W.card = k) : overlap rows W k = multiplicity rows W := by
  unfold overlap multiplicity
  apply congrArg card
  refine filter_congr fun i _ => ?_
  rw [← hW, inter_full_iff]
  exact ⟨fun h => (eq_of_subset_of_card_le h ((full i).trans hW.symm).le).symm,
    fun h => h ▸ Subset.refl W⟩

section Bounds

variable {rows : ι → Finset (Fin 16)} {m : ℕ}

private theorem four_row : ∀ j : Fin 9,
      5 * (if j.val = 0 then 1 else 0) + (if j.val = 1 then 1 else 0) +
      (if j.val = 6 then 1 else 0) + 5 * (if j.val = 7 then 1 else 0) +
      15 * (if j.val = 8 then 1 else 0) + 4 * j.val.choose 1 + 2 * j.val.choose 3 =
      5 * 1 + 3 * j.val.choose 2 + j.val.choose 4 := by decide

private theorem fifth_row : ∀ j : Fin 9,
      (if j.val = 1 then 1 else 0) + 6 * (if j.val = 6 then 1 else 0) +
      35 * (if j.val = 7 then 1 else 0) + 120 * (if j.val = 8 then 1 else 0) +
      2 * j.val.choose 2 + 4 * j.val.choose 4 =
      j.val.choose 1 + 3 * j.val.choose 3 + 5 * j.val.choose 5 := by decide

/-- The fourth-degree intersection identity applies even to absent rows. -/
theorem four_overlap (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 (15 * m))
    (W : Finset (Fin 16)) (hW : W.card = 8) :
    5 * overlap rows W 0 + overlap rows W 1 + overlap rows W 6 +
    5 * overlap rows W 7 + 15 * multiplicity rows W = 36 * m := by
  obtain ⟨r, e, size, one, two, three⟩ := four_parameters full h
  have : r = m := by omega
  subst r
  have eq := sum_congr (s₁ := univ) rfl fun i _ =>
    four_row ⟨(W ∩ rows i).card, Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hW.le)⟩
  simp only [sum_add_distrib, ← mul_sum, one.intersections, two.intersections,
    three.intersections, h.intersections, ← Fintype.card_eq_sum_ones, hW, ← card_filter] at eq
  rw [← overlap_top full W hW]
  unfold overlap
  change _ + 4 * (8 * (195 * m)) + 2 * (56 * (39 * m)) =
    5 * Fintype.card ι + 3 * (28 * (91 * m)) + 70 * (15 * m) at eq
  omega

/-- The fifth-degree intersection identity uses the same test sets. -/
theorem five_overlap (full : ∀ i, (rows i).card = 8) (h : Uniform rows 5 (5 * m))
    (W : Finset (Fin 16)) (hW : W.card = 8) :
    overlap rows W 1 + 6 * overlap rows W 6 + 35 * overlap rows W 7 +
    120 * multiplicity rows W = 216 * m := by
  have four : Uniform rows 4 (15 * m) := by
    rw [show 15 * m = 3 * (5 * m) by omega]
    exact five_to_four full h
  obtain ⟨r, e, _, one, two, three⟩ := four_parameters full four
  have : r = m := by omega
  subst r
  have eq := sum_congr (s₁ := univ) rfl fun i _ =>
    fifth_row ⟨(W ∩ rows i).card, Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hW.le)⟩
  simp only [sum_add_distrib, ← mul_sum, one.intersections, two.intersections,
    three.intersections, four.intersections, h.intersections, hW, ← card_filter] at eq
  rw [← overlap_top full W hW]
  unfold overlap
  change _ + 2 * (28 * (91 * m)) + 4 * (70 * (15 * m)) =
    8 * (195 * m) + 3 * (56 * (39 * m)) + 5 * (56 * (5 * m)) at eq
  omega

/-- A four-design at 390 seeds may use a row at most twice. -/
theorem four_multiplicity (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 (15 * m))
    (W : Finset (Fin 16)) (hW : W.card = 8) : multiplicity rows W ≤ 12 * m / 5 := by
  have eq := four_overlap full h W hW
  omega

theorem five_multiplicity (full : ∀ i, (rows i).card = 8) (h : Uniform rows 5 (5 * m))
    (W : Finset (Fin 16)) (hW : W.card = 8) : multiplicity rows W ≤ 9 * m / 5 := by
  have eq := five_overlap full h W hW
  omega

/-- At the lower bound, simplicity follows from the five-menu equations. -/
theorem five_simple (full : ∀ i, (rows i).card = 8) (h : Uniform rows 5 5) :
    Function.Injective rows := by
  intro i j e
  have bound : multiplicity rows (rows j) ≤ 1 :=
    five_multiplicity (m := 1) full h _ (full j)
  exact card_le_one_iff.mp bound (mem_filter.mpr ⟨mem_univ i, e⟩)
    (mem_filter.mpr ⟨mem_univ j, rfl⟩)

end Bounds

/-- Grouping equal rows adds their seed counts. -/
theorem hits_by_multiplicity [Fintype α] (rows : ι → Finset α) (Q : Finset α) :
    hits rows Q = ∑ B ∈ (univ : Finset α).powerset,
      if Q ⊆ B then multiplicity rows B else 0 := by
  have sub (i : ι) (_ : i ∈ univ) : rows i ∈ (univ : Finset α).powerset :=
    mem_powerset.mpr (subset_univ _)
  rw [hits_eq_sum, ← sum_fiberwise_of_maps_to' sub (fun B => if Q ⊆ B then 1 else 0)]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : Q ⊆ B <;> simp [h, multiplicity]

theorem multiplicity_paired [Fintype α] (rows : ι → Finset α) (B : Finset α) :
    multiplicity (paired rows) B = multiplicity rows B + multiplicity rows Bᶜ := by
  unfold multiplicity
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)
  change (if (rows i)ᶜ = B then 1 else 0) = _
  simp only [compl_eq_comm, eq_comm (a := Bᶜ)]

section Averaging

variable {κ : Type*} [Fintype κ] {rows : ι → Finset (Fin 16)} {m : ℕ}

/-- An integral average with the complement has full rows, the same seed
population, and the optimal fifth moment. The hypothesis is per block. -/
theorem average_five (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 (15 * m))
    {avg : κ → Finset (Fin 16)}
    (halve : ∀ B, 2 * multiplicity avg B = multiplicity rows B + multiplicity rows Bᶜ) :
    (∀ i, (avg i).card = 8) ∧ Fintype.card κ = Fintype.card ι ∧ Uniform avg 5 (5 * m) := by
  obtain ⟨sizes, five⟩ := paired_five full h
  have scale (Q : Finset (Fin 16)) : 2 * hits avg Q = hits (paired rows) Q := by
    rw [hits_by_multiplicity, hits_by_multiplicity, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    by_cases sub : Q ⊆ B <;> simp [sub, halve, multiplicity_paired]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have pos : 0 < multiplicity avg (avg i) :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have pos' : 0 < multiplicity (paired rows) (avg i) := by
      rw [multiplicity_paired, ← halve]
      omega
    obtain ⟨j, hj⟩ := card_pos.mp pos'
    rw [← (mem_filter.mp hj).2, sizes]
  · have eq := scale ∅
    simp [hits] at eq
    omega
  · intro Q hQ
    have eq := scale Q
    rw [five Q hQ] at eq
    omega

/-- Exact complement symmetry lets the original four-design serve unchanged. -/
theorem invariant_five (full : ∀ i, (rows i).card = 8) (h : Uniform rows 4 (15 * m))
    (symm : ∀ B, multiplicity rows B = multiplicity rows Bᶜ) : Uniform rows 5 (5 * m) :=
  (average_five full h (avg := rows) fun B => by rw [← symm B, two_mul]).2.2

end Averaging

universe u

/-- Literal averaging is realizable by a finite seed schedule exactly when
every complementary pair has even total multiplicity. -/
theorem average_iff_even {β : Type u} [DecidableEq β] [Fintype β] (rows : ι → Finset β) :
    (∃ (κ : Type u) (_ : Fintype κ) (avg : κ → Finset β),
      ∀ B, 2 * multiplicity avg B = multiplicity rows B + multiplicity rows Bᶜ) ↔
      ∀ B, 2 ∣ multiplicity rows B + multiplicity rows Bᶜ := by
  constructor
  · rintro ⟨κ, _, avg, h⟩ B
    exact ⟨multiplicity avg B, (h B).symm⟩
  · intro even
    let w (B : Finset β) := (multiplicity rows B + multiplicity rows Bᶜ) / 2
    let κ := (B : Finset β) × Fin (w B)
    refine ⟨κ, inferInstance, Sigma.fst, fun B => ?_⟩
    have count : multiplicity (fun i : κ => i.1) B = w B := by
      unfold multiplicity
      rw [card_filter, Fintype.sum_sigma]
      rw [sum_eq_single B]
      · simp
      · intro C _ ne
        simp [ne]
      · simp
    rw [count]
    exact Nat.mul_div_cancel' (even B)

end Lupum.Order.Menu

/-- info: 'Lupum.Order.Menu.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.paired

/-- info: 'Lupum.Order.Menu.hits_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.hits_paired

/-- info: 'Lupum.Order.Menu.paired_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.paired_identity

/-- info: 'Lupum.Order.Menu.paired_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.paired_five

/-- info: 'Lupum.Order.Menu.multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.multiplicity

/-- info: 'Lupum.Order.Menu.overlap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.overlap

/-- info: 'Lupum.Order.Menu.overlap_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.overlap_top

/-- info: 'Lupum.Order.Menu.four_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.four_overlap

/-- info: 'Lupum.Order.Menu.five_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.five_overlap

/-- info: 'Lupum.Order.Menu.four_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.four_multiplicity

/-- info: 'Lupum.Order.Menu.five_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.five_multiplicity

/-- info: 'Lupum.Order.Menu.five_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.five_simple

/-- info: 'Lupum.Order.Menu.hits_by_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.hits_by_multiplicity

/-- info: 'Lupum.Order.Menu.multiplicity_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.multiplicity_paired

/-- info: 'Lupum.Order.Menu.average_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.average_five

/-- info: 'Lupum.Order.Menu.invariant_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.invariant_five

/-- info: 'Lupum.Order.Menu.average_iff_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.average_iff_even
