import Lupum.Order.MenuComplement
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimum size of a change preserving menu counts

A nonzero change preserving all moments through order `t` must decrease
the multiplicities of at least `2 ^ t` distinct blocks. Splitting at a
point separating two affected blocks gives two nonzero changes of order
one less. The lower bound applies even after any relabeling of the seeds.
-/

namespace Lupum.Order.Menu

open Finset

variable {α ι : Type*}

private theorem exists_drop {s : Finset (Finset α)} {f g : Finset α → ℕ}
    (total : ∑ B ∈ s, f B = ∑ B ∈ s, g B) (diff : ∃ B ∈ s, f B ≠ g B) :
    ∃ B ∈ s, g B < f B := by
  by_contra! h
  obtain ⟨B, hB, ne⟩ := diff
  exact ne ((sum_eq_sum_iff_of_le h).mp total B hB)

variable [DecidableEq α]

/-- Lower bound on the number of distinct blocks losing weight in a trade.
Neither uniformity nor a common block size is needed if all moments agree. -/
theorem trade_support {s : Finset (Finset α)} {f g : Finset α → ℕ} {t : ℕ}
    (same : ∀ Q : Finset α, Q.card ≤ t →
      ∑ B ∈ s with Q ⊆ B, f B = ∑ B ∈ s with Q ⊆ B, g B)
    (diff : ∃ B ∈ s, f B ≠ g B) :
    2 ^ t ≤ (s.filter fun B => g B < f B).card := by
  induction t generalizing s
  all_goals
    have total : ∑ B ∈ s, f B = ∑ B ∈ s, g B := by simpa using same ∅ (by simp)
    obtain ⟨A, hA, drop⟩ := exists_drop total diff
  case zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, drop⟩⟩
  case succ t ih =>
    obtain ⟨B, hB, gain⟩ := exists_drop total.symm (by
      obtain ⟨W, hW, ne⟩ := diff
      exact ⟨W, hW, ne.symm⟩)
    have ne : A ≠ B := by rintro rfl; omega
    obtain ⟨x, hx⟩ := not_forall.mp (mt Finset.ext_iff.mpr ne)
    let p (C : Finset α) := x ∈ C
    have split : (∃ C ∈ s.filter p, f C ≠ g C) ∧
        (∃ C ∈ s.filter (fun C => ¬p C), f C ≠ g C) := by
      by_cases a : x ∈ A
      · have b : x ∉ B := fun b => hx (iff_of_true a b)
        exact ⟨⟨A, mem_filter.mpr ⟨hA, a⟩, drop.ne'⟩, ⟨B, mem_filter.mpr ⟨hB, b⟩, gain.ne⟩⟩
      · have b : x ∈ B := (not_iff.mp hx).mp a
        exact ⟨⟨B, mem_filter.mpr ⟨hB, b⟩, gain.ne⟩, ⟨A, mem_filter.mpr ⟨hA, a⟩, drop.ne'⟩⟩
    have inside (Q : Finset α) (hQ : Q.card ≤ t) :
        ∑ C ∈ s.filter p with Q ⊆ C, f C = ∑ C ∈ s.filter p with Q ⊆ C, g C := by
      simpa only [filter_filter, p, insert_subset_iff] using
        same (insert x Q) ((card_insert_le _ _).trans (Nat.succ_le_succ hQ))
    have outside (Q : Finset α) (hQ : Q.card ≤ t) :
        ∑ C ∈ s.filter (fun C => ¬p C) with Q ⊆ C, f C =
        ∑ C ∈ s.filter (fun C => ¬p C) with Q ⊆ C, g C := by
      have eq := same Q (Nat.le_succ_of_le hQ)
      rw [← sum_filter_add_sum_filter_not _ p, ← sum_filter_add_sum_filter_not _ p g,
        filter_comm _ p, filter_comm _ (fun C => ¬p C), inside Q hQ] at eq
      exact Nat.add_left_cancel eq
    rw [pow_succ, Nat.mul_two, ← card_filter_add_card_filter_not p, filter_comm _ p,
      filter_comm _ (fun C => ¬p C)]
    exact Nat.add_le_add (ih inside split.1) (ih outside split.2)

variable [Fintype ι] {x y : ι → Finset α} {t : ℕ}

/-- Every block with strictly decreased multiplicity loses a seed that
originally selected that block. -/
theorem drops_le_edits (s : Finset (Finset α)) (x y : ι → Finset α) :
    (s.filter fun B => multiplicity y B < multiplicity x B).card ≤
      (univ.filter fun i => x i ≠ y i).card := by
  let changed := univ.filter fun i => x i ≠ y i
  have sub : (s.filter fun B => multiplicity y B < multiplicity x B) ⊆ changed.image x := by
    intro B hB
    by_contra absent
    apply (mem_filter.mp hB).2.not_ge
    apply card_le_card
    intro i hi
    have eq := (mem_filter.mp hi).2
    have same : x i = y i := by
      by_contra ne
      exact absent (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ne⟩, eq⟩)
    exact mem_filter.mpr ⟨mem_univ _, same.symm.trans eq⟩
  exact (card_le_card sub).trans card_image_le

variable [Fintype α]

/-- Even an arbitrary matching of old and new seeds requires this many
changed rows when the multisets differ and all lower moments agree. -/
theorem trade_edits (same : ∀ Q : Finset α, Q.card ≤ t → hits x Q = hits y Q)
    (diff : ∃ B, multiplicity x B ≠ multiplicity y B) :
    2 ^ t ≤ (univ.filter fun i => x i ≠ y i).card := by
  apply le_trans _ (drops_le_edits (univ : Finset α).powerset x y)
  apply trade_support
  · intro Q hQ
    rw [sum_filter, sum_filter, ← hits_by_multiplicity, ← hits_by_multiplicity]
    exact same Q hQ
  · obtain ⟨B, ne⟩ := diff
    exact ⟨B, mem_powerset.mpr (subset_univ B), ne⟩

/-- Uniform designs at fixed parameters agree through order `t`. -/
theorem uniform_edits {k n : ℕ} (le : t ≤ k)
    (fullx : ∀ i, (x i).card = k) (fully : ∀ i, (y i).card = k)
    (hx : Uniform x t n) (hy : Uniform y t n)
    (diff : ∃ B, multiplicity x B ≠ multiplicity y B) :
    2 ^ t ≤ (univ.filter fun i => x i ≠ y i).card := by
  refine trade_edits (t := t) (fun Q hQ => ?_) diff
  exact Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (Nat.sub_le_sub_right le Q.card))
    ((hx.project fullx Q hQ).symm.trans (hy.project fully Q hQ))

/-- Changing the row multiset of an exact four-choice schedule while
retaining the guarantee requires editing at least sixteen seed entries. -/
theorem four_edits {x y : ι → Finset (Fin 16)} {n : ℕ}
    (fullx : ∀ i, (x i).card = 8) (fully : ∀ i, (y i).card = 8)
    (hx : Uniform x 4 n) (hy : Uniform y 4 n)
    (diff : ∃ B, multiplicity x B ≠ multiplicity y B) :
    16 ≤ (univ.filter fun i => x i ≠ y i).card :=
  uniform_edits (by decide) fullx fully hx hy diff

end Lupum.Order.Menu

/-- info: 'Lupum.Order.Menu.trade_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.trade_support

/-- info: 'Lupum.Order.Menu.drops_le_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.drops_le_edits

/-- info: 'Lupum.Order.Menu.trade_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.trade_edits

/-- info: 'Lupum.Order.Menu.uniform_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.uniform_edits

/-- info: 'Lupum.Order.Menu.four_edits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Menu.four_edits
