import Lupum.Order.CheckpointCritical
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Missing levels of a checkpoint potential

, H2. A missing level cuts the graph into two possibly interleaved
classes. Only forward pairs from low to high are forbidden. The last
ordinary low site and the first ordinary high site delimit all roots.
-/

namespace Lupum.Order.Checkpoint

open Finset
open scoped Classical

variable {α : Type} [LinearOrder α] {O : α → Prop} {G : α → α → Prop}
  {d : α → ℕ} {b k h : ℕ} {i j l r : α}

section
variable [BoundedOrder α]

/-- The cut accepts every forward pair except low to high, including
high to low when the exceptional sites interleave. -/
theorem MaximalRefusal.gap_forbidden (m : MaximalRefusal O G ⊥ ⊤ b)
    (start : d ⊥ = 0) (finish : d ⊤ = b + 1) (compat : Compatible G d)
    (mono : ∀ ⦃i j⦄, i ≤ j → O i ∨ O j → d i ≤ d j)
    (pos : 1 ≤ k) (cap : k ≤ b) (miss : ∀ v, d v ≠ k) (lt : i < j) :
    ¬ G i j ↔ d i < k ∧ k < d j := by
  let H (u v : α) := ¬ (d u < k ∧ k < d v)
  have legal : Legal O H := by
    intro s t u v _ cov edge jump
    apply edge
    constructor
    · rcases cov.1 with rfl | ⟨us, os⟩
      · exact jump.1
      exact (mono us.le (.inr os)).trans_lt jump.1
    · rcases cov.2 with rfl | ⟨tv, ot⟩
      · exact jump.2
      exact jump.2.trans_le (mono tv.le (.inl ot))
  have sub : ∀ u v, u < v → G u v → H u v := by
    rintro u v uv edge ⟨low, high⟩
    have := compat uv edge
    omega
  have stays {u v : α} {n : ℕ} (p : Path H u v n) : d u < k → d v < k := by
    induction p with
    | nil => exact id
    | @cons u w v n _ edge _ ih =>
      intro low
      exact ih (lt_of_le_of_ne (le_of_not_gt fun high => edge ⟨low, high⟩) (miss w))
  have refuses : Refuses H ⊥ ⊤ b := by
    intro n _ path
    have := stays path (by omega)
    omega
  exact ⟨fun no => by_contra fun edge => no (m.maximal H legal refuses sub i j lt edge),
    fun jump edge => sub i j lt edge jump⟩

/-- Roots are precisely the increasing low-to-high pairs in one closed
interval whose interior has no ordinary sites. -/
theorem MaximalRefusal.gap_roots [Finite α] (m : MaximalRefusal O G ⊥ ⊤ b)
    (bot : O ⊥) (top : O ⊤)
    (start : d ⊥ = 0) (finish : d ⊤ = b + 1) (compat : Compatible G d)
    (mono : ∀ ⦃i j⦄, i ≤ j → O i ∨ O j → d i ≤ d j)
    (pos : 1 ≤ k) (cap : k ≤ b) (miss : ∀ v, d v ≠ k) :
    ∃ l r, O l ∧ O r ∧ d l < k ∧ k < d r ∧ l < r ∧
      (∀ v, l < v → v < r → ¬ O v) ∧
      ∀ i j, MinimalForbidden O G i j ↔ l ≤ i ∧ i < j ∧ j ≤ r ∧ d i < k ∧ k < d j := by
  have cut {i j : α} (lt : i < j) :=
    m.gap_forbidden start finish compat mono pos cap miss lt
  obtain ⟨l, ⟨ol, low⟩, last⟩ :=
    (Set.toFinite {v | O v ∧ d v < k}).exists_maximal ⟨⊥, bot, by omega⟩
  obtain ⟨r, ⟨orr, high⟩, first⟩ :=
    (Set.toFinite {v | O v ∧ k < d v}).exists_minimal ⟨⊤, top, by omega⟩
  have after {v} (hv : k < d v) : l < v := by
    apply lt_of_not_ge
    intro vl
    exact hv.not_ge ((mono vl (.inr ol)).trans low.le)
  have before {v} (hv : d v < k) : v < r := by
    apply lt_of_not_ge
    intro rv
    exact hv.not_ge (high.le.trans (mono rv (.inl orr)))
  have empty (v) (lv : l < v) (vr : v < r) : ¬ O v := by
    intro ov
    rcases lt_or_gt_of_ne (miss v) with lo | hi
    · exact lv.not_ge (last ⟨ov, lo⟩ lv.le)
    · exact vr.not_ge (first ⟨ov, hi⟩ vr.le)
  refine ⟨l, r, ol, orr, low, high, after high, empty, ?_⟩
  intro i j
  constructor
  · intro root
    obtain ⟨lo, hi⟩ := (cut root.lt).mp root.forbidden
    refine ⟨le_of_not_gt ?_, root.lt, le_of_not_gt ?_, lo, hi⟩
    · intro il
      exact il.ne' (root.minimal (after hi) ⟨.inr ⟨il, ol⟩, .inl rfl⟩
        ((cut (after hi)).mpr ⟨low, hi⟩)).1
    · intro rj
      exact rj.ne (root.minimal (before lo) ⟨.inl rfl, .inr ⟨rj, orr⟩⟩
        ((cut (before lo)).mpr ⟨lo, high⟩)).2
  · rintro ⟨li, ij, jr, lo, hi⟩
    refine ⟨ij, (cut ij).mpr ⟨lo, hi⟩, ?_⟩
    intro s t st cov _
    have ls := li.trans (cov.1.elim le_of_eq fun h => h.1.le)
    have tr := (cov.2.elim ge_of_eq fun h => h.1.le).trans jr
    constructor
    · rcases cov.1 with eq | ⟨is, os⟩
      · exact eq.symm
      exact absurd os (empty s (li.trans_lt is) (st.trans_le tr))
    · rcases cov.2 with eq | ⟨tj, ot⟩
      · exact eq.symm
      exact absurd ot (empty t (ls.trans_lt st) (tj.trans_le jr))

end

/-- The boundary sites contribute one root together and one per interior
low or high site. Count the remaining pairs in their original order. -/
theorem gap_count [Fintype α] (low : d l < k) (high : k < d r) (lr : l < r)
    (roots : ∀ i j, MinimalForbidden O G i j ↔ l ≤ i ∧ i < j ∧ j ≤ r ∧ d i < k ∧ k < d j) :
    let L := univ.filter fun i => l < i ∧ i < r ∧ d i < k
    let H := univ.filter fun j => l < j ∧ j < r ∧ k < d j
    Nat.card {e : α × α // MinimalForbidden O G e.1 e.2} =
      1 + L.card + H.card + ((L ×ˢ H).filter fun e => e.1 < e.2).card := by
  intro L H
  have pairs : (univ.filter fun e : α × α => MinimalForbidden O G e.1 e.2) =
      ((insert l L ×ˢ insert r H).filter fun e => e.1 < e.2) := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_univ, true_and, roots, mem_product, mem_insert, L, H]
    constructor
    · rintro ⟨li, ij, jr, lo, hi⟩
      exact ⟨⟨li.eq_or_lt.imp Eq.symm (fun lt => ⟨lt, ij.trans_le jr, lo⟩),
        jr.eq_or_lt.imp_right (fun lt => ⟨li.trans_lt ij, lt, hi⟩)⟩, ij⟩
    · rintro ⟨⟨left, right⟩, ij⟩
      have a : l ≤ i ∧ d i < k := left.elim (fun eq => eq.symm ▸ ⟨le_rfl, low⟩)
        (fun h => ⟨h.1.le, h.2.2⟩)
      have c : j ≤ r ∧ k < d j := right.elim (fun eq => eq.symm ▸ ⟨le_rfl, high⟩)
        (fun h => ⟨h.2.1.le, h.2.2⟩)
      exact ⟨a.1, ij, c.1, a.2, c.2⟩
  -- Adding the boundary sites leaves every reversed pair unchanged.
  have back : ((insert l L ×ˢ insert r H).filter fun e => ¬ e.1 < e.2) =
      ((L ×ˢ H).filter fun e => ¬ e.1 < e.2) := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_product, mem_insert]
    constructor
    · rintro ⟨⟨rfl | hi, rfl | hj⟩, rev⟩
      · exact absurd lr rev
      · exact absurd (mem_filter.mp hj).2.1 rev
      · exact absurd (mem_filter.mp hi).2.2.1 rev
      · exact ⟨⟨hi, hj⟩, rev⟩
    · exact fun h => ⟨⟨.inr h.1.1, .inr h.1.2⟩, h.2⟩
  have all := card_filter_add_card_filter_not (s := insert l L ×ˢ insert r H)
    (fun e => e.1 < e.2)
  have inside := card_filter_add_card_filter_not (s := L ×ˢ H) (fun e => e.1 < e.2)
  rw [back, card_product, card_insert_of_notMem (by simp [L]),
    card_insert_of_notMem (by simp [H]), Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at all
  rw [card_product] at inside
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, pairs]
  omega

/-- A missing interior level costs at most one ordinary root, one mixed
root per exception and the balanced product of the exception counts. -/
theorem MaximalRefusal.gap_bound [Finite α] [BoundedOrder α] (m : MaximalRefusal O G ⊥ ⊤ b)
    (bot : O ⊥) (top : O ⊤) (exceptions : Nat.card {v // ¬ O v} ≤ h)
    (start : d ⊥ = 0) (finish : d ⊤ = b + 1) (compat : Compatible G d)
    (mono : ∀ ⦃i j⦄, i ≤ j → O i ∨ O j → d i ≤ d j)
    (pos : 1 ≤ k) (cap : k ≤ b) (miss : ∀ v, d v ≠ k) :
    Nat.card {e : α × α // MinimalForbidden O G e.1 e.2} ≤ h + 1 + h ^ 2 / 4 := by
  letI := Fintype.ofFinite α
  obtain ⟨l, r, _, _, low, high, lr, empty, roots⟩ :=
    m.gap_roots bot top start finish compat mono pos cap miss
  let L := univ.filter fun i => l < i ∧ i < r ∧ d i < k
  let H := univ.filter fun j => l < j ∧ j < r ∧ k < d j
  have budget : L.card + H.card ≤ h := by
    have disj : Disjoint L H := disjoint_left.mpr fun i hi hj =>
      (mem_filter.mp hi).2.2.2.not_gt (mem_filter.mp hj).2.2.2
    rw [← card_union_of_disjoint disj]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at exceptions
    apply le_trans _ exceptions
    apply card_le_card
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hv with hv | hv <;>
      exact empty v (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2.1
  have pairs := card_filter_le (L ×ˢ H) (fun e => e.1 < e.2)
  rw [card_product] at pairs
  have product := (four_mul_le_sq_add L.card H.card).trans (Nat.pow_le_pow_left budget 2)
  rw [mul_assoc] at product
  rw [gap_count low high lr roots]
  change 1 + L.card + H.card + ((L ×ˢ H).filter fun e => e.1 < e.2).card ≤ _
  omega

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.gap_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.gap_forbidden

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.gap_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.gap_roots

/-- info: 'Lupum.Order.Checkpoint.gap_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.gap_count

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.gap_bound
