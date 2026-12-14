import Lupum.Order.CheckpointSorting
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# A balanced checkpoint word

, H2. At budget `n + 3`, place `a` exceptions after the ordinary
site at level one and `c` before the ordinary site at level three.
Every pair from one to three is a root.
-/

namespace Lupum.Order.Checkpoint

namespace Balanced

private abbrev Site (n a c : ℕ) := Fin (a + c + n + 4 + 1)
private abbrev Index (n a c : ℕ) := (Fin (a + 1) × Fin (c + 1)) ⊕ Fin (n + 2)

variable {n a c : ℕ}

private def level (v : Site n a c) : ℕ :=
  if v.val = 0 then 0 else if v.val ≤ a + 1 then 1 else if v.val = a + 2 then 2
  else if v.val ≤ a + c + 3 then 3 else v.val - (a + c)

private def anchor (a c : ℕ) (k : Fin (n + 5)) : Site n a c :=
  ⟨if k.val ≤ 1 then k.val else if k.val = 2 then a + 2 else a + c + k.val,
    by split_ifs <;> omega⟩

private def ordinary (v : Site n a c) := v ∈ Set.range (anchor a c)

private theorem at_anchor (a c : ℕ) (k : Fin (n + 5)) : level (anchor a c k) = k.val := by
  simp only [level, anchor]
  split_ifs <;> first | contradiction | omega

private theorem exceptions (n a c : ℕ) :
    Nat.card {v : Site n a c // ¬ ordinary v} = a + c := by
  classical
  have inj : Function.Injective (anchor (n := n) a c) := by
    intro i j eq
    exact Fin.ext (by simpa only [at_anchor] using congrArg level eq)
  have count : Nat.card {v : Site n a c // ordinary v} = n + 5 :=
    (Nat.card_range_of_injective inj).trans (Nat.card_fin _)
  rw [Nat.card_eq_fintype_card] at count ⊢
  rw [Fintype.card_subtype_compl, count, Fintype.card_fin]
  omega

private theorem mono : Monotone (level (n := n) (a := a) (c := c)) := by
  intro i j ij
  change i.val ≤ j.val at ij
  unfold level
  split_ifs <;> omega

private theorem full (n a c : ℕ) : FullLevels (level (n := n) (a := a) (c := c)) (n + 3) where
  mono := mono
  start i := by
    rw [Fin.ext_iff]
    change level i = 0 ↔ i.val = 0
    unfold level
    split_ifs <;> simp_all
    omega
  finish i := by
    rw [Fin.ext_iff]
    change level i = n + 4 ↔ i.val = a + c + n + 4
    unfold level
    split_ifs <;> simp_all <;> omega
  full k _ hk := ⟨anchor a c ⟨k, by omega⟩, at_anchor ..⟩

/-- A two-level jump is minimal if neither endpoint can move inward
to the ordinary site on its own level. -/
private theorem jump {i j : Site n a c} (step : level j = level i + 2)
    (left : ∀ k : Fin (n + 5), k.val = level i → anchor a c k ≤ i)
    (right : ∀ k : Fin (n + 5), k.val = level j → j ≤ anchor a c k) :
    MinimalForbidden ordinary (gain level) i j := by
  refine ⟨lt_of_not_ge (fun ji => by have := mono ji; omega), by unfold gain; omega, ?_⟩
  intro u v _ cov bad
  have iu := mono (show i ≤ u from cov.1.elim Eq.le (fun h => h.1.le))
  have vj := mono (show v ≤ j from cov.2.elim Eq.ge (fun h => h.1.le))
  unfold gain at bad
  have same : level u = level i ∧ level v = level j := by omega
  constructor
  · rcases cov.1 with eq | ⟨lt, ⟨k, rfl⟩⟩
    · exact eq.symm
    exact le_antisymm (left k ((at_anchor ..).symm.trans same.1)) lt.le
  · rcases cov.2 with eq | ⟨lt, ⟨k, rfl⟩⟩
    · exact eq.symm
    exact le_antisymm lt.le (right k ((at_anchor ..).symm.trans same.2))

private def first (n c : ℕ) (x : Fin (a + 1)) : Site n a c := ⟨x.val + 1, by omega⟩
private def third (n a : ℕ) (y : Fin (c + 1)) : Site n a c := ⟨a + 3 + y.val, by omega⟩

private theorem at_first (n c : ℕ) (x : Fin (a + 1)) : level (first n c x) = 1 := by
  simp only [level, first]
  split_ifs <;> omega

private theorem at_third (n a : ℕ) (y : Fin (c + 1)) : level (third n a y) = 3 := by
  simp only [level, third]
  split_ifs <;> omega

/-- Skip level one among the baseline starts. -/
private def source (t : Fin (n + 2)) : Fin (n + 5) :=
  ⟨if t.val = 0 then 0 else t.val + 1, by split_ifs <;> omega⟩

private def target (t : Fin (n + 2)) : Fin (n + 5) :=
  ⟨(source t).val + 2, by simp only [source]; split_ifs <;> omega⟩

private def pair : Index n a c → Site n a c × Site n a c
  | .inl (x, y) => (first n c x, third n a y)
  | .inr t => (anchor a c (source t), anchor a c (target t))

private theorem root (z : Index n a c) :
    MinimalForbidden ordinary (gain level) (pair z).1 (pair z).2 := by
  rcases z with ⟨x, y⟩ | t
  · apply jump
    · simp [pair, at_first, at_third]
    · intro k hk
      simp only [pair, at_first] at hk
      simp [pair, Fin.le_def, anchor, hk, first]
    · intro k hk
      simp only [pair, at_third] at hk
      simp [pair, Fin.le_def, anchor, hk, third]
      omega
  · simp only [pair]
    apply jump
    · rw [at_anchor, at_anchor]
      rfl
    · intro k hk
      rw [at_anchor] at hk
      exact (congrArg (anchor a c) (Fin.ext hk)).le
    · intro k hk
      rw [at_anchor] at hk
      exact (congrArg (anchor a c) (Fin.ext hk)).ge

private theorem pair_injective : Function.Injective (pair (n := n) (a := a) (c := c)) := by
  intro u v eq
  have start := congrArg (fun p => level p.1) eq
  rcases u with ⟨x, y⟩ | i <;> rcases v with ⟨x', y'⟩ | j
  · simp only [pair, Prod.mk.injEq, first, third, Fin.ext_iff, Sum.inl.injEq] at eq ⊢
    omega
  all_goals
    simp only [pair, at_first, at_anchor, source, Sum.inr.injEq, Fin.ext_iff] at start ⊢
    split_ifs at start <;> omega

private theorem count (n a c : ℕ) :
    (a + 1) * (c + 1) + (n + 2) ≤
      Nat.card {e : Site n a c × Site n a c // MinimalForbidden ordinary (gain level) e.1 e.2} := by
  have bound := Nat.card_le_card_of_injective
    (fun z : Index n a c => (⟨pair z, root z⟩ :
      {e : Site n a c × Site n a c // MinimalForbidden ordinary (gain level) e.1 e.2}))
    (fun _ _ eq => pair_injective (congrArg Subtype.val eq))
  simpa only [Index, Nat.card_sum, Nat.card_prod, Nat.card_fin] using bound

private theorem size (n h a c : ℕ) (sum : a + c = h) (bal : c = a ∨ c = a + 1) :
    n + 3 + h + h ^ 2 / 4 = (a + 1) * (c + 1) + (n + 2) := by
  rw [← sum]
  rcases bal with rfl | rfl <;>
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] <;> omega

end Balanced

open Balanced in
/-- A full word with the balanced lower bound, including empty exception groups. -/
theorem balanced_word {b : ℕ} (hb : 3 ≤ b) (h : ℕ) :
    ∃ (n : ℕ) (O : Fin (n + 1) → Prop) (d : Fin (n + 1) → ℕ),
      O ⊥ ∧ O ⊤ ∧ Nat.card {v // ¬ O v} = h ∧ FullLevels d b ∧
      b + h + h ^ 2 / 4 ≤ Nat.card {e : Fin (n + 1) × Fin (n + 1) //
        MinimalForbidden O (gain d) e.1 e.2} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hb
  let a := h / 2
  let c := h - a
  have sum : a + c = h := by omega
  refine ⟨a + c + n + 4, ordinary, level, ?_, ?_, (exceptions n a c).trans sum,
    full n a c, (size n h a c sum (by omega)).le.trans (count n a c)⟩
  · exact ⟨0, rfl⟩
  · refine ⟨Fin.last _, Fin.ext ?_⟩
    change (anchor a c (Fin.last (n + 4))).val = a + c + n + 4
    simp only [anchor, Fin.val_last]
    split_ifs <;> omega

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.balanced_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.balanced_word
