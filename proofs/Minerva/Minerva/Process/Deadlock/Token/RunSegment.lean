import Minerva.Process.Deadlock.RoundRobin

/-!
# Round-robin mazes: runs of single threads

## The question

`RoundRobin.box_reach` moves threads between round ends only. How does one move a thread to an
arbitrary position while the others stand, or several threads at once, by checking only the cells
of the steps taken?

## What the module owns

* `val_mono`: counters grow with the position.
* `lt_cases`, `le_cases`: a position `h * m + e` compared with `c * m + f`.
* `run_one`: one thread runs from its position to a later one while the others stand.
* `run_all`: every thread runs from `σ` to `σ'`, one after another in index order; the hypothesis
  quantifies over every position of the partner between its two ends.

## Non-claims

Nothing about cells; the hypotheses name the new value `h + 1` of the step at place `rank i j` of
round `h`.
-/

namespace Minerva.Process.Deadlock.Token.Run

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.RoundRobin

variable {m : ℕ}

/-- Counters grow with the position. -/
theorem val_mono {Θ : Type*} [LinearOrder Θ] (M : Maze Θ) (i j : Θ) {p p' : ℕ} (h : p ≤ p') :
    val M i j p ≤ val M i j p' :=
  (List.take_prefix_take_left h).count_le j

/-- A position below `c * m + f` is in an earlier round, or in round `c` before place `f`. -/
theorem lt_cases {d h e c f : ℕ} (hf : f ≤ d) (hlt : h * d + e < c * d + f) :
    h < c ∨ (h = c ∧ e < f) := by
  rcases Nat.lt_trichotomy h c with h1 | rfl | h1
  · exact Or.inl h1
  · exact Or.inr ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega

/-- A position at least `c * m + f` with place `e < m` is in a later round, or in round `c` from
place `f` on. -/
theorem le_cases {d h e c f : ℕ} (he : e < d) (hle : c * d + f ≤ h * d + e) :
    c < h ∨ (c = h ∧ f ≤ e) := by
  rcases Nat.lt_trichotomy c h with h1 | rfl | h1
  · exact Or.inl h1
  · exact Or.inr ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega

variable {M : Maze (Fin (m + 1))} {R : Fin (m + 1) → ℕ}

/-- One thread runs from its position to `p` while the others stand, if no step meets an
excluded cell. -/
private theorem run_one (hM : Robin M R) {σ : Fin (m + 1) → ℕ} {i : Fin (m + 1)} {p : ℕ}
    (hp : σ i ≤ p) (hR : p ≤ R i * m)
    (hok : ∀ j, j ≠ i → ∀ h, σ i ≤ h * m + rank i j → h * m + rank i j < p →
      ¬M.bad i j (h + 1) (val M j i (σ j))) :
    Relation.ReflTransGen (CStep M) σ (Function.update σ i p) := by
  induction p, hp using Nat.le_induction with
  | base => rw [Function.update_eq_self]
  | succ p hp ih =>
    refine (ih (by omega) fun j hj h h1 h2 => hok j hj h h1 (by omega)).tail ?_
    obtain ⟨h, e, hh, he, rfl⟩ : ∃ h e, h < R i ∧ e < m ∧ p = h * m + e := by
      rcases pos_cases (R := R) i (by omega : p ≤ R i * m) with h | h
      · omega
      · exact h
    have hji := nth_ne i he
    refine ⟨i, ⟨nth i e he, ?_, ?_⟩, ?_⟩
    · rw [Function.update_self]
      exact step_mid hM i hh he
    · rw [Function.update_self, Function.update_of_ne hji, val_mid hM hji hh he.le, rank_nth,
        if_neg (lt_irrefl e)]
      simpa only [Nat.add_zero] using
        hok _ hji h (by rw [rank_nth]; exact hp) (by rw [rank_nth]; omega)
    · rw [Function.update_self, Function.update_idem]

/-- Every thread runs from `σ` to `σ'`, in index order, if no step meets an excluded cell
against any position of the partner between its two ends. -/
theorem run_all (hM : Robin M R) {σ σ' : Fin (m + 1) → ℕ} (hle : ∀ i, σ i ≤ σ' i)
    (hR : ∀ i, σ' i ≤ R i * m)
    (hok : ∀ i j, j ≠ i → ∀ h, σ i ≤ h * m + rank i j → h * m + rank i j < σ' i →
      ∀ q, σ j ≤ q → q ≤ σ' j → ¬M.bad i j (h + 1) (val M j i q)) :
    Relation.ReflTransGen (CStep M) σ σ' := by
  let τ : ℕ → Fin (m + 1) → ℕ := fun c i => if i.val < c then σ' i else σ i
  have key : ∀ c, c ≤ m + 1 → Relation.ReflTransGen (CStep M) σ (τ c) := by
    intro c
    induction c with
    | zero =>
      intro _
      have e : τ 0 = σ := by funext i; simp [τ]
      rw [e]
    | succ c ih =>
      intro hc
      refine (ih (by omega)).trans ?_
      let ic : Fin (m + 1) := ⟨c, by omega⟩
      have hτ : τ c ic = σ ic := by simp [τ, ic]
      have e : τ (c + 1) = Function.update (τ c) ic (σ' ic) := by
        funext i
        by_cases hi : i = ic
        · subst hi
          simp [τ, ic]
        · rw [Function.update_of_ne hi]
          have : i.val ≠ c := fun h => hi (Fin.ext h)
          simp only [τ]
          by_cases h1 : i.val < c
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
      rw [e]
      refine run_one hM (by rw [hτ]; exact hle ic) (hR ic) ?_
      intro j hj h h1 h2
      rw [hτ] at h1
      refine hok ic j hj h h1 h2 _ ?_ ?_
      · simp only [τ]
        split_ifs
        · exact hle j
        · exact le_rfl
      · simp only [τ]
        split_ifs
        · exact le_rfl
        · exact hle j
  have e : τ (m + 1) = σ' := by
    funext i
    simp [τ, i.isLt]
  rw [← e]
  exact key _ le_rfl

end Minerva.Process.Deadlock.Token.Run

/-- info: 'Minerva.Process.Deadlock.Token.Run.val_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.val_mono

/-- info: 'Minerva.Process.Deadlock.Token.Run.lt_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.lt_cases

/-- info: 'Minerva.Process.Deadlock.Token.Run.le_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.le_cases

/-- info: 'Minerva.Process.Deadlock.Token.Run.run_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.Run.run_all
