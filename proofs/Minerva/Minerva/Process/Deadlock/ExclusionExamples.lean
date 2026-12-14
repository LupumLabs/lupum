import Minerva.Process.Deadlock.Exclusion

/-!
# Exclusion exhibits

Pins for `Deadlock.Exclusion`. Threads are `Fin 2`, and each takes three steps against the
other, so each counter runs from 0 to 3. A vector of step counts is written `![p, q]`; with
these words it is also the vector of counter values.

* `cross` excludes the value pairs (1, 2) and (2, 1). `cross_reach`, `cross_deadEnd`: the maze
  reaches (1, 1), and (1, 1) is a dead end. `cross_word_zero`, `cross_word_one`: the
  realization is `+A +B -A -B` beside `+B +A -B -A`, where `A = (0, 1, 1, 2)` is the lock of
  the pair (1, 2) and `B = (0, 1, 2, 1)` that of (2, 1). `cross_stuck`: the lock program
  reaches a stuck state (`Exclusion.stuck_iff_deadEnd`).
* `single` excludes the pair (1, 1) only. `single_le`: a reached vector stays in the box of
  the words. `single_free`: the maze reaches no dead end; no vector of the box is one.

All verdicts are decided by `decide` on the coarse semantics, except the box bound, which is
an induction on reachability. These are semantic witnesses, not claims about a Rust source
program.
-/

namespace Minerva.Process.Deadlock.ExclusionExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Exclusion

/-- Each thread steps three times against the other. -/
def steps3 : Fin 2 → List (Fin 2) := ![[1, 1, 1], [0, 0, 0]]

/-- Each word has three steps. -/
theorem length_steps3 (i : Fin 2) : (steps3 i).length = 3 := by
  fin_cases i <;> rfl

/-- Each thread steps three times against its partner. -/
theorem count_steps3 {i j : Fin 2} (h : i ≠ j) : (steps3 i).count j = 3 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

/-- The value pairs (1, 2) and (2, 1) exclude each other. -/
def cross : Maze (Fin 2) where
  steps := steps3
  bad i j p q := i ≠ j ∧ (p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1)
  decBad _ _ _ _ := inferInstance
  irrefl := by decide
  symm i j p q := by
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨Ne.symm h, by omega⟩
  zero_free i j q := by
    rintro ⟨-, h⟩
    omega
  last_free i j q := by
    rintro ⟨h, h'⟩
    rw [count_steps3 h] at h'
    omega

/-- The value pair (1, 1) is excluded. -/
def single : Maze (Fin 2) where
  steps := steps3
  bad i j p q := i ≠ j ∧ p = 1 ∧ q = 1
  decBad _ _ _ _ := inferInstance
  irrefl := by decide
  symm i j p q := by
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨Ne.symm h, by omega⟩
  zero_free i j q := by
    rintro ⟨-, h⟩
    omega
  last_free i j q := by
    rintro ⟨h, h'⟩
    rw [count_steps3 h] at h'
    omega

/-! ## Crossed pairs: a dead end -/

/-- The maze reaches (1, 1): thread `0` steps, then thread `1`. -/
theorem cross_reach : CReach cross ![1, 1] :=
  .tail (.single (by unfold CStep CEnabled; decide : CStep cross (fun _ => 0) ![1, 0]))
    (by unfold CStep CEnabled; decide : CStep cross ![1, 0] ![1, 1])

/-- (1, 1) is a dead end: each thread's next value is excluded against the other's. -/
theorem cross_deadEnd : DeadEnd cross ![1, 1] := by
  unfold DeadEnd CEnabled
  decide

/-- The word of thread `0`: `+A +B -A -B`. -/
theorem cross_word_zero :
    realize cross 0 = [.acquire (0, 1, 1, 2), .acquire (0, 1, 2, 1), .release (0, 1, 1, 2),
      .release (0, 1, 2, 1)] := by
  decide

/-- The word of thread `1`: `+B +A -B -A`. -/
theorem cross_word_one :
    realize cross 1 = [.acquire (0, 1, 2, 1), .acquire (0, 1, 1, 2), .release (0, 1, 2, 1),
      .release (0, 1, 1, 2)] := by
  decide

/-- The realized lock program reaches a stuck state. -/
theorem cross_stuck : system.closure (Stuck system Final) (root (realize cross)) :=
  (stuck_iff_deadEnd cross).mpr ⟨_, cross_reach, cross_deadEnd⟩

/-! ## One excluded pair: no dead end -/

/-- A reached vector stays inside the words. -/
theorem single_le {k : Fin 2 → ℕ} (hk : CReach single k) (i : Fin 2) : k i ≤ 3 := by
  induction hk with
  | refl => simp
  | tail _ hs ih =>
    obtain ⟨m, ⟨j, hj, -⟩, rfl⟩ := hs
    by_cases hmi : i = m
    · subst hmi
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      have hl : (single.steps i).length = 3 := length_steps3 i
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hmi]
      exact ih

/-- The maze reaches no dead end: no vector of the box is one. -/
theorem single_free : ¬∃ k, CReach single k ∧ DeadEnd single k := by
  rintro ⟨k, hk, hd⟩
  have hbox : ∀ a b : Fin 4, ¬DeadEnd single ![(a : ℕ), b] := by
    unfold DeadEnd CEnabled
    decide
  have hk' : k = ![k 0, k 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hk'] at hd
  exact hbox ⟨k 0, by have := single_le hk 0; omega⟩
    ⟨k 1, by have := single_le hk 1; omega⟩ hd

end Minerva.Process.Deadlock.ExclusionExamples

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.length_steps3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.length_steps3

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.count_steps3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.count_steps3

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.cross_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.cross_reach

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.cross_deadEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.cross_deadEnd

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.cross_word_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.cross_word_zero

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.cross_word_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.cross_word_one

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.cross_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.cross_stuck

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.single_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.single_le

/-- info: 'Minerva.Process.Deadlock.ExclusionExamples.single_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ExclusionExamples.single_free
