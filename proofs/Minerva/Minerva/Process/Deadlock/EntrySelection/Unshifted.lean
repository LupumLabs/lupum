import Minerva.Process.Deadlock.EntrySelection.Main
import Minerva.Process.Deadlock.ExclusionBoundary

/-!
# Entry selection without the shift: a maze with no dead end

## The question

Register Q467: without the shift of the last band of plane 01, does the entry-selection table
still encode reachability? Statements fixed by Fable, 15 November 2026.

Yes, as reachability of a supplied vector: `tableU n es` (explorer `ok12` with feature 8 off)
reaches no dead end (`no_deadEnd_unshifted`, `not_stuck_unshifted`) and reaches the vector
`goal n es` iff node `n - 1` is reachable from node `0` (`cReach_goal_iff`). Its lock program
reaches the boundary of `goal n es`, the letter counts of the first `goal n es i` blocks of each
word, exactly then (`gReach_goal_iff`). So reachability of a given vector is as hard as DAG
reachability already for three-thread mazes, and lock programs, that never deadlock.

## What the module owns

* `legal01U`, `excludedU`, `tableU`, `goal`: the unshifted cells of plane 01, the excluded pairs,
  the maze, and the aligned state of the last band at the horizon as a position vector.
* `no_deadEnd_unshifted`, `cReach_goal_iff`, `not_stuck_unshifted`, `gReach_goal_iff`.

## Proof

The development is proved once for a flag `sh` that says whether the last band is shifted
(`Machine`); `tableU` reads as the machine with `sh = false` (`Reads`, from `Table`).

* No dead end: `dead_imp` (`Sound`) puts every reachable dead end at the target of the shifted
  table, so with `sh = false` there is none; `bridge_of` carries this to the maze.
* The goal: `cReach_iff` (`Table`) reads `goal` as the counters of `Honest.lane (n - 1) horizon`.
  The honest run reaches that state when the token arrives (`reach_horizon`, in `Run`); conversely
  the state lies in a family only when the token has arrived (`tok_of_fam_horizon`, in
  `InvBasic`), and every reachable state lies in one (`inv_of_reach`).
* `stuck_iff_deadEnd` of `Exclusion` turns dead ends into stuck states of the lock program.
* The lock words: `goal n es` lies inside the words, 24, 18 and 12 steps before their ends
  (`length_word`, in `Table`), so `cReach_iff_gReach_boundary` (in `ExclusionBoundary`) reads its
  reachability at its block boundary.

## Non-claims

On every graph with two and three nodes the unshifted machine has 12,805 and 156,297 reachable
states, no dead end, and reaches the goal exactly on the graphs that reach their last node
(`check/MachineCheck.lean`); its invariant has 13,653 and 175,505 states (`check/InvCheck.lean`).
Those counts are checks, not theorems. As for Q449, that `tableU n es` and `goal n es` (and its
boundary) are computable in logspace is on paper only. Only the boundary of the goal is read on
the lock words, not positions inside a block. Reachability of a vector is not deadlock: the
theorems make no claim that the deadlock question of Q449 can do without the shift.
-/

namespace Minerva.Process.Deadlock.EntrySelection

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Exclusion

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- Legal cells of threads 0 and 1 without the shift of the last band. -/
def legal01U (a b : ℤ) : Bool :=
  ((List.range n).any fun w =>
      (w = 0 ∨ 10 ≤ b) ∧ (a - b = g * w ∨ a - b = g * w + 1)) ||
    ((slots n es).any fun s => b = s.y + 1 ∧ s.y + 1 + g * s.u ≤ a ∧ a ≤ s.y + 2 + g * s.v) ||
    decide (1 ≤ a ∧ a < b ∧ b ≤ 5) ||
    ((slots n es).any fun s => (List.range n).any fun w =>
      s.u < w ∧ w < s.v ∧ a = s.y + g * w + 5 ∧ (b = s.y + 2 ∨ b = s.y + 3))

/-- Excluded pairs of the unshifted table. -/
def excludedU (i j : Fin 3) (p q : ℕ) : Prop :=
  0 < p ∧ p < rounds n es i ∧ 0 < q ∧ q < rounds n es j ∧
    match i, j with
    | 0, 1 => legal01U n es p q = false
    | 1, 2 => legal12 n es p q = false
    | 0, 2 => legal02 n es p q = false
    | _, _ => False

instance (i j : Fin 3) (p q : ℕ) : Decidable (excludedU n es i j p q) := by
  unfold excludedU
  split <;> infer_instance

/-- Only the pairs `01`, `12`, `02` are excluded. -/
private theorem lt_of_excludedU {i j : Fin 3} {p q : ℕ} (h : excludedU n es i j p q) : i < j := by
  unfold excludedU at h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The unshifted table. -/
def tableU : Maze (Fin 3) where
  steps := word n es
  bad i j p q := if i < j then excludedU n es i j p q else excludedU n es j i q p
  decBad _ _ _ _ := by infer_instance
  irrefl := by
    intro i
    exact List.count_eq_zero.1 (by rw [count_word, if_pos rfl])
  symm := by
    intro i j p q
    show (if i < j then _ else _) ↔ (if j < i then _ else _)
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg (not_lt_of_gt h)]
    · rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
      exact iff_of_false (fun h => lt_irrefl _ (lt_of_excludedU n es h))
        (fun h => lt_irrefl _ (lt_of_excludedU n es h))
    · rw [if_neg (not_lt_of_gt h), if_pos h]
  zero_free := by
    intro i j q h
    change if i < j then excludedU n es i j 0 q else excludedU n es j i q 0 at h
    split_ifs at h <;> obtain ⟨h1, h2, h3, h4, -⟩ := h <;> omega
  last_free := by
    intro i j q h
    change if i < j then excludedU n es i j ((word n es i).count j) q
      else excludedU n es j i q ((word n es i).count j) at h
    rw [count_word] at h
    split_ifs at h <;> obtain ⟨h1, h2, h3, h4, -⟩ := h <;> omega

/-- The goal vector: the last band at the horizon, every counter aligned. -/
def goal : Fin 3 → ℕ
  | 0 => 2 * (horizon n es + span n).toNat
  | 1 => 2 * (horizon n es).toNat
  | 2 => 2 * (horizon n es).toNat

/-! ## The unshifted table reads as the unshifted machine -/

/-- The Boolean cell of plane 01 is the propositional one of the unshifted machine. -/
private theorem legal01U_iff (a b : ℤ) : legal01U n es a b = true ↔ Cell01 n es false a b := by
  unfold legal01U Cell01 Band01 Row01 Fun01 Bump01
  simp only [Bool.or_eq_true, any_slots, any_range, decide_eq_true_eq, or_assoc, Shifted,
    Bool.false_eq_true, false_and, not_false_eq_true, true_and, or_false]

/-- The unshifted table reads as the unshifted machine. -/
private theorem tableU_reads : Reads n es false (tableU n es) where
  steps := rfl
  open01 p q := by
    change ¬(if (0 : Fin 3) < 1 then excludedU n es 0 1 p q else excludedU n es 1 0 q p) ↔ _
    rw [if_pos (by decide)]
    exact not_excluded01_of n es (legal01U_iff n es) p q
  open12 p q := by
    change ¬(table n es).bad 1 2 p q ↔ _
    exact (table_reads n es).open12 p q
  open02 p q := by
    change ¬(table n es).bad 0 2 p q ↔ _
    exact (table_reads n es).open02 p q

/-- The goal reads as the aligned state of the last band at the horizon. -/
private theorem cfg_goal : cfg (goal n es) = Honest.lane (n - 1) (horizon n es) := by
  have hH := horizon_ge n es
  have hM := span_nonneg n
  have h0 : (((horizon n es + span n).toNat : ℕ) : ℤ) = horizon n es + span n :=
    Int.toNat_of_nonneg (by omega)
  have h1 : (((horizon n es).toNat : ℕ) : ℤ) = horizon n es := Int.toNat_of_nonneg (by omega)
  have hs : span n = 12 * ((n - 1 : ℕ) : ℤ) := span_def n
  simp only [cfg, goal, Honest.lane]
  ext <;> dsimp only <;> omega

/-- The goal lies inside the words. -/
private theorem goal_le (i : Fin 3) : goal n es i ≤ ((tableU n es).steps i).length := by
  have hH := horizon_ge n es
  have hM := span_nonneg n
  rw [show (tableU n es).steps i = word n es i from rfl, length_word]
  fin_cases i <;> simp only [goal, rounds] <;> omega

/-! ## The four theorems -/

/-- The unshifted table reaches no dead end. -/
theorem no_deadEnd_unshifted (hn : 2 ≤ n) (hs : Sorted n es) :
    ¬∃ k, CReach (tableU n es) k ∧ DeadEnd (tableU n es) k := by
  rw [bridge_of (tableU_reads n es)]
  rintro ⟨s, hr, hd⟩
  exact Bool.false_ne_true (dead_imp n es hn hs hr hd).1

/-- The unshifted table reaches the goal exactly when the graph reaches its last node. -/
theorem cReach_goal_iff (hn : 2 ≤ n) (hs : Sorted n es) :
    CReach (tableU n es) (goal n es) ↔ Reaches n es := by
  rw [cReach_iff (tableU_reads n es), cfg_goal, ← tok_iff_reaches]
  refine ⟨fun h => ?_, reach_horizon n es hn hs⟩
  obtain ⟨-, -, hf⟩ := inv_of_reach n es hn hs h
  exact tok_of_fam_horizon n es hn hs hf

/-- The lock words of the unshifted table reach no stuck state. -/
theorem not_stuck_unshifted (hn : 2 ≤ n) (hs : Sorted n es) :
    ¬system.closure (Stuck system Final) (root (realize (tableU n es))) := by
  rw [stuck_iff_deadEnd]
  exact no_deadEnd_unshifted n es hn hs

/-- The lock words of the unshifted table reach the boundary of the goal exactly when the
graph reaches its last node. -/
theorem gReach_goal_iff (hn : 2 ≤ n) (hs : Sorted n es) :
    Grid.GReach (realize (tableU n es)) (fun i => boundary (tableU n es) i (goal n es i)) ↔
      Reaches n es := by
  rw [← cReach_iff_gReach_boundary (tableU n es) (goal_le n es)]
  exact cReach_goal_iff n es hn hs

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.no_deadEnd_unshifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.no_deadEnd_unshifted

/-- info: 'Minerva.Process.Deadlock.EntrySelection.cReach_goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.cReach_goal_iff

/-- info: 'Minerva.Process.Deadlock.EntrySelection.not_stuck_unshifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.not_stuck_unshifted

/-- info: 'Minerva.Process.Deadlock.EntrySelection.gReach_goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.gReach_goal_iff
