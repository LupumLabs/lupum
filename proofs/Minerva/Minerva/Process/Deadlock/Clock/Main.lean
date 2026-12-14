import Minerva.Process.Deadlock.Clock.Complete

/-!
# A clock and one thread per counter: the theorem

## The question

How hard is it to reach a position vector of `K` straight-line lock threads, as a function of
`K`? For `K = 3` the problem is NL-hard (`EntrySelection`). Here: a nondecreasing counter machine
with `k` counters is simulated by `k + 1` threads, so the problem parameterized by the number of
threads is as hard as Accepting NNCCM.

## What the module owns

* `cReach_goal_iff`: `table n cs` reaches `goal n cs` iff the machine accepts.
* `length_steps`, `goal_le`: a step word has `rounds * k` steps and the goal lies inside it.
* `gReach_goal_iff`: the lock words `realize (table n cs)` reach the block boundaries of the goal
  iff the machine accepts. By `Exclusion` the words are well formed, balanced, acquire no lock
  twice, and every lock is used only by the two threads of its pair.
* `rounds_le`, `horizon_eq_poly`, `span_eq`, `length_steps_le`: sizes. A step word has at most
  `(r + 2) (20 k (n + 1) n + 20) k` steps for `r` checks.

## Non-claims

* Nothing about stuck states. A rejected choice can leave the table at a dead end, so this is
  not a reduction to deadlock reachability; that question (Q480, the STUCK half) is answered by
  the different table of `Token`.
* Hardness of the source and computability of the map are not in Lean. Accepting NNCCM (unary
  bound, parameter `k`) is XNLP-complete under parameterized logspace reductions: BGNS24, Theorem
  14. That `table` and `realize` are computable in space `O(log N) + f(k)` is a hand argument:
  every cell is a Boolean combination of linear comparisons in the two counters and a scan of
  the checks.
* The number of locks is not bounded by a function of `k`; `Few` gives the same result for a
  product cover of the table with `35 (k + 1)²` locks.
* Membership of the target problem in XNLP is not in Lean.

## Citations

H. L. Bodlaender, C. Groenland, J. Nederlof, C. M. F. Swennenhuis, Parameterized problems complete
for nondeterministic FPT time and logarithmic space, Information and Computation 300 (2024)
105195, Theorem 14. The construction and a paper proof: the linear proof of the RQ619a research
packet of 15 November 2026, kept outside the repository; this proof was written independently
against the same table.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock

variable {k : ℕ} (n : ℕ) (cs : List (Check k))

/-- The table reaches the goal iff the machine accepts. -/
theorem cReach_goal_iff : CReach (table n cs) (goal n cs) ↔ Accepts n cs :=
  ⟨sound, complete⟩

theorem length_steps (i : Fin (k + 1)) :
    ((table n cs).steps i).length = rounds k n cs.length i.val * k := by
  change (stepWord n cs.length i).length = _
  unfold stepWord
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, length_partners, smul_eq_mul]

theorem goal_le (i : Fin (k + 1)) : goal n cs i ≤ ((table n cs).steps i).length := by
  rw [length_steps, goal_eq]
  exact Nat.mul_le_mul_right k (by have := gr_lt n cs i; omega)

/-- The lock words reach the block boundaries of the goal iff the machine accepts. -/
theorem gReach_goal_iff :
    Grid.GReach (realize (table n cs)) (fun i => boundary (table n cs) i (goal n cs i)) ↔
      Accepts n cs :=
  (cReach_iff_gReach_boundary (table n cs) (goal_le n cs)).symm.trans (cReach_goal_iff n cs)

theorem span_eq (k n : ℕ) : span k n = (k * n + k) * 10 * n := rfl

theorem horizon_eq_poly (k n r : ℕ) : horizon k n r = 10 + r * (2 * span k n + 20) + span k n := by
  unfold horizon row period
  omega

theorem rounds_le (i : Fin (k + 1)) :
    rounds k n cs.length i.val ≤ horizon k n cs.length + span k n + 16 := by
  have := lead_le_span (k := k) (n := n) (Nat.lt_succ_iff.mp i.isLt) (le_refl n)
  unfold rounds
  split_ifs <;> omega

/-- A step word has at most `(r + 2) (2 span + 20) k` steps. -/
theorem length_steps_le (i : Fin (k + 1)) :
    ((table n cs).steps i).length ≤ (cs.length + 2) * (2 * span k n + 20) * k := by
  rw [length_steps]
  refine Nat.mul_le_mul_right k ?_
  have h1 := rounds_le n cs i
  have h2 := horizon_eq_poly k n cs.length
  have h3 : (cs.length + 2) * (2 * span k n + 20) =
      cs.length * (2 * span k n + 20) + 2 * (2 * span k n + 20) := by
    rw [Nat.add_mul]
  omega

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.cReach_goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.cReach_goal_iff

/-- info: 'Minerva.Process.Deadlock.Clock.length_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.length_steps

/-- info: 'Minerva.Process.Deadlock.Clock.goal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.goal_le

/-- info: 'Minerva.Process.Deadlock.Clock.gReach_goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.gReach_goal_iff

/-- info: 'Minerva.Process.Deadlock.Clock.span_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.span_eq

/-- info: 'Minerva.Process.Deadlock.Clock.horizon_eq_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.horizon_eq_poly

/-- info: 'Minerva.Process.Deadlock.Clock.rounds_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.rounds_le

/-- info: 'Minerva.Process.Deadlock.Clock.length_steps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.length_steps_le
