import Minerva.Process.Deadlock.Token.Sound
import Minerva.Process.Deadlock.Token.Complete
import Minerva.Process.Deadlock.Token.Live

/-!
# A clock, a token and one thread per counter: the theorem

## The question

How hard is it to decide whether `K` straight-line lock threads can deadlock, as a function of
`K`? `Clock` answers the same question for reaching a supplied vector. Here: a nondecreasing
counter machine with `k + 1` counters is simulated by `k + 3` threads whose only dead end is
reached iff the machine accepts.

## What the module owns

* `deadEnd_iff`: a vector is a reachable dead end of `table n cs` iff it is `target n cs` and the
  machine accepts.
* `deadEnd_iff_accepts`, `stuck_iff_accepts`: the table reaches a dead end, and the lock words
  `realize (table n cs)` reach a stuck state, iff the machine accepts. By `Exclusion` the words
  are well formed, balanced, acquire no lock twice, and every lock is used only by the two
  threads of its pair.
* `length_steps`, `length_steps_le`: sizes.

## Non-claims

* Hardness of the source and computability of the map are not in Lean. Accepting NNCCM (unary
  bound, parameter the number of counters) is XNLP-complete under parameterized logspace
  reductions: BGNS24, Theorem 14. That `table` and `realize` are computable in space
  `O(log N) + f(k)` is a hand argument: every cell is a Boolean combination of linear
  comparisons in the two counters and a scan of the checks.
* The number of locks is not bounded by a function of `k`.
* Membership of the target problem in XNLP is not in Lean.
* Machines without counters are not covered.

## Citations

H. L. Bodlaender, C. Groenland, J. Nederlof, C. M. F. Swennenhuis, Parameterized problems complete
for nondeterministic FPT time and logarithmic space, Information and Computation 300 (2024)
105195, Theorem 14. The table: the Q480 stuck-table note of 15 November 2026, a research note
outside the repository.
-/

namespace Minerva.Process.Deadlock.Token

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Exclusion
open Minerva.Process.Deadlock.Clock (Check AcceptsFrom Accepts)

variable {k : ℕ} (n : ℕ) (cs : List (Check (k + 1)))

theorem not_bad_self (i : Fin (k + 3)) (p q : ℕ) : ¬(table n cs).bad i i p q := by
  rintro ⟨-, -, -, -, h⟩
  unfold Core at h
  simp at h

/-- A vector is a reachable dead end iff it is the target and the machine accepts. -/
theorem deadEnd_iff (σ : Fin (k + 3) → ℕ) :
    CReach (table n cs) σ ∧ DeadEnd (table n cs) σ ↔ σ = target n cs ∧ Accepts n cs := by
  constructor
  · rintro ⟨hr, hd⟩
    have e : σ = target n cs :=
      live (Clock.legal_of_cReach (table n cs) (not_bad_self n cs) hr) hd
    subst e
    exact ⟨rfl, sound hr⟩
  · rintro ⟨rfl, ha⟩
    exact ⟨complete ha, deadEnd_target⟩

/-- The table reaches a dead end iff the machine accepts. -/
theorem deadEnd_iff_accepts :
    (∃ σ, CReach (table n cs) σ ∧ DeadEnd (table n cs) σ) ↔ Accepts n cs := by
  constructor
  · rintro ⟨σ, h⟩
    exact ((deadEnd_iff n cs σ).mp h).2
  · intro ha
    exact ⟨target n cs, (deadEnd_iff n cs _).mpr ⟨rfl, ha⟩⟩

/-- The lock words of the table reach a stuck state iff the machine accepts. -/
theorem stuck_iff_accepts :
    system.closure (Stuck system Final) (root (realize (table n cs))) ↔ Accepts n cs := by
  rw [stuck_iff_deadEnd]
  exact deadEnd_iff_accepts n cs

theorem length_steps (i : Fin (k + 3)) :
    ((table n cs).steps i).length = rounds n cs.length i.val * (k + 2) :=
  RoundRobin.length_steps (robin n cs) i

/-- Every step word has at most `(r + 1) (40 n + 40) (k + 2)` steps for `r` checks. -/
theorem length_steps_le (i : Fin (k + 3)) :
    ((table n cs).steps i).length ≤ (cs.length + 1) * (40 * n + 40) * (k + 2) := by
  rw [length_steps]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : cs.length * (10 * n + 18) = 10 * (cs.length * n) + 18 * cs.length := by
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  have h2 : cs.length * (2 * (10 * n) + 20) = 20 * (cs.length * n) + 20 * cs.length := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm cs.length 10 n]; omega
  have h3 : (cs.length + 1) * (40 * n + 40) =
      40 * (cs.length * n) + 40 * cs.length + 40 * n + 40 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]; omega
  unfold rounds wallP wall meet tailStart free period stride top g
  split_ifs <;> omega

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.not_bad_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.not_bad_self

/-- info: 'Minerva.Process.Deadlock.Token.deadEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.deadEnd_iff

/-- info: 'Minerva.Process.Deadlock.Token.deadEnd_iff_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.deadEnd_iff_accepts

/-- info: 'Minerva.Process.Deadlock.Token.stuck_iff_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.stuck_iff_accepts

/-- info: 'Minerva.Process.Deadlock.Token.length_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.length_steps

/-- info: 'Minerva.Process.Deadlock.Token.length_steps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.length_steps_le
