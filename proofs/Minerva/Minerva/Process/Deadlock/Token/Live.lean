import Minerva.Process.Deadlock.Token.LiveChase

/-!
# A clock, a token and one thread per counter: one dead end

## The question

Which vectors of the table are dead ends? The answer uses no run: among the vectors in which no
pair is excluded, only `target` has an unfinished thread and no enabled one.

## What the module owns

* `live`: a legal dead end is `target`. Some thread is held by C (`held_by_c`), so C is
  unfinished and held by its next partner; by a counter thread it cannot be (`chase_r`), and held
  by P the vector is the target (`chase_p`).

## Non-claims

Nothing about reachability of `target`; see `Sound` and `Complete`. No bound on the positions is
assumed: every thread of a dead end that the proof reads is blocked, hence inside its word.
-/

namespace Minerva.Process.Deadlock.Token

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (Check AcceptsFrom Accepts)

variable {k : ℕ} {n : ℕ} {cs : List (Check (k + 1))}

/-- A vector with no excluded pair, an unfinished thread and no enabled thread is the target. -/
theorem live {σ : Fin (k + 3) → ℕ} (hl : Legal n cs σ) (hd : DeadEnd (table n cs) σ) :
    σ = target n cs := by
  obtain ⟨i, c, hc, hic⟩ := Liveness.held_by_c hl hd
  obtain ⟨j, hcj⟩ := Clock.blocked_of_deadEnd hd (Clock.unfinished_of_blocked hic)
  obtain ⟨-, -, -, hjc, -⟩ := Liveness.shape hcj
  have hj0 : j.val ≠ 0 := fun h => hjc (Fin.ext (h.trans hc.symm))
  rcases Nat.lt_or_ge j.val 2 with hj | hj
  · exact Liveness.chase_p hl hd ⟨i, c, hc, hic⟩ hc (by omega) hcj
  · exact (Liveness.chase_r hl hd hc hj hcj).elim

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.live
