import Minerva.Process.Deadlock.Bound
import Minerva.Process.Deadlock.Ratchet

/-!
# Ratchet exhibits

Pins for `Deadlock.Ratchet`, decided on the script semantics of `Locks` without the
control automata. One unit beside one handover reaches 47 states, none stuck. One
handover more than units is stuck by an explicit schedule, at zero and at one unit.
These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.RatchetExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Ratchet

/-- The follower moves. -/
abbrev F : Side := .follower

/-- The pacer moves. -/
abbrev P : Side := .pacer

/-- One schedule for each reachable state of one unit beside one handover. -/
abbrev oneOneSchedules : List (List Side) :=
  [[], [F], [P], [F, F], [P, P], [F, F, F], [P, P, P], [F, F, F, F], [P, P, P, F], [P, P, P, P], [F, F, F, F, F], [P, P, P, F, P], [P, P, P, P, P], [F, F, F, F, F, F], [P, P, P, F, P, P], [P, P, P, P, P, P], [F, F, F, F, F, F, F], [P, P, P, F, P, P, F], [P, P, P, F, P, P, P], [P, P, P, P, P, P, P], [F, F, F, F, F, F, F, F], [P, P, P, F, P, P, F, F], [P, P, P, F, P, P, P, P], [P, P, P, P, P, P, P, P], [F, F, F, F, F, F, F, F, F], [P, P, P, F, P, P, F, F, P], [P, P, P, F, P, P, P, P, P], [F, F, F, F, F, F, F, F, F, F], [P, P, P, F, P, P, F, F, P, P], [P, P, P, F, P, P, P, P, P, F], [F, F, F, F, F, F, F, F, F, F, P], [P, P, P, F, P, P, F, F, P, P, F], [P, P, P, F, P, P, F, F, P, P, P], [F, F, F, F, F, F, F, F, F, F, P, P], [P, P, P, F, P, P, F, F, P, P, F, F], [P, P, P, F, P, P, F, F, P, P, F, P], [F, F, F, F, F, F, F, F, F, F, P, P, P], [P, P, P, F, P, P, F, F, P, P, F, F, P], [F, F, F, F, F, F, F, F, F, F, P, P, P, P], [P, P, P, F, P, P, F, F, P, P, F, F, P, F], [F, F, F, F, F, F, F, F, F, F, P, P, P, P, P], [P, P, P, F, P, P, F, F, P, P, F, F, P, F, F], [F, F, F, F, F, F, F, F, F, F, P, P, P, P, P, P], [P, P, P, F, P, P, F, F, P, P, F, F, P, F, F, F], [F, F, F, F, F, F, F, F, F, F, P, P, P, P, P, P, P], [P, P, P, F, P, P, F, F, P, P, F, F, P, F, F, F, F], [F, F, F, F, F, F, F, F, F, F, P, P, P, P, P, P, P, P]]

/-- One unit beside one handover reaches exactly 47 states. -/
theorem one_one_reachable_card :
    {s : State Lock Side | system.Reach (root (pair (follower 1) (pacer 1))) s}.ncard = 47 := by
  rw [reachable_ncard_eq (W := oneOneSchedules) (by decide)]
  decide

/-- One unit beside one handover is deadlock free, by exhaustion. -/
theorem one_one_deadlockFree :
    DeadlockFree system Final (root (pair (follower 1) (pacer 1))) :=
  deadlockFree_of_covers (W := oneOneSchedules) (by decide) (by decide)

/-- No unit beside one handover: the closing block meets the handover. -/
theorem zero_one_stuck :
    ∃ s, system.Path [P, P, P, F, P, P, F] (root (pair (follower 0) (pacer 1))) s ∧
      Stuck system Final s ∧ WaitsFor s F P ∧ WaitsFor s P F := by
  refine ⟨_, run_path (w := [P, P, P, F, P, P, F]) rfl, ⟨?_, ?_⟩, ⟨.b, _, rfl, rfl⟩,
    ⟨.a, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- One unit beside two handovers: the unit uses the first handover and the closing
block meets the second. -/
theorem one_two_stuck :
    ∃ s, system.Path [P, P, P, F, P, P, F, F, P, P, F, F, P, P, F]
        (root (pair (follower 1) (pacer 2))) s ∧
      Stuck system Final s ∧ WaitsFor s F P ∧ WaitsFor s P F := by
  refine ⟨_, run_path (w := [P, P, P, F, P, P, F, F, P, P, F, F, P, P, F]) rfl, ⟨?_, ?_⟩,
    ⟨.b, _, rfl, rfl⟩, ⟨.a, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

end Minerva.Process.Deadlock.RatchetExamples

/-- info: 'Minerva.Process.Deadlock.RatchetExamples.one_one_reachable_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RatchetExamples.one_one_reachable_card

/-- info: 'Minerva.Process.Deadlock.RatchetExamples.one_one_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RatchetExamples.one_one_deadlockFree

/-- info: 'Minerva.Process.Deadlock.RatchetExamples.zero_one_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RatchetExamples.zero_one_stuck

/-- info: 'Minerva.Process.Deadlock.RatchetExamples.one_two_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RatchetExamples.one_two_stuck
