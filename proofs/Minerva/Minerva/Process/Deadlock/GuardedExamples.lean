import Minerva.Process.Deadlock.Guarded
import Minerva.Process.Deadlock.ProjectionExamples

/-!
# Guarded concatenation exhibits

Pins for `Deadlock.Guarded` and `Deadlock.Splice`. Locks and threads are `Fin` indices.

* `guard_needed`: the roles `+A -A` and `+A +B -A +A -A -B` are deadlock free. Two
  copies of their bare concatenation reach a stuck state: both copies are in the
  second word, a role that the source has once. Two copies of the guarded word are
  deadlock free, by `Guarded.stuck_copies_iff_of_card_le`.
* `abba_population`: the roles `+A +B -B -A`, `+B +A -A -B` and the empty word reach a
  stuck state. The guarded word has 14 operations. Two copies reach a stuck state by
  the cutoff `Guarded.stuck_copies_iff_of_min_le` (three roles, two locks). One copy
  is deadlock free: the population bound of `Guarded.stuck_copies_iff` is exact here.
* `abba_schedule`: three copies by the staging schedule, decided on the script
  semantics. The third copy passes every block and ends; the state is stuck.
* `reacquire_role`: one role `+A +A -A` is `WF` and `Balanced` and has a re-acquire.
  The role and one copy of its guarded word both reach a stuck state: `NoReacquire`
  is not a premise.
* `unbalanced_needed`: the empty word and `+A` are `WF`, not `Balanced`, and deadlock
  free. Two copies of their guarded word reach a stuck state: one copy ends with `A`
  held and the other waits for it. The copies can be stuck when the roles are not.
* `leak_carries`: `+A` and `-A` are neither `WF` nor `Balanced` and reach a stuck
  state: the second role never owns `A`. Two copies of their guarded word are deadlock
  free, since each copy takes `A` itself. So the roles can be stuck when the copies
  are not, once both premises are dropped. This pin does not separate `Balanced` from
  `WF`; `unbalanced_needed` shows that `Guarded.stuck_copies_iff` needs `Balanced`
  for `WF` roles, in the direction from the copies to the roles.
* `window_wf_needed`: a target `+A -A` and a source of one unowned release. The
  target reaches the state after `-A`, whose prefix ends with the window `-A`; the
  source does not move. `Splice.reach_window` therefore needs `WF` of the source.

The deadlock-free verdicts by search are decided: `decide +kernel` checks a
breadth-first schedule family (`ProjectionExamples.explore`) by `Covers`. These are
semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.GuardedExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.ProjectionExamples (explore)

/-! ## The guards are needed -/

/-- `+A -A` and `+A +B -A +A -A -B`. -/
def roles : Fin 2 → List (Op (Fin 2))
  | 0 => [.acquire 0, .release 0]
  | 1 => [.acquire 0, .acquire 1, .release 0, .acquire 0, .release 0, .release 1]

/-- The two words with no guard. -/
abbrev bare : Fin 2 → List (Op (Fin 2)) := fun _ => roles 0 ++ roles 1

theorem roles_wf : WF roles := (wf_iff roles).mpr (by decide)

theorem roles_balanced : Balanced roles := by unfold Balanced; decide

theorem roles_deadlockFree : DeadlockFree system Final (root roles) :=
  deadlockFree_of_covers (W := explore roles 9) (by decide +kernel) (by decide +kernel)

theorem guard_needed :
    DeadlockFree system Final (root roles) ∧
      system.closure (Stuck system Final) (root bare) ∧
      DeadlockFree system Final (root (Guarded.copies (Fin 2) roles [0, 1])) := by
  refine ⟨roles_deadlockFree,
    ⟨_, (run_path (w := [0, 0, 0, 0, 0, 1, 1, 1]) rfl).reach, ?_, ?_⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · rw [deadlockFree_iff_not_closure_stuck,
      Guarded.stuck_copies_iff_of_card_le roles_wf roles_balanced (by decide) (by decide)
        (by simp),
      ← deadlockFree_iff_not_closure_stuck]
    exact roles_deadlockFree

/-! ## The population -/

/-- `+A +B -B -A`, `+B +A -A -B` and the empty word. -/
def abba : Fin 3 → List (Op (Fin 2))
  | 0 => [.acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]
  | 2 => []

theorem abba_wf : WF abba := (wf_iff abba).mpr (by decide)

theorem abba_balanced : Balanced abba := by unfold Balanced; decide

theorem abba_stuck : system.closure (Stuck system Final) (root abba) := by
  refine ⟨_, (run_path (w := [0, 1]) rfl).reach, ?_, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

theorem abba_population :
    (Guarded.word abba [0, 1, 2]).length = 14 ∧
      system.closure (Stuck system Final) (root (Guarded.copies (Fin 2) abba [0, 1, 2])) ∧
      DeadlockFree system Final (root (Guarded.copies (Fin 1) abba [0, 1, 2])) := by
  refine ⟨by decide, ?_, ?_⟩
  · exact (Guarded.stuck_copies_iff_of_min_le abba_wf abba_balanced (by decide) (by decide)
      (by simp)).mpr abba_stuck
  · exact deadlockFree_of_covers (W := explore (Guarded.copies (Fin 1) abba [0, 1, 2]) 15)
      (by decide +kernel) (by decide +kernel)

/-- Three copies by the staging schedule: the last block first. -/
theorem abba_schedule :
    ∃ s, system.Path
        [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 2]
        (root (Guarded.copies (Fin 3) abba [0, 1, 2])) s ∧ Stuck system Final s := by
  refine ⟨_, run_path (w := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0,
    1, 2]) rfl, ?_, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-! ## No premise on re-acquires -/

/-- One role with a re-acquire. -/
abbrev twice : Fin 1 → List (Op (Fin 1)) :=
  fun _ => [.acquire 0, .acquire 0, .release 0]

theorem reacquire_role :
    WF twice ∧ Balanced twice ∧ ¬Reduction.NoReacquire twice ∧
      system.closure (Stuck system Final) (root twice) ∧
      system.closure (Stuck system Final) (root (Guarded.copies (Fin 1) twice [0])) := by
  have hstuck : system.closure (Stuck system Final) (root twice) := by
    refine ⟨_, (run_path (w := [0]) rfl).reach, ?_, ?_⟩
    · rw [terminal_iff]
      decide
    · unfold Final
      decide
  have wf : WF twice := (wf_iff twice).mpr (by decide)
  have bal : Balanced twice := by unfold Balanced; decide
  refine ⟨wf, bal, fun h => absurd (h 0 [.acquire 0] 0 [.release 0] rfl) (by decide),
    hstuck, ?_⟩
  exact (Guarded.stuck_copies_iff_of_card_le wf bal (by decide) (by decide) (by simp)).mpr hstuck

/-! ## `Balanced` is needed, and a failure without both premises -/

/-- The empty word and `+A`: the second role keeps its lock. -/
def leaky : Fin 2 → List (Op (Fin 1))
  | 0 => []
  | 1 => [.acquire 0]

theorem unbalanced_needed :
    WF leaky ∧ ¬Balanced leaky ∧ DeadlockFree system Final (root leaky) ∧
      system.closure (Stuck system Final) (root (Guarded.copies (Fin 2) leaky [0, 1])) := by
  refine ⟨(wf_iff leaky).mpr (by decide), by unfold Balanced; decide,
    deadlockFree_of_covers (W := explore leaky 3) (by decide +kernel) (by decide +kernel),
    ⟨_, (run_path (w := [0, 0, 0, 0, 0, 1, 1, 1]) rfl).reach, ?_, ?_⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- `+A` and `-A`: the first role keeps its lock and the second releases a lock that it
never took. -/
def handoff : Fin 2 → List (Op (Fin 1))
  | 0 => [.acquire 0]
  | 1 => [.release 0]

theorem leak_carries :
    ¬WF handoff ∧ ¬Balanced handoff ∧ system.closure (Stuck system Final) (root handoff) ∧
      DeadlockFree system Final (root (Guarded.copies (Fin 2) handoff [0, 1])) := by
  refine ⟨fun h => absurd ((wf_iff handoff).mp h 1) (by decide), by unfold Balanced; decide,
    ⟨_, (run_path (w := [0]) rfl).reach, ?_, ?_⟩,
    deadlockFree_of_covers (W := explore (Guarded.copies (Fin 2) handoff [0, 1]) 13)
      (by decide +kernel) (by decide +kernel)⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-! ## The window lemma needs `WF` -/

/-- The target `+A -A`. -/
abbrev tgt : Fin 1 → List (Op (Fin 1)) := fun _ => [.acquire 0, .release 0]

/-- The source: one unowned release. -/
abbrev src : Fin 1 → List (Op (Fin 1)) := fun _ => [.release 0]

theorem window_wf_needed :
    ¬WF src ∧ ∃ s, system.Reach (root tgt) s ∧
      tgt 0 = [.acquire 0] ++ (src 0).map (Op.map id) ++ s.program 0 ∧
      ¬∃ σ, system.Reach (root src) σ ∧ src 0 = src 0 ++ σ.program 0 := by
  refine ⟨fun h => absurd ((wf_iff src).mp h 0) (by decide),
    _, (run_path (w := [0, 0]) rfl).reach, by decide, ?_⟩
  rintro ⟨σ, hσ, hpos⟩
  have hterm : system.Terminal (root src) := by
    rw [terminal_iff]
    decide
  rcases Relation.ReflTransGen.cases_head hσ with rfl | ⟨c, ⟨i, hstep⟩, -⟩
  · simp [root] at hpos
  · exact hterm i c hstep

end Minerva.Process.Deadlock.GuardedExamples

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.roles_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.roles_wf

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.roles_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.roles_balanced

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.roles_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.roles_deadlockFree

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.guard_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.guard_needed

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.abba_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.abba_wf

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.abba_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.abba_balanced

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.abba_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.abba_stuck

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.abba_population' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.abba_population

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.abba_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.abba_schedule

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.reacquire_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.reacquire_role

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.unbalanced_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.unbalanced_needed

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.leak_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.leak_carries

/-- info: 'Minerva.Process.Deadlock.GuardedExamples.window_wf_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedExamples.window_wf_needed
