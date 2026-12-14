import Minerva.Process.Deadlock.PatternCheck
import Minerva.Process.Deadlock.HistoryExamples

/-!
# Potential-cycle exhibits

Pins for `Deadlock.Pattern` and `Deadlock.PatternCheck`. Locks are `Fin 3`; write A, B,
C (or G, A, B) for 0, 1, 2.

* A certificate that is not a schedule: T0 = `+A +B -B +B -B -A`, T1 =
  `+B +A -A +A -A -B`. At (3, 3) T0 holds A and requests B, T1 holds B and requests
  A: a potential cycle. Its union has A → B and B → A, so AH makes the tuple
  unreachable. The program is still stuck, by PATTERN and by the schedule [0, 1]. The cycle
  that DESCENT builds is at (1, 1): the pin proves (1, 1) reachable and stuck. The
  program reaches 29 states.
* The checker decides both verdicts: a potential cycle for this program, none for X
  beside Y (`HistoryExamples.progX`), which is therefore deadlock free.
* The 38-state pair, an excluded shape: T0 = `+G +A -A +B -G +A -A -B`, T1 =
  `+G +B -B +A -G +B -B -A` is `NoReacquire` and `Balanced` but not `Nested`. The
  checker finds a potential cycle (at (5, 5): T0 holds B and requests A, T1 holds A
  and requests B), yet all 38 reachable states are covered and none is stuck. PATTERN
  needs `Nested`. `Witness gate38 0 id ![5, 5]` pins the position.
* The leaked guard, an excluded shape: `+A` beside `+A` is `Nested` and `NoReacquire`,
  not `Balanced`. It is stuck and has no potential cycle: PATTERN needs `Balanced`.

The pins are decided by `decide` in the kernel, and the checker searches by
`decide +kernel`; no pin uses `native_decide`. The X and X' pin and the 17-state pair
are in `HistoryExamples`. These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.PatternExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.History
open Minerva.Process.Deadlock.Pattern

/-! ## A certificate that is not a schedule -/

/-- T0 = `+A +B -B +B -B -A`, T1 = `+B +A -A +A -A -B`. -/
abbrev descProg : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .acquire 0, .release 0, .release 1]

theorem descProg_shape : Nested descProg ∧ NoReacquire descProg ∧ Balanced descProg := by
  decide

/-- The potential cycle at (3, 3). -/
def descCycle : Cycle descProg where
  len := 0
  thread := id
  pre := fun k => (descProg k).take 3
  req := fun k => if k = 0 then 1 else 0
  inj := Function.injective_id
  wait := by
    intro k
    fin_cases k
    · exact ⟨[.release 1, .release 0], rfl⟩
    · exact ⟨[.release 0, .release 1], rfl⟩
  disjoint := by decide
  next := by decide

theorem descCycle_tuple : descCycle.tuple = fun i => (descProg i).take 3 := by
  funext i
  exact descCycle.tuple_thread i

/-- The tuple of the potential cycle is unreachable, yet the program is stuck. -/
theorem descProg_certificate :
    ¬Reaches descProg descCycle.tuple ∧ system.closure (Stuck system Final) (root descProg) := by
  refine ⟨fun h => ?_, (stuck_reachable_iff_potentialCycle descProg_shape.1
    descProg_shape.2.1 descProg_shape.2.2).mpr ⟨descCycle⟩⟩
  have hac := acyclic_of_reaches h
  rw [descCycle_tuple] at hac
  have hab : HistU (fun i => (descProg i).take 3) 0 1 := by decide
  have hba : HistU (fun i => (descProg i).take 3) 1 0 := by decide
  exact hac 0 (.tail (.single hab) hba)

/-- DESCENT in the pin: the cycle at (1, 1) is reachable by the schedule [0, 1], and the
state there is stuck. -/
theorem descProg_descent :
    JointlyReachable descProg ![1, 1] ∧
      ∃ s, system.Path [0, 1] (root descProg) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
  refine ⟨(jointlyReachable_iff descProg_shape.1 descProg_shape.2.1 _).mpr
    ⟨by decide, acyclic_of_rank (fun _ => 0) (by decide)⟩, _,
    run_path (w := [0, 1]) rfl, ⟨?_, ?_⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- One schedule for each reachable state of `descProg`. -/
abbrev descSchedules : List (List (Fin 2)) :=
  [[], [1], [0], [1, 1], [0, 1], [0, 0], [1, 1, 1], [0, 0, 0], [1, 1, 1, 1], [1, 1, 1, 0],
    [0, 0, 0, 1], [0, 0, 0, 0], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]]

/-- `descProg` reaches exactly 29 states. -/
theorem descProg_reachable_card :
    {s : State (Fin 3) (Fin 2) | system.Reach (root descProg) s}.ncard = 29 := by
  rw [reachable_ncard_eq (W := descSchedules) (by decide)]
  decide

/-! ## The checker -/

/-- The checker finds the potential cycle of `descProg` and none for X beside Y, which is
therefore deadlock free. -/
theorem checker_verdicts :
    PotentialCycle descProg ∧ ¬PotentialCycle HistoryExamples.progX ∧
      DeadlockFree system Final (root HistoryExamples.progX) := by
  have hX : Nested HistoryExamples.progX ∧ NoReacquire HistoryExamples.progX ∧
      Balanced HistoryExamples.progX := by decide
  have hfree : ¬PotentialCycle HistoryExamples.progX := by decide +kernel
  exact ⟨by decide +kernel, hfree,
    (deadlockFree_iff_no_potentialCycle hX.1 hX.2.1 hX.2.2).mpr hfree⟩

/-! ## The 38-state pair: an excluded shape -/

/-- T0 = `+G +A -A +B -G +A -A -B`, T1 = `+G +B -B +A -G +B -B -A`. -/
abbrev gate38 : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1, .acquire 2, .release 0, .acquire 1, .release 1,
      .release 2]
  | 1 => [.acquire 0, .acquire 2, .release 2, .acquire 1, .release 0, .acquire 2, .release 2,
      .release 1]

/-- One schedule for each reachable state of `gate38`. -/
abbrev gate38Schedules : List (List (Fin 2)) :=
  [[], [1], [0], [1, 1], [0, 0], [1, 1, 1], [0, 0, 0], [1, 1, 1, 1], [0, 0, 0, 0],
    [1, 1, 1, 1, 1], [0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0],
    [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The pair is `NoReacquire` and `Balanced`, not `Nested`. It has a potential cycle, and
it is deadlock free over all 38 reachable states. -/
theorem gate38_excluded :
    ¬Nested gate38 ∧ NoReacquire gate38 ∧ Balanced gate38 ∧ PotentialCycle gate38 ∧
      DeadlockFree system Final (root gate38) ∧
      {s : State (Fin 3) (Fin 2) | system.Reach (root gate38) s}.ncard = 38 := by
  have hW : Covers gate38 gate38Schedules := by decide
  refine ⟨by decide, by decide, by decide, by decide +kernel,
    deadlockFree_of_covers hW (by decide), ?_⟩
  rw [reachable_ncard_eq hW]
  decide

/-- The potential cycle of `gate38` at (5, 5). -/
theorem gate38_witness : Witness gate38 0 id ![5, 5] := by decide

/-! ## The leaked guard: an excluded shape -/

/-- Each thread runs `+A`. -/
abbrev leak : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0]
  | 1 => [.acquire 0]

/-- `+A` beside `+A` is `Nested` and `NoReacquire`, not `Balanced`. It is stuck, by the
schedule [0], and has no potential cycle. -/
theorem leak_excluded :
    Nested leak ∧ NoReacquire leak ∧ ¬Balanced leak ∧
      system.closure (Stuck system Final) (root leak) ∧ ¬PotentialCycle leak := by
  refine ⟨by decide, by decide, by decide, ⟨_, (run_path (w := [0]) rfl).reach, ?_, ?_⟩,
    by decide +kernel⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

end Minerva.Process.Deadlock.PatternExamples

/-- info: 'Minerva.Process.Deadlock.PatternExamples.descProg_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.descProg_shape

/-- info: 'Minerva.Process.Deadlock.PatternExamples.descCycle_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.descCycle_tuple

/-- info: 'Minerva.Process.Deadlock.PatternExamples.descProg_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.descProg_certificate

/-- info: 'Minerva.Process.Deadlock.PatternExamples.descProg_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.descProg_descent

/-- info: 'Minerva.Process.Deadlock.PatternExamples.descProg_reachable_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.descProg_reachable_card

/-- info: 'Minerva.Process.Deadlock.PatternExamples.checker_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.checker_verdicts

/-- info: 'Minerva.Process.Deadlock.PatternExamples.gate38_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.gate38_excluded

/-- info: 'Minerva.Process.Deadlock.PatternExamples.gate38_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.gate38_witness

/-- info: 'Minerva.Process.Deadlock.PatternExamples.leak_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.PatternExamples.leak_excluded
