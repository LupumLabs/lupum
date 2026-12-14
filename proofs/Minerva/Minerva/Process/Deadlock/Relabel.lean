import Minerva.Process.Deadlock.Basic

/-!
# Designations ignore labels

Relabeling keeps every edge, so it keeps reachability and terminality. Stuckness
and deadlock freedom therefore do not depend on labels. A bisimulation between
systems with different label types can compare them with erased labels.
-/

namespace Minerva.Process.Deadlock

open MinervaOrder.Spine

variable {S A B : Type*}

/-- Labels do not affect stuckness. -/
theorem relabel_stuck_iff (T : LTS S A) (labels : A → B) (final : S → Prop) (s : S) :
    Stuck (T.relabel labels) final s ↔ Stuck T final s := by
  simp only [Stuck, LTS.relabel_terminal_iff]

/-- Labels do not affect deadlock freedom. -/
theorem relabel_deadlockFree_iff (T : LTS S A) (labels : A → B) (final : S → Prop) (s : S) :
    DeadlockFree (T.relabel labels) final s ↔ DeadlockFree T final s := by
  simp only [DeadlockFree, LTS.relabel_reach_iff, LTS.relabel_terminal_iff]

end Minerva.Process.Deadlock

/-- info: 'Minerva.Process.Deadlock.relabel_stuck_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.relabel_stuck_iff

/-- info: 'Minerva.Process.Deadlock.relabel_deadlockFree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.relabel_deadlockFree_iff
