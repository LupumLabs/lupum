import Minerva.Process.Deadlock.Basic
import Minerva.Process.Scoped.Renaming
import Minerva.Process.Scoped.SubstitutionOffers

/-!
# Deadlock designation for scoped processes

The final designation is finished readiness: no active closure. A stuck state
is then exactly a blocked state, and deadlock freedom is the absence of a
reachable blocked state. Both transport along origin renaming and along the
structural substitution relation.

The reduction system is closed: no external partner exists beyond the state.
For an open component, blockage is not a whole-program deadlock claim. These
are model-level theorems; they make no claim about a Rust source program.
-/

namespace Minerva.Process.Deadlock

open MinervaOrder.Spine

/-- Finished readiness as the final designation. -/
def finished (state : Scoped.State) : Prop :=
  state.readiness = .finished

/-- A stuck scoped state is exactly a blocked state. -/
theorem scoped_stuck_iff_blocked (state : Scoped.State) :
    Stuck Scoped.system finished state ↔ state.readiness = .blocked := by
  rw [Scoped.State.readiness_blocked, Stuck, finished, Scoped.State.readiness_finished]
  exact and_comm

/-- Scoped deadlock freedom is the absence of a reachable blocked state. -/
theorem scoped_deadlockFree_iff (state : Scoped.State) :
    DeadlockFree Scoped.system finished state ↔
      ∀ ⦃next⦄, Scoped.system.Reach state next → next.readiness ≠ .blocked := by
  rw [deadlockFree_iff_not_closure_stuck, LTS.not_closure_iff]
  simp only [LTS.interior, scoped_stuck_iff_blocked]

private theorem finished_rename (names : Scoped.Origin ≃ Scoped.Origin) (state : Scoped.State) :
    finished (state.rename names) ↔ finished state := by
  simp [finished, Scoped.State.readiness_finished, Scoped.State.rename]

private theorem rename_agree (names : Scoped.Origin ≃ Scoped.Origin) :
    ∀ p q, q = p.rename names → Scoped.system.Terminal p → (finished p ↔ finished q) := by
  rintro p _ rfl -
  exact (finished_rename names p).symm

/-- Origin renaming preserves and reflects stuckness. -/
theorem scoped_stuck_rename_iff (names : Scoped.Origin ≃ Scoped.Origin)
    (state : Scoped.State) :
    Stuck Scoped.system finished (state.rename names) ↔ Stuck Scoped.system finished state :=
  (bisimulation_stuck_iff (Scoped.rename_bisimulation names) (rename_agree names) rfl).symm

/-- Origin renaming preserves and reflects deadlock freedom. -/
theorem scoped_deadlockFree_rename_iff (names : Scoped.Origin ≃ Scoped.Origin)
    (state : Scoped.State) :
    DeadlockFree Scoped.system finished (state.rename names) ↔
      DeadlockFree Scoped.system finished state :=
  (bisimulation_deadlockFree_iff (Scoped.rename_bisimulation names) (rename_agree names) rfl).symm

/-- A renamed source is deadlock free exactly when the original source is. -/
theorem scoped_source_deadlockFree_rename_iff (names : Scoped.Origin ≃ Scoped.Origin)
    (source : Scoped.Source) :
    DeadlockFree Scoped.system finished (source.rename names).initial ↔
      DeadlockFree Scoped.system finished source.initial := by
  rw [Scoped.Source.initial_rename]
  exact scoped_deadlockFree_rename_iff names source.initial

private theorem corresponds_agree :
    ∀ p q, Scoped.State.Corresponds p q → Scoped.system.Terminal p →
      (finished p ↔ finished q) := by
  intro p q related _
  rw [finished, finished, related.readiness]

/-- The structural substitution relation preserves and reflects stuckness. -/
theorem scoped_stuck_corresponds_iff {left right : Scoped.State}
    (related : Scoped.State.Corresponds left right) :
    Stuck Scoped.system finished left ↔ Stuck Scoped.system finished right :=
  bisimulation_stuck_iff Scoped.substitution_bisimulation corresponds_agree related

/-- The structural substitution relation preserves and reflects deadlock freedom. -/
theorem scoped_deadlockFree_corresponds_iff {left right : Scoped.State}
    (related : Scoped.State.Corresponds left right) :
    DeadlockFree Scoped.system finished left ↔ DeadlockFree Scoped.system finished right :=
  bisimulation_deadlockFree_iff Scoped.substitution_bisimulation corresponds_agree related

/-- Exposure under a composed environment and exposure of the substituted process agree
on deadlock freedom. -/
theorem scoped_deadlockFree_substitute_iff {n m : ℕ} (p : Scoped.Process n)
    (sub : Fin n → Fin m) (env : Scoped.Environment m) :
    DeadlockFree Scoped.system finished (Scoped.expose p (env ∘ sub)) ↔
      DeadlockFree Scoped.system finished (Scoped.expose (p.substitute sub) env) :=
  scoped_deadlockFree_corresponds_iff
    (Scoped.expose_corresponds (p.substitute_corresponds sub env))

end Minerva.Process.Deadlock

/-- info: 'Minerva.Process.Deadlock.scoped_stuck_iff_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_stuck_iff_blocked

/-- info: 'Minerva.Process.Deadlock.scoped_deadlockFree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_deadlockFree_iff

/-- info: 'Minerva.Process.Deadlock.scoped_stuck_rename_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_stuck_rename_iff

/-- info: 'Minerva.Process.Deadlock.scoped_deadlockFree_rename_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_deadlockFree_rename_iff

/-- info: 'Minerva.Process.Deadlock.scoped_source_deadlockFree_rename_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_source_deadlockFree_rename_iff

/-- info: 'Minerva.Process.Deadlock.scoped_stuck_corresponds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_stuck_corresponds_iff

/-- info: 'Minerva.Process.Deadlock.scoped_deadlockFree_corresponds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_deadlockFree_corresponds_iff

/-- info: 'Minerva.Process.Deadlock.scoped_deadlockFree_substitute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.scoped_deadlockFree_substitute_iff
