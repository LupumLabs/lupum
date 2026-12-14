import MinervaOrder.PetriSacrum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Petri sacrum samples

Token flow and local physical state meet at the coupled transition boundary.
An explicit half-life label leaves tokens unchanged; its rational update is
the exact constant-drive propagator at one half-life, not an ODE solver.
-/

namespace MinervaOrder.PetriNet.Samples

inductive Place | drive | gain
  deriving DecidableEq

inductive Action | drive | gain | flow
  deriving DecidableEq

def net : Net Place Action where
  pre
    | .drive, .drive => 1
    | .gain, .gain => 1
    | _, _ => 0
  post _ _ := 0
  initial _ := 1

structure Physical where
  content : ℚ
  drive : ℚ
  gain : ℚ
  deriving DecidableEq

def initial : Physical := ⟨0, 0, 1⟩

def update (_ : Place → ℕ) (x : Physical) : Action → Physical
  | .drive => { x with drive := 1 }
  | .gain => { x with gain := 1 / 2 }
  | .flow => { x with content := (x.content + x.drive) / 2 }

def observe (x : Physical) : ℚ := x.gain * x.content

def spent : Place → ℕ := fun _ => 0

def driven : Physical := ⟨1 / 2, 1, 1 / 2⟩
def delayed : Physical := ⟨0, 1, 1 / 2⟩

theorem drive_first :
    (coupled net update).Path [.drive, .flow, .gain] (net.initial, initial)
      (spent, driven) := by
  apply Spine.LTS.Path.cons (q := (fun | .drive => 0 | .gain => 1, ⟨0, 1, 1⟩))
  · refine ⟨?_, ?_⟩
    · intro p; cases p <;> decide
    · apply Prod.ext
      · funext p; cases p <;> rfl
      · norm_num [update, initial, driven, delayed]
  apply Spine.LTS.Path.cons (q := (fun | .drive => 0 | .gain => 1, ⟨1 / 2, 1, 1⟩))
  · refine ⟨?_, ?_⟩
    · intro p; cases p <;> decide
    · apply Prod.ext
      · funext p; cases p <;> rfl
      · norm_num [update, initial, driven, delayed]
  apply Spine.LTS.Path.cons (q := (spent, driven))
  · refine ⟨?_, ?_⟩
    · intro p; cases p <;> decide
    · apply Prod.ext
      · funext p; cases p <;> rfl
      · norm_num [update, initial, driven, delayed]
  exact .nil _

theorem gain_first :
    (coupled net update).Path [.gain, .flow, .drive] (net.initial, initial)
      (spent, delayed) := by
  apply Spine.LTS.Path.cons (q := (fun | .drive => 1 | .gain => 0, ⟨0, 0, 1 / 2⟩))
  · refine ⟨?_, ?_⟩
    · intro p; cases p <;> decide
    · apply Prod.ext
      · funext p; cases p <;> rfl
      · norm_num [update, initial, driven, delayed]
  apply Spine.LTS.Path.cons (q := (fun | .drive => 1 | .gain => 0, ⟨0, 0, 1 / 2⟩))
  · refine ⟨?_, ?_⟩
    · intro p; cases p <;> decide
    · apply Prod.ext
      · funext p; cases p <;> rfl
      · norm_num [update, initial, driven, delayed]
  apply Spine.LTS.Path.cons (q := (spent, delayed))
  · refine ⟨?_, ?_⟩
    · intro p; cases p <;> decide
    · apply Prod.ext
      · funext p; cases p <;> rfl
      · norm_num [update, initial, driven, delayed]
  exact .nil _

theorem timed_observations_differ :
    observe driven = 1 / 4 ∧ observe delayed = 0 ∧ observe driven ≠ observe delayed := by
  norm_num [observe, driven, delayed]

theorem instantaneous_updates_commute (m : Place → ℕ) (x : Physical) :
    update m (update m x .drive) .gain = update m (update m x .gain) .drive := rfl

/-- A finite episode can end while an unconsuming flow remains enabled. -/
theorem spent_not_terminal : ¬(system net).Terminal spent := by
  intro terminal
  exact (terminal_iff net spent).mp terminal .flow (by intro p; cases p <;> decide)

theorem consumed_drive_disabled : ¬Enabled net spent .drive := by
  intro enabled
  have h := enabled .drive
  change 1 ≤ 0 at h
  omega

/-- info: 'MinervaOrder.PetriNet.Samples.drive_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.drive_first
/-- info: 'MinervaOrder.PetriNet.Samples.gain_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.gain_first
/-- info: 'MinervaOrder.PetriNet.Samples.timed_observations_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.timed_observations_differ
/-- info: 'MinervaOrder.PetriNet.Samples.instantaneous_updates_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.instantaneous_updates_commute
/-- info: 'MinervaOrder.PetriNet.Samples.spent_not_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.spent_not_terminal
/-- info: 'MinervaOrder.PetriNet.Samples.consumed_drive_disabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.consumed_drive_disabled

end MinervaOrder.PetriNet.Samples
