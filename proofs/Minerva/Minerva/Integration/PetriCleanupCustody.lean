import Minerva.Integration.PetriCleanup

/-!
# Residual custody without protocol failure

Returning an in-flight owner changes its custodian, not its protocol phase.
Only protocol actions change the marking. This envelope proves that separation;
it does not model native owners, worker dispatch, loss, or provider evidence.
-/

namespace Minerva.Integration.PetriCleanupCustody

open MinervaOrder.PetriNet Minerva.Integration.PetriCleanup

inductive Custody
  | invocation | residual
  deriving DecidableEq

structure State (R : Type*) where
  marking : Place R → ℕ
  custody : Custody

inductive Event (R : Type*)
  | retain | collect
  | protocol (action : Action R)

variable {R : Type*} [DecidableEq R]

def initial : State R := ⟨net.initial, .invocation⟩

def observations : List (Event R) → List (Action R)
  | [] => []
  | .retain :: events | .collect :: events => observations events
  | .protocol action :: events => action :: observations events

inductive Step : State R → Event R → State R → Prop
  | retain (m : Place R → ℕ) : Step ⟨m, .invocation⟩ .retain ⟨m, .residual⟩
  | collect (m : Place R → ℕ) : Step ⟨m, .residual⟩ .collect ⟨m, .invocation⟩
  | protocol (m : Place R → ℕ) (custody : Custody) (action : Action R)
      (enabled : Enabled net m action) :
      Step ⟨m, custody⟩ (.protocol action) ⟨fire net m action enabled, custody⟩

inductive Trace : State R → List (Event R) → State R → Prop
  | nil (s : State R) : Trace s [] s
  | cons {s t u : State R} {event : Event R} {events : List (Event R)}
      (head : Step s event t) (tail : Trace t events u) : Trace s (event :: events) u

theorem Trace.project {s t : State R} {events : List (Event R)}
    (trace : Trace s events t) : Runs net s.marking (observations events) t.marking := by
  induction trace with
  | nil s => exact .nil s.marking
  | cons head tail ih =>
    cases head with
    | retain | collect => exact ih
    | protocol m custody action enabled => exact .cons action enabled ih

theorem Trace.lift {m n : Place R → ℕ} {actions : List (Action R)}
    (run : Runs net m actions n) (custody : Custody) :
    Trace ⟨m, custody⟩ (actions.map Event.protocol) ⟨n, custody⟩ := by
  induction run with
  | nil m => exact .nil _
  | cons action enabled tail ih => exact .cons (.protocol _ _ action enabled) ih

theorem Trace.conserved {s t : State R} {events : List (Event R)}
    (trace : Trace s events t) (conserved : Conserved s.marking) : Conserved t.marking :=
  runs_conserved trace.project conserved

theorem Trace.reachable {t : State R} {events : List (Event R)}
    (trace : Trace initial events t) : Reachable net t.marking :=
  ⟨observations events, trace.project⟩

theorem Trace.completed_requires {t : State R} {events : List (Event R)}
    (trace : Trace initial events t) (completed : 1 ≤ t.marking .completed) :
    t.marking .unreaped = 0 ∧ t.marking .reaped = 1 ∧
      ∀ r, t.marking (.pending r) = 0 ∧ t.marking (.settled r) = 1 :=
  PetriCleanup.completed_requires trace.reachable completed

theorem Step.retain_marking {s t : State R} (step : Step s .retain t) :
    t.marking = s.marking := by cases step; rfl

theorem Step.protocol_enabled {s t : State R} {action : Action R}
    (step : Step s (.protocol action) t) : Enabled net s.marking action := by
  cases step with
  | protocol _ _ _ enabled => exact enabled

/-- Custody cannot bypass a consumed cleaning token, including after failure. -/
theorem retained_blocks_active {s t : State R} {action : Action R}
    (conserved : Conserved s.marking) (retained : 1 ≤ s.marking .retained)
    (active : net.pre .cleaning action = 1) : ¬Step s (.protocol action) t := by
  intro step
  have cleaning := step.protocol_enabled .cleaning
  rw [active] at cleaning
  have phase := conserved.phase
  omega

theorem Trace.no_signal_after_reap {s t u : State R} {events : List (Event R)}
    (trace : Trace s events t) (conserved : Conserved s.marking)
    (reaped : 1 ≤ s.marking .reaped) : ¬Step t (.protocol .signal) u := by
  intro step
  exact PetriCleanup.no_signal_after_reap trace.project conserved reaped step.protocol_enabled

end Minerva.Integration.PetriCleanupCustody

/-- info: 'Minerva.Integration.PetriCleanupCustody.Trace.project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Trace.project

/-- info: 'Minerva.Integration.PetriCleanupCustody.Trace.lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Trace.lift

/-- info: 'Minerva.Integration.PetriCleanupCustody.Trace.conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Trace.conserved

/-- info: 'Minerva.Integration.PetriCleanupCustody.Trace.reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Trace.reachable

/-- info: 'Minerva.Integration.PetriCleanupCustody.Trace.completed_requires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Trace.completed_requires

/-- info: 'Minerva.Integration.PetriCleanupCustody.Step.retain_marking' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Step.retain_marking

/-- info: 'Minerva.Integration.PetriCleanupCustody.Step.protocol_enabled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Step.protocol_enabled

/-- info: 'Minerva.Integration.PetriCleanupCustody.retained_blocks_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.retained_blocks_active

/-- info: 'Minerva.Integration.PetriCleanupCustody.Trace.no_signal_after_reap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Trace.no_signal_after_reap
