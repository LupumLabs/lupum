import Minerva.Integration.PetriAdmission

/-! Setup reports for one attempt. Their native execution order is not modeled. -/

namespace Minerva.Integration.PetriAdmission.Examples

open MinervaOrder.PetriNet

inductive Requirement
  | containment
  | budgets
  | watcherSetup
  | input
  | output
  deriving DecidableEq

def allReady : Place Requirement → ℕ
  | .ready _ | .undecided => 1
  | _ => 0

private theorem initially_enabled (r : Requirement) :
    Enabled net net.initial (.acknowledge r) := by
  intro p
  cases p with
  | pending s => by_cases same : s = r <;> simp [net, same]
  | ready | undecided | released | cancelled => simp [net]

theorem startup_requires_acknowledgements :
    ¬Enabled (net (R := Requirement)) net.initial .release := by
  intro enabled
  have missing := enabled (.ready .watcherSetup)
  simp [net] at missing

theorem independent_setup_orders :
    ∃ m, Runs net net.initial [.acknowledge Requirement.input, .acknowledge .output] m ∧
      Runs net net.initial [.acknowledge .output, .acknowledge .input] m :=
  acknowledgements_commute (by decide) (initially_enabled _) (initially_enabled _)

theorem all_ready_reachable : Reachable net allReady := by
  refine ⟨[.acknowledge .containment, .acknowledge .budgets,
    .acknowledge .watcherSetup, .acknowledge .input, .acknowledge .output], ?_⟩
  refine .cons (Action.acknowledge Requirement.containment) (initially_enabled _) ?_
  refine .cons (Action.acknowledge Requirement.budgets) ?_ ?_
  · intro p; cases p with
    | pending r => cases r <;> simp [fire, net]
    | ready | undecided | released | cancelled => simp [fire, net]
  refine .cons (Action.acknowledge Requirement.watcherSetup) ?_ ?_
  · intro p; cases p with
    | pending r => cases r <;> simp [fire, net]
    | ready | undecided | released | cancelled => simp [fire, net]
  refine .cons (Action.acknowledge Requirement.input) ?_ ?_
  · intro p; cases p with
    | pending r => cases r <;> simp [fire, net]
    | ready | undecided | released | cancelled => simp [fire, net]
  refine .cons (Action.acknowledge Requirement.output) ?_ ?_
  · intro p; cases p with
    | pending r => cases r <;> simp [fire, net]
    | ready | undecided | released | cancelled => simp [fire, net]
  convert (Runs.nil (N := (net (R := Requirement))) allReady) using 1
  funext p
  cases p with
  | pending r | ready r => cases r <;> simp [fire, net, allReady]
  | undecided | released | cancelled => simp [fire, net, allReady]

theorem ready_decisions_conflict :
    Enabled net allReady .release ∧ Enabled net allReady .cancel ∧
      ¬JointlyEnabled net allReady .release .cancel :=
  ⟨(release_enabled_iff _).mpr ⟨by decide, fun _ => Nat.le_refl _⟩,
   (cancel_enabled_iff _).mpr (by decide), decisions_not_joint all_ready_reachable⟩

/-- Late setup reports remain possible after cancellation, without reopening release. -/
theorem cancellation_with_late_acknowledgement :
    ∃ m, Runs net net.initial [.cancel, .acknowledge Requirement.watcherSetup] m ∧
      ¬Enabled net m .release ∧ ¬Enabled net m .cancel := by
  have cancelled : Enabled (net (R := Requirement)) net.initial .cancel :=
    (cancel_enabled_iff _).mpr (by decide)
  have late : Enabled net (fire net net.initial .cancel cancelled)
      (.acknowledge Requirement.watcherSetup) := by
    intro p
    cases p with
    | pending r => cases r <;> simp [fire, net]
    | ready | undecided | released | cancelled => simp [fire, net]
  let tail := Runs.cons (Action.acknowledge Requirement.watcherSetup) late (.nil _)
  exact ⟨_, Runs.cons (Action.cancel (R := Requirement)) cancelled tail,
    decision_excludes_later initial_conserved (Or.inr rfl) cancelled tail⟩

end Minerva.Integration.PetriAdmission.Examples

/-- info: 'Minerva.Integration.PetriAdmission.Examples.startup_requires_acknowledgements' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.Examples.startup_requires_acknowledgements

/-- info: 'Minerva.Integration.PetriAdmission.Examples.independent_setup_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.Examples.independent_setup_orders

/-- info: 'Minerva.Integration.PetriAdmission.Examples.all_ready_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.Examples.all_ready_reachable

/-- info: 'Minerva.Integration.PetriAdmission.Examples.ready_decisions_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.Examples.ready_decisions_conflict

/-- info: 'Minerva.Integration.PetriAdmission.Examples.cancellation_with_late_acknowledgement' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.Examples.cancellation_with_late_acknowledgement
