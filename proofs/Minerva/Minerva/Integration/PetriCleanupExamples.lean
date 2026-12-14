import Minerva.Integration.PetriCleanup

/-! A reaped leader does not discharge descendant or output obligations. -/

namespace Minerva.Integration.PetriCleanup.Examples

open MinervaOrder.PetriNet

inductive Requirement
  | descendants | output
  deriving DecidableEq

private def cleanup : Place Requirement → ℕ
  | .cleaning | .live | .reaped | .pending _ => 1
  | _ => 0

private theorem cleanup_run : Runs net net.initial [.cancel, .reap] cleanup := by
  refine Runs.cons (N := net) (Action.cancel (R := Requirement))
    (by intro p; cases p <;> simp [net]) ?_
  refine Runs.cons (N := net) (Action.reap (R := Requirement))
    (by intro p; cases p <;> simp [fire, net]) ?_
  convert (Runs.nil (N := net) cleanup) using 1
  funext p
  cases p <;> simp [fire, net, cleanup]

private theorem cleanup_conserved : Conserved cleanup :=
  runs_conserved cleanup_run initial_conserved

private theorem settlement_enabled (r : Requirement) : Enabled net cleanup (.settle r) := by
  intro p
  cases p with
  | pending s => by_cases same : r = s <;> simp [net, cleanup, same]
  | _ => simp [net, cleanup]

theorem revoked_before_release :
    ∃ m, Runs (net (R := Requirement)) net.initial [.revoke] m ∧
      ¬Enabled net m .release := by
  have enabled : Enabled (net (R := Requirement)) net.initial .revoke := by
    intro p; cases p <;> simp [net]
  exact ⟨_, Runs.cons (Action.revoke (R := Requirement)) enabled (.nil _),
    revoked_blocks_release (fire_conserved initial_conserved enabled) (by simp [fire, net])⟩

theorem drain_reports_commute :
    ∃ m, Runs net cleanup [.settle Requirement.descendants, .settle .output] m ∧
      Runs net cleanup [.settle .output, .settle .descendants] m :=
  settlements_commute (by decide) (settlement_enabled _) (settlement_enabled _)

theorem descendant_drain_is_not_output_completion :
    ∃ m, Runs net net.initial [.cancel, .reap, .settle Requirement.descendants] m ∧
      m .reaped = 1 ∧ m (.settled .descendants) = 1 ∧ m (.pending .output) = 1 ∧
      ¬Enabled net m .complete := by
  have enabled := settlement_enabled Requirement.descendants
  exact ⟨_, cleanup_run.append (.cons _ enabled (.nil _)), rfl, rfl, rfl,
    pending_blocks_completion (fire_conserved cleanup_conserved enabled) .output
      (by simp [fire, net, cleanup])⟩

theorem retry_after_reap_cannot_signal :
    ∃ m, Runs net cleanup [.fail, .retry] m ∧ ¬Enabled net m .signal ∧
      m (.pending Requirement.descendants) = 1 ∧ m (.pending .output) = 1 := by
  have failed : Enabled net cleanup .fail := by intro p; cases p <;> simp [net, cleanup]
  have retry : Enabled net (fire net cleanup .fail failed) .retry := by
    intro p; cases p <;> simp [fire, net, cleanup]
  have run := Runs.cons (Action.fail (R := Requirement)) failed (.cons .retry retry (.nil _))
  exact ⟨_, run, no_signal_after_reap run cleanup_conserved (by decide), rfl, rfl⟩

private theorem retry_run : Runs net cleanup [.fail, .retry] cleanup := by
  have failed : Enabled net cleanup .fail := by intro p; cases p <;> simp [net, cleanup]
  have retry : Enabled net (fire net cleanup .fail failed) .retry := by
    intro p; cases p <;> simp [fire, net, cleanup]
  refine Runs.cons (Action.fail (R := Requirement)) failed
    (Runs.cons (Action.retry (R := Requirement)) retry ?_)
  convert (Runs.nil (N := net) cleanup) using 1
  funext p
  cases p <;> simp [fire, net, cleanup]

private def ready : Place Requirement → ℕ
  | .cleaning | .live | .reaped | .settled _ => 1
  | _ => 0

private theorem ready_run :
    Runs net cleanup [.settle Requirement.descendants, .settle .output] ready := by
  have descendants := settlement_enabled Requirement.descendants
  let drained := fire net cleanup (.settle Requirement.descendants) descendants
  have output : Enabled net drained (.settle Requirement.output) := by
    intro p
    cases p with
    | pending r => cases r <;> simp [drained, fire, net, cleanup]
    | _ => simp [drained, fire, net, cleanup]
  refine .cons _ descendants (.cons _ output ?_)
  convert (Runs.nil (N := net) ready) using 1
  funext p
  cases p with
  | pending r | settled r => cases r <;> simp [fire, net, cleanup, ready]
  | _ => simp [fire, net, cleanup, ready]

theorem complete_after_retry :
    ∃ m, Runs net cleanup [.fail, .retry, .settle Requirement.descendants,
      .settle .output, .complete] m ∧ m .completed = 1 := by
  have complete : Enabled net ready .complete := by intro p; cases p <;> simp [net, ready]
  exact ⟨_, retry_run.append (ready_run.append
    (Runs.cons (Action.complete (R := Requirement)) complete (.nil _))), rfl⟩

end Minerva.Integration.PetriCleanup.Examples

/-- info: 'Minerva.Integration.PetriCleanup.Examples.revoked_before_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.Examples.revoked_before_release

/-- info: 'Minerva.Integration.PetriCleanup.Examples.drain_reports_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.Examples.drain_reports_commute

/-- info: 'Minerva.Integration.PetriCleanup.Examples.descendant_drain_is_not_output_completion' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.Examples.descendant_drain_is_not_output_completion

/-- info: 'Minerva.Integration.PetriCleanup.Examples.retry_after_reap_cannot_signal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.Examples.retry_after_reap_cannot_signal

/-- info: 'Minerva.Integration.PetriCleanup.Examples.complete_after_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.Examples.complete_after_retry
