import Minerva.Integration.PetriCleanupCustody

/-! A returned worker can finish; a failed protocol must explicitly retry. -/

namespace Minerva.Integration.PetriCleanupCustody.Examples

open MinervaOrder.PetriNet Minerva.Integration.PetriCleanup

private def cleaning : Place Unit → ℕ
  | .cleaning | .live | .unreaped | .pending _ => 1
  | _ => 0

private theorem cancel_step :
    Step (initial : State Unit) (.protocol .cancel) ⟨cleaning, .invocation⟩ := by
  have enabled : Enabled (net (R := Unit)) net.initial .cancel := by
    intro p; cases p <;> simp [net]
  have equation : fire net net.initial (.cancel : Action Unit) enabled = cleaning := by
    funext p; cases p <;> simp [fire, net, cleaning]
  simpa only [equation, initial] using Step.protocol net.initial .invocation .cancel enabled

theorem returned_worker_completes :
    ∃ target : State Unit,
      Trace initial [.protocol .cancel, .retain, .protocol .signal, .protocol .reap,
        .protocol (.settle ()), .protocol .complete] target ∧
      target.custody = .residual ∧ target.marking .completed = 1 := by
  have signal : Enabled net cleaning .signal := by
    intro p; cases p <;> simp [net, cleaning]
  let signalled := fire net cleaning .signal signal
  have reap : Enabled net signalled .reap := by
    intro p; cases p <;> simp [signalled, fire, net, cleaning]
  let reaped := fire net signalled .reap reap
  have settle : Enabled net reaped (.settle ()) := by
    intro p
    cases p with
    | pending r => cases r; simp [reaped, signalled, fire, net, cleaning]
    | _ => simp [reaped, signalled, fire, net, cleaning]
  let settled := fire net reaped (.settle ()) settle
  have complete : Enabled net settled .complete := by
    intro p
    cases p with
    | settled r => cases r; simp [settled, reaped, signalled, fire, net, cleaning]
    | _ => simp [settled, reaped, signalled, fire, net, cleaning]
  exact ⟨_, .cons cancel_step (.cons (.retain _) (.cons (.protocol _ _ _ signal)
    (.cons (.protocol _ _ _ reap) (.cons (.protocol _ _ _ settle)
      (.cons (.protocol _ _ _ complete) (.nil _)))))), rfl, rfl⟩

theorem collecting_failure_does_not_retry :
    ∃ failed collected : State Unit,
      Trace initial [.protocol .cancel, .protocol .fail, .retain] failed ∧
      Step failed .collect collected ∧ collected.custody = .invocation ∧
      collected.marking .retained = 1 ∧
      ∀ target, ¬Step collected (.protocol .signal) target ∧
        ¬Step collected (.protocol .reap) target ∧
        ¬Step collected (.protocol .complete) target := by
  have fail : Enabled net cleaning .fail := by
    intro p; cases p <;> simp [net, cleaning]
  let failed := fire net cleaning .fail fail
  have conservedCleaning : Conserved cleaning :=
    (Trace.cons cancel_step (.nil _)).conserved initial_conserved
  have conserved : Conserved failed := fire_conserved conservedCleaning fail
  refine ⟨⟨failed, .residual⟩, ⟨failed, .invocation⟩,
    .cons cancel_step (.cons (.protocol _ _ _ fail) (.cons (.retain _) (.nil _))),
    .collect _, rfl, rfl, ?_⟩
  intro target
  have retained : 1 ≤ failed .retained := by simp [failed, fire, net, cleaning]
  exact ⟨retained_blocks_active conserved retained rfl,
    retained_blocks_active conserved retained rfl,
    retained_blocks_active conserved retained rfl⟩

end Minerva.Integration.PetriCleanupCustody.Examples

/-- info: 'Minerva.Integration.PetriCleanupCustody.Examples.returned_worker_completes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Examples.returned_worker_completes

/-- info: 'Minerva.Integration.PetriCleanupCustody.Examples.collecting_failure_does_not_retry' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupCustody.Examples.collecting_failure_does_not_retry
