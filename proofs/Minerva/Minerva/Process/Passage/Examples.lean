import Minerva.Process.Passage.Basic

/-! Protocol-boundary regressions. These are semantic witnesses, not Mary source proofs. -/

namespace Minerva.Process.Passage.Examples

open MinervaOrder.Spine

private def stopped : LTS Unit Unit := ⟨fun _ _ _ => False⟩
private def liveNet : LTS Unit Unit := ⟨fun _ _ _ => True⟩
private def success (_ : Unit) : Option Nat := some 7
private def rejection (_ : Unit) : Option Nat := none
private def receive (_ : Nat) : Bool := false
private def receiver : LTS Bool Unit := ⟨fun s _ t => s = false ∧ t = true⟩

/-- A completed invocation may hand off while its underlying token net can still step. -/
theorem completed_with_live_net :
    ¬liveNet.Terminal () ∧
      (system stopped receiver success receive).step (.upstream ()) .handoff
        (.downstream () 7 false) := by
  exact ⟨fun h => h () () trivial, .handoff (fun _ _ h => h) rfl⟩

/-- Equal terminal transition behavior alone does not justify passage replacement. -/
theorem acceptance_distinguishes_terminal_senders :
    Bisimulation stopped stopped Eq ∧
      ¬∃ relation, Bisimulation (system stopped receiver success receive)
        (system stopped receiver rejection receive) relation ∧
        relation (.upstream ()) (.upstream ()) := by
  refine ⟨bisimulation_eq stopped, ?_⟩
  rintro ⟨relation, h, related⟩
  have rejected : (system stopped receiver rejection receive).Terminal (.upstream ()) :=
    (upstream_terminal_iff ()).mpr ⟨fun _ _ h => h, rfl⟩
  have accepted := (h.terminal_iff related).mpr rejected
  exact accepted _ _ completed_with_live_net.2

/-- A receiver ending in failure still carries the original sender and accepted payload. -/
theorem receiver_failure_retains_sender :
    (system stopped receiver success receive).Reach (.upstream ()) (.downstream () 7 true) ∧
      (system stopped receiver success receive).Terminal (.downstream () 7 true) ∧
      observe (fun _ : Unit => 23) (fun failed : Bool => failed) (.downstream () 7 true) =
        Sum.inr (23, 7, true) := by
  refine ⟨(reach_downstream_iff () () 7 true).mpr ?_, ?_, rfl⟩
  · exact ⟨.refl _ _, fun _ _ h => h, rfl, .single (a := ()) ⟨rfl, rfl⟩⟩
  · apply (downstream_terminal_iff () 7 true).mpr
    intro a t h
    cases h.1

end Minerva.Process.Passage.Examples

/-- info: 'Minerva.Process.Passage.Examples.completed_with_live_net' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Passage.Examples.completed_with_live_net
/-- info: 'Minerva.Process.Passage.Examples.acceptance_distinguishes_terminal_senders' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Passage.Examples.acceptance_distinguishes_terminal_senders
/-- info: 'Minerva.Process.Passage.Examples.receiver_failure_retains_sender' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Passage.Examples.receiver_failure_retains_sender
