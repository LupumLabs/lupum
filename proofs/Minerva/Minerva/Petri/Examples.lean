import Minerva.Petri.Synchronization

/-! Counterexamples separating joint reservation, local readiness and serial runs. -/

namespace Minerva.Petri.Examples

open MinervaOrder.PetriNet

def consume : Net Unit Unit := ⟨fun _ _ => 1, fun _ _ => 0, fun _ => 1⟩
def produce : Net Unit Unit := ⟨fun _ _ => 0, fun _ _ => 1, fun _ => 0⟩

theorem individually_enabled : Enabled consume (fun _ => 1) () := by
  intro p
  exact Nat.le_refl _

theorem one_token_not_two_reservations :
    ¬Enabled (synchronize (fun _ => 1) consume consume) (fun _ => 1) () := by
  intro enabled
  have impossible := enabled ()
  exact Nat.not_succ_le_self 1 impossible

theorem serial_production_can_fund_consumption :
    ∃ h : Enabled produce (fun _ => 0) (),
      Enabled consume (fire produce (fun _ => 0) () h) () := by
  refine ⟨fun _ => Nat.le_refl _, ?_⟩
  intro p
  simp [consume, produce, fire]

theorem simultaneous_production_cannot_fund_consumption :
    ¬Enabled (synchronize (fun _ => 0) produce consume) (fun _ => 0) () := by
  intro enabled
  have impossible := enabled ()
  exact Nat.not_succ_le_self 0 impossible

end Minerva.Petri.Examples

/-- info: 'Minerva.Petri.Examples.individually_enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.Examples.individually_enabled

/-- info: 'Minerva.Petri.Examples.one_token_not_two_reservations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.Examples.one_token_not_two_reservations

/-- info: 'Minerva.Petri.Examples.serial_production_can_fund_consumption' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.Examples.serial_production_can_fund_consumption

/-- info: 'Minerva.Petri.Examples.simultaneous_production_cannot_fund_consumption' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.Examples.simultaneous_production_cannot_fund_consumption
