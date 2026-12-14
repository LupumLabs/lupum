import Minerva.Petri.FiniteComposition

/-! Multiplicity, atomic reservation and shared initial values in finite events. -/

namespace Minerva.Petri.FiniteCompositionExamples

open MinervaOrder.PetriNet

def consume : Net Unit Unit := ⟨fun _ _ => 1, fun _ _ => 0, fun _ => 2⟩
def produce : Net Unit Unit := ⟨fun _ _ => 0, fun _ _ => 1, fun _ => 2⟩
def joint : Net Unit Unit := synchronizeAll (fun _ => 2) [consume, produce, consume]

/-- Equal rows from two participants still reserve two resources. -/
theorem duplicates_count : joint.pre () () = 2 ∧ joint.initial () = 2 := by
  decide

/-- Production inside the joint event cannot pay for a missing input token. -/
theorem same_event_output_cannot_fund_inputs : ¬Enabled joint (fun _ => 1) () := by
  intro enabled
  exact Nat.not_succ_le_self 1 (enabled ())

private theorem two_tokens_enable : Enabled joint (fun _ => 2) () := by
  intro p
  exact Nat.le_refl _

/-- Both inputs are reserved before the one output is published. -/
theorem reserved_event_returns_one_token :
    fire joint (fun _ => 2) () two_tokens_enable () = 1 := by
  rfl

end Minerva.Petri.FiniteCompositionExamples

/-- info: 'Minerva.Petri.FiniteCompositionExamples.duplicates_count' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.FiniteCompositionExamples.duplicates_count

/-- info: 'Minerva.Petri.FiniteCompositionExamples.same_event_output_cannot_fund_inputs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.FiniteCompositionExamples.same_event_output_cannot_fund_inputs

/-- info: 'Minerva.Petri.FiniteCompositionExamples.reserved_event_returns_one_token' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.FiniteCompositionExamples.reserved_event_returns_one_token
