import Minerva.Petri.Alignment
import Mathlib.Data.Fintype.Basic

/-! Place permutation, absent contributions, and interference through a shared place. -/

namespace Minerva.Petri.AlignmentExamples

open MinervaOrder.PetriNet

def reversed : Bool ↪ Fin 3 := ⟨fun b => if b then 0 else 2, by decide⟩

theorem mapped_rows_preserve_private_gap :
    extendRow reversed (fun b => if b then 1 else 2) 0 = 1 ∧
    extendRow reversed (fun b => if b then 1 else 2) 1 = 0 ∧
    extendRow reversed (fun b => if b then 1 else 2) 2 = 2 := by
  decide

def consume : Net Unit Unit := ⟨fun _ _ => 1, fun _ _ => 0, fun _ => 1⟩

def absent : Net Unit Unit :=
  align (fun _ => 1) (Function.Embedding.refl Unit) (fun _ => none) consume

theorem absent_needs_no_reservation : Enabled absent (fun _ => 0) () := by
  intro p
  exact Nat.zero_le _

def shared : Net Unit Unit := synchronize (fun _ => 1) absent consume

private theorem shared_enabled : Enabled shared (fun _ => 1) () := by
  intro p
  exact Nat.le_refl _

/-- Skipping an event is not a guarantee that a shared local view stays unchanged. -/
theorem absent_component_observes_shared_change :
    absent.pre () () = 0 ∧ absent.post () () = 0 ∧
    fire shared (fun _ => 1) () shared_enabled () = 0 := by
  decide

end Minerva.Petri.AlignmentExamples

/-- info: 'Minerva.Petri.AlignmentExamples.mapped_rows_preserve_private_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.AlignmentExamples.mapped_rows_preserve_private_gap
/-- info: 'Minerva.Petri.AlignmentExamples.absent_needs_no_reservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.AlignmentExamples.absent_needs_no_reservation
/-- info: 'Minerva.Petri.AlignmentExamples.absent_component_observes_shared_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.AlignmentExamples.absent_component_observes_shared_change
