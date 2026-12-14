import MinervaOrder.DependentEquiv
import MinervaOrder.FutureEvidenceReturnBaseChangeExamples

/-! First-stage symmetry need not lift through a witness-dependent payload family. -/

namespace MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

def swapWitness : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

theorem swap_projection (n : Fin 3) : ((swapWitness n).val != 0) = (n.val != 0) := by
  exact (by decide : ∀ n : Fin 3, ((swapWitness n).val != 0) = (n.val != 0)) n

theorem swap_choose {C : Type} [Category.{0} C] {c d : C} (a : Bool) (f : c ⟶ d)
    (n : Fin 3) :
    swapWitness n ∈ (choose.map.app c a).app f ↔ n ∈ (choose.map.app c a).app f := by
  rw [choose, mem_enumerate, mem_enumerate]
  change ((swapWitness n).val != 0) = a ↔ (n.val != 0) = a
  rw [swap_projection]

theorem no_payload_lift :
    ¬ ∃ e : Payload ≃ Payload, ∀ p, (e p).1 = swapWitness p.1 := by
  rintro ⟨e, over⟩
  have same := DependentEquiv.card_eq swapWitness e over 1
  exact (by decide : Fintype.card (Fin ((1 : Fin 3).val + 1)) ≠
    Fintype.card (Fin ((swapWitness 1).val + 1))) same

/-- Uniform payloads admit the lift that the varying finite fibers obstruct. -/
def uniformLift (B : Type) : (Σ _ : Fin 3, B) ≃ (Σ _ : Fin 3, B) :=
  DependentEquiv.lift swapWitness (fun _ => Equiv.refl B)

theorem uniformLift_apply {B : Type} (p : Σ _ : Fin 3, B) :
    uniformLift B p = ⟨swapWitness p.1, p.2⟩ := rfl

end MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.swapWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.swapWitness

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.swap_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.swap_projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.swap_choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.swap_choose

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.no_payload_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.no_payload_lift

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.uniformLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.uniformLift

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.uniformLift_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.uniformLift_apply
