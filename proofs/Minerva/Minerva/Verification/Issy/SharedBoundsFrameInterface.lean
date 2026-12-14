import Minerva.Verification.Issy.SharedBoundsFrame

/-! Small interface lemmas over the already sealed eight-world frame.
    They add no carriers, valuation, frame, or formula semantics. -/

set_option maxRecDepth 1024
set_option maxHeartbeats 1000000

namespace Minerva.Verification.Issy.SharedBoundsFrameInterface

open Minerva.Verification.Issy.SharedBoundsFrame
open MinervaOrder.Intuitionistic.Finite

/-- The existing two atom readbacks and residual distinguish the eight worlds. -/
theorem world_eq_of_d5_profile (source target : World)
    (sameP : d5P source = d5P target)
    (sameQ : d5Q source = d5Q target)
    (sameResidual : d5Residual source = d5Residual target) : source = target := by
  fin_cases source <;> fin_cases target <;>
    simp_all [d5P, d5Q, d5Residual, Intuit.Model.value, observerModel, observerFrame]

/-- The stored residual never exceeds the count of false selected atoms. -/
theorem d5Residual_le_missing_atoms (world : World) :
    d5Residual world ≤
      (if d5P world = false then 1 else 0) +
      (if d5Q world = false then 1 else 0) := by
  fin_cases world <;>
    simp [d5P, d5Q, d5Residual, Intuit.Model.value, observerModel, observerFrame]

/-- The finite preorder is exactly the existing D5 future relation. -/
theorem finite_world_le_iff_d5Future (source target : World) :
    (⟨source⟩ : World finiteFrame) ≤ ⟨target⟩ ↔ d5Future source target := by
  change Intuit.Frame.access observerFrame source.val target.val = true ↔ _
  exact observerFrame_matches_d5 source target

/-- Existing finite evaluation reads atom P from the existing Intuit model. -/
theorem d5P_readback (world : World) :
    d5P world = true ↔ finiteModel.semantic.Forces ⟨world⟩ (.atom (0 : Fin 2)) := by
  change finiteModel.evaluate (.atom (0 : Fin 2)) world = true ↔ _
  exact finiteModel.evaluate_iff_forces (.atom (0 : Fin 2)) world

/-- Existing finite evaluation reads atom Q from the existing Intuit model. -/
theorem d5Q_readback (world : World) :
    d5Q world = true ↔ finiteModel.semantic.Forces ⟨world⟩ (.atom (1 : Fin 2)) := by
  change finiteModel.evaluate (.atom (1 : Fin 2)) world = true ↔ _
  exact finiteModel.evaluate_iff_forces (.atom (1 : Fin 2)) world

end Minerva.Verification.Issy.SharedBoundsFrameInterface

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrameInterface.world_eq_of_d5_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrameInterface.world_eq_of_d5_profile

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrameInterface.d5Residual_le_missing_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrameInterface.d5Residual_le_missing_atoms

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrameInterface.finite_world_le_iff_d5Future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrameInterface.finite_world_le_iff_d5Future

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrameInterface.d5P_readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrameInterface.d5P_readback

/-- info: 'Minerva.Verification.Issy.SharedBoundsFrameInterface.d5Q_readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFrameInterface.d5Q_readback
