import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenRelaxation
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionMasks

/-!
# Six-name targets for the ten-name deletion checker

Target indices name six-element masks in increasing numeric order. The
packed table puts the zero index at the least significant ten bits.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

private def packedTargets : Nat :=
  0xfc3e8f93e2f87d8f53d2f47ccf2bc9f1bc5f0fb8ed3b2ec7aceaba9e9ba5e8f9ce6b99e5b95e4f8ee378be1f78dd372dc76cdab69d9b65d8f5cd6b59d5b55d4f4ed374bd1f3cceb39cdb35ccf2ecb72bc9f1ec771bc5f0fbe2f4bcaf1bb2eaba6e6b96e3b72dab66d6b56d3b3acdb2ec7af2baae6b6ad6b3abaadaaea7a7a9da6e97a3e7c9ea799da759ce6e9b66b99e5e9765b95e4f8fa3d8ee378be1f7e1f47c9f17b1ea7a5e6795e3771da765d6755d3739cd72dc76f1ba6e5b66d5b36b9ad6ada76799d66d9763d7c5e9795d9755cd6e5b56b59d5e5755b55d4f4f93d4ed374bd1f3f0fa3e4f63d4f33b8ed3ace7378dd36cd733cbe2f4bb2dcaf27c7e1f47b1dc6f17c3f

/-- Look up a target in the order used by the certificate producer. -/
def targetAt (index : Nat) : Option Nat :=
  if index < 210 then some ((packedTargets >>> (10 * index)) % 1024) else none

/-- The table lists every ten-bit mask with six set bits, in increasing order. -/
theorem targets_in_order :
    (List.range 210).map (fun i => (targetAt i).getD 0) =
      (List.range 1024).filter (fun m => (List.range 10).countP (fun i => m.testBit i) == 6) := by
  decide +kernel

/-- Every successful lookup yields a six-name target. -/
theorem targetAt_valid {index mask : Nat} (found : targetAt index = some mask) :
    (decodeMask mask).card = 6 := by
  have bound : index < 210 := by
    by_contra! invalid
    simp [targetAt, Nat.not_lt_of_ge invalid] at found
  have member : mask ∈ (List.range 210).map (fun i => (targetAt i).getD 0) :=
    List.mem_map.mpr ⟨index, List.mem_range.mpr bound, by simp [found]⟩
  rw [targets_in_order] at member
  exact (Deletion.decodeMask_card_eq_bitCount (names := 10) mask).trans (beq_iff_eq.mp (List.mem_filter.mp member).2)

example : targetAt 210 = none := by decide

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.targets_in_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.targets_in_order

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.targetAt_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.targetAt_valid
