import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenRelaxation
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionMasks

/-!
# Seven-name targets for the eleven-name deletion checker

Target indices name seven-element masks in increasing numeric order. The
packed table puts the zero index at the least significant eleven bits.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

private def packedTargets : Nat :=
  0x3f87e8fc9f8bf0fd8fa9f4be8fccf95f27e37c5f87ee3da7b2f63eb3d57a9f4de97d1f9cf35e67cb795f27e3bc6f8bf0fde3ba772ee3db3b5769ecdd97b1f5ceb5d67ab755ea7d3ba6f4be8fcf39d739e6dcd799f2ee5bcaf93f1ee3bc6f8bf0fdf1bd3796f1dd9bab74ee6dcbb8f6e6dadb3b5b6aed3d9db3765ec7d79aeb5ceb6d6bacf576add57a9f4f69dd37a5f47e7ccf59e73b675ce79bb36e6bccf97b2ee5bcaf93f1f63dc778df17e1fbf17d2f95f1bd97aaf4de6bcb78eee5dabb375aeadd3b9d736e5dc7b796eadcdb6b6b6ced75adb5769ecf59db3765ec7d7caf55e6bb575ae75bab6d6bacf57aaed5baaf53e9f53da774de97d1f9f93ea7ccf69eb3ce774ed9d739e6f4dd9b735e67cbe97b2ee5bcaf93f1fa3ec7b8ef1be2fc3f7f0fd1f93f17d8fa9f4be67caf8dee3da7b2f59eabd379cf35e5bc7778ee9dcbb676aecdd73ad756e9dcf39d736e5dc7b7c6f4de5bb3756e6db9b6b6b6ced79aeb5b6aed3d9f33d676cdd97b1f5f8be97caf65eabcd772ed5d6b9d6f2dd5b6b5d67abe57aaed5baaf53e9f93ea7b4ee9bd2fa3f3f87e8fc9f63ea7ccf71ed3d679cef1dd3b675ce79be37a6ecdb9af33e5f8be97b2ee5bcaf93f1fc3f47d8f71de37c5f87f

/-- Look up a target in the order used by the certificate producer. -/
def targetAt (index : Nat) : Option Nat :=
  if index < 330 then some ((packedTargets >>> (11 * index)) % 2048) else none

/-- The table lists every eleven-bit mask with seven set bits, in increasing order. -/
theorem targets_in_order :
    (List.range 330).map (fun i => (targetAt i).getD 0) =
      (List.range 2048).filter (fun m => (List.range 11).countP (fun i => m.testBit i) == 7) := by
  decide +kernel

/-- Every successful lookup yields a seven-name target. -/
theorem targetAt_valid {index mask : Nat} (found : targetAt index = some mask) :
    (decodeMask mask).card = 7 := by
  have bound : index < 330 := by
    by_contra! invalid
    simp [targetAt, Nat.not_lt_of_ge invalid] at found
  have member : mask ∈ (List.range 330).map (fun i => (targetAt i).getD 0) :=
    List.mem_map.mpr ⟨index, List.mem_range.mpr bound, by simp [found]⟩
  rw [targets_in_order] at member
  exact (Deletion.decodeMask_card_eq_bitCount (names := 11) mask).trans (beq_iff_eq.mp (List.mem_filter.mp member).2)

example : targetAt 256 = some 1777 := by decide

example : targetAt 329 = some 2032 := by decide

example : targetAt 330 = none := by decide

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.targets_in_order' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.targets_in_order

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.targetAt_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.targetAt_valid
