import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenReplay1

/-! Kernel replay for the profiles with six even names and five threes. -/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked_entries_2 (i : Fin 7) :
    checkEntry elevenNameCertificateData[(8 + i.val)]! = true := by
  fin_cases i <;> unfold checkEntry <;>
    change Deletion.check targetAt 65536 _ _ = true <;> checked_deletion_replay

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion
