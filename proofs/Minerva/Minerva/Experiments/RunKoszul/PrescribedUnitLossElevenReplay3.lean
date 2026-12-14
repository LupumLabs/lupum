import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenReplay2

/-! Kernel replay for the profiles with six even names, four threes and a one. -/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked_entries_3 (i : Fin 7) :
    checkEntry elevenNameCertificateData[(15 + i.val)]! = true := by
  fin_cases i <;> unfold checkEntry <;>
    change Deletion.check targetAt 65536 _ _ = true <;> checked_deletion_replay

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion
