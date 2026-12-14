import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenReplay6

/-! Kernel replay for the profiles with five even names, four threes, a one and a five. -/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked_entries_7 (i : Fin 6) :
    checkEntry elevenNameCertificateData[(47 + i.val)]! = true := by
  fin_cases i <;> unfold checkEntry <;>
    change Deletion.check targetAt 65536 _ _ = true <;> checked_deletion_replay

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion
