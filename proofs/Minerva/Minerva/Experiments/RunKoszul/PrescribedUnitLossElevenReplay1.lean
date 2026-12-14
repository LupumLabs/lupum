import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenEntries
-- Start the eleven-name replay after the ten-name replay finishes.
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenVerified

/-! Kernel replay for the profiles with seven even names and four threes. -/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem checked_entries_1 (i : Fin 8) :
    checkEntry elevenNameCertificateData[i.val]! = true := by
  fin_cases i <;> unfold checkEntry <;>
    change Deletion.check targetAt 65536 _ _ = true <;> checked_deletion_replay

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion
