import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenCertificateData
import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenChecker
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionReplay
import Mathlib.Tactic.FinCases

/-!
# Check a keyed eleven-name certificate

The weights for replay come from the data row. The corpus theorem checks its
raw keys against the independently enumerated canonical profiles.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/-- Interpret the raw weight key and replay its certificate. -/
def checkEntry (entry : List Nat × Trace) : Bool :=
  check (fun i => ((entry.1[i.val]?).getD 0 : ZMod 6)) entry.2

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion
