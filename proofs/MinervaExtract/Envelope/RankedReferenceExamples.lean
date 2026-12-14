import Envelope.RankedReference
import MinervaOrder.RankedInterpreterExamples

/-! Accepted flat programs exercise the indexed finite-completion bridge. -/

namespace Envelope.RankedReference.Examples

open Aeneas Aeneas.Std Result
open MinervaOrder.RankedChecked MinervaOrder.RankedChecked.Examples
open MinervaOrder.RankedProgram MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

private def repairSeed : (repair 3).State := ⟨![0, 0], by decide⟩
private def repairEndpoint : (repair 3).State := ⟨![1, 3], by decide⟩
private def importedSeed : imported.State := ⟨![0, 0, 2], by decide⟩
private def importedEndpoint : imported.State := ⟨![2, 3, 2], by decide⟩

example : Execution.complete (eval repairChecked) (checkTerminal repairChecked)
    [] repairSeed = ok (.unconfirmed repairSeed) := rfl

theorem repaired_least :
    LeastCommonFixed (unit (target repairChecked.program)) repairSeed repairEndpoint := by
  apply completed_least repairChecked [1, 0, 1, 1, 0]
  apply (Execution.complete_eq_completed_iff _ _ _).mpr
  constructor
  · conv_lhs => cbv
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  · rfl

theorem imported_least :
    LeastCommonFixed (unit (target importedChecked.program)) importedSeed importedEndpoint := by
  apply completed_least importedChecked [1, 0, 1, 1, 0, 0]
  apply (Execution.complete_eq_completed_iff _ _ _).mpr
  constructor
  · conv_lhs => cbv
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  · rfl

end Envelope.RankedReference.Examples

/-- info: 'Envelope.RankedReference.Examples.repaired_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.RankedReference.Examples.repaired_least

/-- info: 'Envelope.RankedReference.Examples.imported_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.RankedReference.Examples.imported_least
