import Vav.RecordSigma
import MinervaOrder.FutureEvidenceAssignmentExamples
import MinervaOrder.FutureEvidenceFreeTransport

namespace Vav.RecordSigma.Examples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder.FutureEvidence
open Observation

private def readout : FreeTransport.chainValues ⟶ (Functor.const (Fin 2)).obj (ULift Bool) where
  app _ := ↾ULift.up
  naturality _ _ _ := rfl

private def empty : Vav.Observation.RecordCode 0 := ⟨.pure (.literal 0), .first⟩

theorem empty_sum_retains_witness :
    empty.expanded readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness false) ≠
      empty.expanded readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness true) := by
  intro same
  have witnesses := congrArg (fun record => record.1.2.val) same
  cases witnesses

private def first : Vav.Observation.RecordCode 0 := ⟨.pure (.literal 2), .first⟩
private def last : Vav.Observation.RecordCode 0 := ⟨.pure (.literal 2), .last⟩

private def observed (code : Vav.Observation.RecordCode 0) :=
  observeRecord (code.context readout () Assignment.TwoWorlds.both).2 true
    (code.record readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness true))

theorem ordered_reads_distinguish_equal_lengths :
    (observed first).length = (observed last).length ∧
    (observed first).get 0#usize = ok (some true) ∧
    (observed last).get 0#usize = ok (some false) ∧
    (observed first).get 2#usize = ok none ∧
    (observed last).get 2#usize = ok none := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem empty_reads_do_not_identify_witnesses :
    let left := observeRecord (empty.context readout () Assignment.TwoWorlds.both).2 false
      (empty.record readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness false))
    let right := observeRecord (empty.context readout () Assignment.TwoWorlds.both).2 false
      (empty.record readout () Assignment.TwoWorlds.both (Assignment.TwoWorlds.witness true))
    left.get = right.get ∧ left ≠ right := by
  refine ⟨rfl, ?_⟩
  intro same
  have witnesses := congrArg Observation.witness same
  cases witnesses

end Vav.RecordSigma.Examples

/-- info: 'Vav.RecordSigma.Examples.empty_sum_retains_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.Examples.empty_sum_retains_witness

/-- info: 'Vav.RecordSigma.Examples.ordered_reads_distinguish_equal_lengths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.Examples.ordered_reads_distinguish_equal_lengths

/-- info: 'Vav.RecordSigma.Examples.empty_reads_do_not_identify_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.Examples.empty_reads_do_not_identify_witnesses
