import Intuit.Dense.SaturationReceipt
import Intuit.Dense.CaseReason
import MinervaOrder.IntuitionisticCaseProduction

/-! Saturation supplies the complete exclusion boundary for semantic case production. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

structure CompleteTable {layout : dense.DenseLayout} (basis : Basis layout)
    (raw : Admission.Exclusions) extends TableMeaning basis raw where
  valid : Signature.ValidExclusions basis.code (CertificateCheck.records basis.code table)
  complete : ∀ source, CertificateCheck.records basis.code table source = none →
    source ∈ Signature.Elimination.survivors basis.code

theorem receipt_table {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt) :
    Nonempty (CompleteTable basis receipt.exclusions) := by
  obtain ⟨_, length, state, _, represented, _, _, settled⟩ := meaning
  refine ⟨⟨⟨CertificateCheck.exclusionTable basis.code state.records, length, represented.slots⟩, ?_, ?_⟩⟩
  · simpa only [CertificateCheck.records_exclusionTable] using state.valid
  · exact CertificateCheck.CaseSelection.settled_complete basis.code state settled

theorem returned_table {layout : dense.DenseLayout} (basis : Basis layout) (storage after : Admission.Exclusions)
    (scratch values : Slice Bool) (limits : error.Limits) (receipt : dense.saturation.DenseSaturation)
    (accepted : intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Ok receipt, after, values)) :
    Nonempty (CompleteTable basis receipt.exclusions) :=
  receipt_table basis receipt (returned basis storage after scratch values limits receipt accepted).1

def CompleteTable.produce {layout : dense.DenseLayout} {basis : Basis layout} {raw : Admission.Exclusions}
    (table : CompleteTable basis raw) (claim : dense.universal.DenseClaim) :
    Except (Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld
      (Intuit.Presentation.semantic basis.checked.observation)) * basis.code.impCount)))
      (CertificateCheck.ReasonTable (Intuit.Presentation.semantic basis.checked.observation) basis.code) :=
  CertificateCheck.CaseProduction.produce (Intuit.Presentation.semantic basis.checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
    basis.code (BoundaryCoverage.point layout.subject basis.checked)
    (Evaluation.root (Frontier.Check.subject layout.subject basis.checked)) (Cases.request claim) table.table

theorem CompleteTable.produced_iff_universal {layout : dense.DenseLayout} {basis : Basis layout}
    {raw : Admission.Exclusions} (table : CompleteTable basis raw) (claim : dense.universal.DenseClaim) :
    (∃ reasons, table.produce claim = .ok reasons) ↔
      ∀ C : MinervaOrder.Intuitionistic.Completion (Frontier.exploration basis.checked.observation),
        (Refutation.claim (BoundaryCoverage.request (Cases.request claim))).Holds C.model
          ⟨C.embed (BoundaryCoverage.point layout.subject basis.checked)⟩
          (Evaluation.rootFormula (Frontier.Check.subject layout.subject basis.checked)) := by
  have result := CertificateCheck.CaseProduction.produced_iff_universal
    (Intuit.Presentation.semantic basis.checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
    basis.code (BoundaryCoverage.point layout.subject basis.checked)
    (Evaluation.root (Frontier.Check.subject layout.subject basis.checked)) (Cases.request claim)
    table.table table.valid table.complete
  cases claim <;> exact result

theorem CompleteTable.failed_countercompletion {layout : dense.DenseLayout} {basis : Basis layout}
    {raw : Admission.Exclusions} (table : CompleteTable basis raw) (claim : dense.universal.DenseClaim)
    (index : Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld
      (Intuit.Presentation.semantic basis.checked.observation)) * basis.code.impCount)))
    (failed : table.produce claim = .error index) :
    ∃ C : MinervaOrder.Intuitionistic.Completion (Frontier.exploration basis.checked.observation),
      Finite C.World ∧ Nat.card C.World ≤ layout.subject.observation.reachability.frame.worlds.val +
        2 ^ (layout.subject.observation.atoms.val + basis.code.impCount) ∧
      (∀ i w, C.Forces w (basis.code.formulas i) ↔
        BoundaryAssignment.rows (Intuit.Presentation.semantic basis.checked.observation)
          (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
          basis.code ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic basis.checked.observation)
            basis.code).symm index) i w = true) ∧
      ¬(Refutation.claim (BoundaryCoverage.request (Cases.request claim))).Holds C.model
        ⟨C.embed (BoundaryCoverage.point layout.subject basis.checked)⟩
        (Evaluation.rootFormula (Frontier.Check.subject layout.subject basis.checked)) := by
  obtain ⟨C, finite, bound, realizes, refutes⟩ := CertificateCheck.CaseProduction.failed_countercompletion
    (Intuit.Presentation.semantic basis.checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
    basis.code (BoundaryCoverage.point layout.subject basis.checked)
    (Evaluation.root (Frontier.Check.subject layout.subject basis.checked)) (Cases.request claim)
    table.table table.complete index failed
  refine ⟨C, finite, bound, realizes, ?_⟩
  cases claim <;> exact refutes

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.receipt_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_table

/-- info: 'Intuit.Dense.Saturation.returned_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.returned_table

/-- info: 'Intuit.Dense.Saturation.CompleteTable.produced_iff_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.CompleteTable.produced_iff_universal

/-- info: 'Intuit.Dense.Saturation.CompleteTable.failed_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.CompleteTable.failed_countercompletion
