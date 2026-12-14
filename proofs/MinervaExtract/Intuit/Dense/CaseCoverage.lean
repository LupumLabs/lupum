import Intuit.Dense.CaseScan
import Intuit.Dense.ExclusionCertificate

/-! Admitted tables bind exhaustive execution to the existing universal certificate semantics. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic
open MinervaOrder.Intuitionistic.Finite

theorem case_count {layout : dense.DenseLayout} (basis : Exclusions.Basis layout) :
    layout.cases.val = 2 ^ (Fintype.card (BoundaryAssignment.PendingWorld
      (Intuit.Presentation.semantic basis.checked.observation)) * basis.code.impCount) := by
  rw [basis.sized.cases, ←assignment_width layout.subject basis.checked]

def caseIndex {layout : dense.DenseLayout} (basis : Exclusions.Basis layout) (i : Fin layout.cases.val) :
    Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld
      (Intuit.Presentation.semantic basis.checked.observation)) * basis.code.impCount)) :=
  ⟨i.val, by rw [←case_count basis]; exact i.isLt⟩

def Slot (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (certificate : BoundaryCoverage.Certificate Q checked) (claim : dense.universal.DenseClaim)
    (i : Fin certificate.reasons.size) : Prop :=
  BoundaryAssignment.ValidCase (Intuit.Presentation.semantic checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel Q.observation) checked.observation.model)
    (BoundaryCoverage.program Q checked) (BoundaryCoverage.point Q checked)
    (Evaluation.root (Frontier.Check.subject Q checked)) (request claim)
    (CertificateCheck.records _ certificate.exclusions)
    ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
      (BoundaryCoverage.program Q checked)).symm i) certificate.reasons[i.val]

theorem admitted_scan (certificate : dense.certificate.DenseCertificate)
    (basis : Exclusions.Basis certificate.layout)
    (valid : Admission.TablesValid certificate.layout certificate.exclusions certificate.reasons)
    (claim : dense.universal.DenseClaim) (reconstruction scratch : Slice Bool)
    (capacity : required certificate.layout ≤ reconstruction.val.length)
    (scratchCapacity : nodes certificate.layout ≤ scratch.val.length) (initial : error.Budget) :
    ∃ pair, dense.universal.scan certificate.layout certificate.exclusions certificate.reasons claim
        reconstruction scratch initial = ok pair ∧
      Outcome certificate.layout reconstruction scratch initial (scanWork certificate.layout)
        (∀ i, Slot certificate.layout.subject basis.checked
          (Admission.semantic certificate.layout basis.checked basis.sized certificate.exclusions certificate.reasons valid)
          claim i) pair := by
  let semantic := Admission.semantic certificate.layout basis.checked basis.sized
    certificate.exclusions certificate.reasons valid
  let meaning := Exclusions.TableMeaning.admitted certificate basis valid
  let law := fun i : Fin certificate.layout.cases.val =>
    Slot certificate.layout.subject basis.checked semantic claim (caseIndex basis i)
  have checked := Admission.semantic_represents certificate.layout basis.checked basis.sized
    certificate.exclusions certificate.reasons valid
  obtain ⟨⟨result, after, scratchAfter⟩, actual, framed, scratchFrame, outcome⟩ :=
    scan_run certificate.layout certificate.exclusions certificate.reasons valid.reasonsLength claim law
      (fun position inside reconstruction scratch initial capacity scratchCapacity => by
        have represents := checked.2 (caseIndex basis ⟨position.val, inside⟩)
        exact case_run ⟨certificate.layout, position⟩ basis inside certificate.exclusions meaning
          (certificate.reasons.val.getD position.val .Conclusion)
          semantic.reasons[(caseIndex basis ⟨position.val, inside⟩).val] represents claim
          reconstruction scratch capacity scratchCapacity initial)
      reconstruction scratch capacity scratchCapacity initial
  refine ⟨_, actual, framed, scratchFrame, ?_⟩
  cases result with
  | Err refusal => exact outcome
  | Ok pair =>
    refine ⟨outcome.1, outcome.2.trans ?_⟩
    constructor
    · intro covered i
      exact covered ⟨i.val, by rw [case_count basis]; exact i.isLt⟩
    · exact fun covered i => covered (caseIndex basis i)

theorem slots_sound (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (certificate : BoundaryCoverage.Certificate Q checked) (claim : dense.universal.DenseClaim)
    (exclusions : Signature.ValidExclusions (BoundaryCoverage.program Q checked)
      (CertificateCheck.records _ certificate.exclusions))
    (covered : ∀ i, Slot Q checked certificate claim i)
    (C : Completion (Frontier.exploration checked.observation)) :
    (Refutation.claim (BoundaryCoverage.request (request claim))).Holds C.model
      ⟨C.embed (BoundaryCoverage.point Q checked)⟩
      (Evaluation.rootFormula (Frontier.Check.subject Q checked)) := by
  exact BoundaryCoverage.accepted_sound Q checked (request claim) _
    (StorageNumbering.cases (Intuit.Presentation.semantic checked.observation)
      (BoundaryCoverage.program Q checked) (fun i => certificate.reasons[i.val]))
    ⟨exclusions, StorageNumbering.covers _ _ _, covered⟩ C

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.case_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.case_count

/-- info: 'Intuit.Dense.Cases.admitted_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.admitted_scan

/-- info: 'Intuit.Dense.Cases.slots_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.slots_sound
