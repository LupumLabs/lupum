import Intuit.Dense.Exclusions

/-! Actual constructor results supply the layout and table invariants required by ranked validation. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

noncomputable def TableMeaning.admitted (certificate : dense.certificate.DenseCertificate)
    (basis : Basis certificate.layout)
    (valid : Admission.TablesValid certificate.layout certificate.exclusions certificate.reasons) :
    TableMeaning basis certificate.exclusions where
  table := (Admission.semantic certificate.layout basis.checked basis.sized certificate.exclusions certificate.reasons valid).exclusions
  length := valid.exclusionsLength
  represents i := (Admission.semantic_represents certificate.layout basis.checked basis.sized
    certificate.exclusions certificate.reasons valid).1 (basis.index i)

theorem constructed (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (excluded : Admission.Exclusions) (cases : Admission.Reasons) (admission : error.Limits)
    (certificate : dense.certificate.DenseCertificate)
    (admitted : intuit_dense_certificate_extraction_root layout excluded cases admission = ok (.Ok certificate))
    (scratch after : Slice Bool) (limits : error.Limits) (receipt : dense.exclusions.DenseExclusions)
    (accepted : intuit_dense_validate_exclusions_extraction_root certificate scratch limits = ok (.Ok (some receipt), after)) :
    receipt.certificate = certificate ∧ certificate.layout.subject = Q ∧
      certificate.exclusions = excluded ∧ certificate.reasons = cases ∧
      receipt.work.val ≤ limits.work.val ∧ Preserves scratch after 0 F.nodes.val.length ∧
      ∃ checked : Frontier.Query.Valid certificate.layout.subject,
      ∃ semantic : BoundaryCoverage.Certificate certificate.layout.subject checked,
        Admission.Represents certificate.layout.subject checked certificate.exclusions certificate.reasons semantic ∧
        Signature.ValidExclusions (BoundaryCoverage.program certificate.layout.subject checked)
          (CertificateCheck.records _ semantic.exclusions) := by
  obtain ⟨_, formula, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  have dimensions := (layout_sound Q sizing layout sized).1
  obtain ⟨retained, exclusions, reasons, tables⟩ := Admission.returned_tables layout excluded cases admission certificate admitted
  have subject : certificate.layout.subject = Q := by rw [retained, dimensions.retained]
  have certificateChecked : Frontier.Query.Valid certificate.layout.subject := subject ▸ checked
  have certificateSized : Matches certificate.layout.subject certificate.layout := by
    rw [subject, retained]
    exact dimensions
  let basis : Basis certificate.layout := ⟨certificateChecked, certificateSized⟩
  let meaning := TableMeaning.admitted certificate basis tables
  obtain ⟨same, logical, work, _, preserved⟩ := returned certificate basis meaning scratch after limits receipt accepted
  refine ⟨same, subject, exclusions, reasons, work, ?_, certificateChecked,
    Admission.semantic certificate.layout certificateChecked certificateSized certificate.exclusions certificate.reasons tables,
    Admission.semantic_represents certificate.layout certificateChecked certificateSized certificate.exclusions certificate.reasons tables,
    logical⟩
  simpa only [subject, formula.2.1] using preserved

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.constructed

/-- info: 'Intuit.Dense.Exclusions.TableMeaning.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.TableMeaning.admitted
