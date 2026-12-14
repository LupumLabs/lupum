import Intuit.Dense.CaseValidation

/-! The generated constructor chain grants a universal claim only for its exact retained query and evidence. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic
open MinervaOrder.Intuitionistic.Finite

theorem receipt_getters (receipt : dense.universal.DenseConclusion) :
    intuit_dense_conclusion_exclusions_extraction_root receipt = ok receipt.exclusions ∧
      intuit_dense_conclusion_claim_extraction_root receipt = ok receipt.claim ∧
      intuit_dense_conclusion_work_extraction_root receipt = ok receipt.work := ⟨rfl, rfl, rfl⟩

theorem returned (source : dense.exclusions.DenseExclusions)
    (basis : Exclusions.Basis source.certificate.layout)
    (valid : Admission.TablesValid source.certificate.layout source.certificate.exclusions source.certificate.reasons)
    (claim : dense.universal.DenseClaim) (reconstruction scratch after scratchAfter : Slice Bool)
    (limits : error.Limits) (receipt : dense.universal.DenseConclusion)
    (accepted : intuit_dense_validate_cases_extraction_root source claim reconstruction scratch limits =
      ok (.Ok (some receipt), after, scratchAfter)) :
    receipt.exclusions = source ∧ receipt.claim = claim ∧ receipt.work.val ≤ limits.work.val ∧
      receipt.work.val ≤ scanWork source.certificate.layout ∧
      Preserves reconstruction after 0 (required source.certificate.layout) ∧
      Preserves scratch scratchAfter 0 (nodes source.certificate.layout) ∧
      ∀ i, Slot source.certificate.layout.subject basis.checked
        (Admission.semantic source.certificate.layout basis.checked basis.sized
          source.certificate.exclusions source.certificate.reasons valid) claim i := by
  obtain ⟨pair, actual, framed, scratchFrame, outcome⟩ := validate_run source basis valid claim reconstruction scratch limits
  rw [accepted] at actual
  cases actual
  obtain ⟨_, covered, retained, claimed, bounded, rest, _, cost⟩ := outcome
  exact ⟨retained, claimed, by omega, bounded, framed, scratchFrame, covered⟩

theorem sufficient (source : dense.exclusions.DenseExclusions)
    (basis : Exclusions.Basis source.certificate.layout)
    (valid : Admission.TablesValid source.certificate.layout source.certificate.exclusions source.certificate.reasons)
    (claim : dense.universal.DenseClaim) (reconstruction scratch : Slice Bool) (limits : error.Limits)
    (ready : firstFailure source.certificate reconstruction scratch limits = none)
    (work : scanWork source.certificate.layout ≤ limits.work.val) :
    (∃ receipt after scratchAfter, intuit_dense_validate_cases_extraction_root source claim reconstruction scratch limits =
      ok (.Ok (some receipt), after, scratchAfter)) ↔
      ∀ i, Slot source.certificate.layout.subject basis.checked
        (Admission.semantic source.certificate.layout basis.checked basis.sized
          source.certificate.exclusions source.certificate.reasons valid) claim i := by
  obtain ⟨⟨result, after, scratchAfter⟩, actual, _, _, outcome⟩ :=
    validate_run source basis valid claim reconstruction scratch limits
  rw [actual]
  cases result with
  | Err refusal =>
    rcases outcome with input | budget
    · rw [ready] at input
      cases input.1
    · have short : limits.work.val < scanWork source.certificate.layout := budget.2.2
      omega
  | Ok option =>
    cases option with
    | none => exact iff_of_false (by rintro ⟨_, _, _, impossible⟩; cases impossible) outcome.2
    | some receipt => exact iff_of_true ⟨receipt, after, scratchAfter, rfl⟩ outcome.2.1

theorem constructed (P : presentation.Presentation) (valid : Intuit.Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (excluded : Admission.Exclusions) (reasons : Admission.Reasons) (admission : error.Limits)
    (certificate : dense.certificate.DenseCertificate)
    (admitted : intuit_dense_certificate_extraction_root layout excluded reasons admission = ok (.Ok certificate))
    (exclusionScratch exclusionAfter : Slice Bool) (exclusionLimits : error.Limits)
    (source : dense.exclusions.DenseExclusions)
    (validated : intuit_dense_validate_exclusions_extraction_root certificate exclusionScratch exclusionLimits =
      ok (.Ok (some source), exclusionAfter))
    (claim : dense.universal.DenseClaim) (reconstruction scratch after scratchAfter : Slice Bool)
    (limits : error.Limits) (receipt : dense.universal.DenseConclusion)
    (accepted : intuit_dense_validate_cases_extraction_root source claim reconstruction scratch limits =
      ok (.Ok (some receipt), after, scratchAfter)) :
    receipt.exclusions = source ∧ receipt.claim = claim ∧ source.certificate = certificate ∧
      certificate.layout.subject = Q ∧ certificate.exclusions = excluded ∧ certificate.reasons = reasons ∧
      receipt.work.val ≤ limits.work.val ∧
      Preserves reconstruction after 0 Q.query.cells.val ∧ Preserves scratch scratchAfter 0 F.nodes.val.length ∧
      ∃ checked : Frontier.Query.Valid Q, Q.observation = P ∧
        Intuit.Query.Matches (Intuit.Presentation.rawModel P) F world Q.query ∧
        ∀ C : Completion (Frontier.exploration checked.observation),
          (Refutation.claim (BoundaryCoverage.request (request claim))).Holds C.model
            ⟨C.embed (BoundaryCoverage.point Q checked)⟩
            (Evaluation.rootFormula (Frontier.Check.subject Q checked)) := by
  obtain ⟨observation, formula, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  have dimensions := (layout_sound Q sizing layout sized).1
  obtain ⟨retained, exclusions, caseReasons, tables⟩ :=
    Admission.returned_tables layout excluded reasons admission certificate admitted
  have subject : certificate.layout.subject = Q := by rw [retained, dimensions.retained]
  have certificateChecked : Frontier.Query.Valid certificate.layout.subject := subject ▸ checked
  have certificateSized : Matches certificate.layout.subject certificate.layout := by
    rw [subject, retained]
    exact dimensions
  let basis : Exclusions.Basis certificate.layout := ⟨certificateChecked, certificateSized⟩
  let meaning := Exclusions.TableMeaning.admitted certificate basis tables
  obtain ⟨same, soundExclusions, _, _, _⟩ :=
    Exclusions.returned certificate basis meaning exclusionScratch exclusionAfter exclusionLimits source validated
  rcases source with ⟨retainedCertificate, sourceWork⟩
  change retainedCertificate = certificate at same
  subst retainedCertificate
  obtain ⟨evidence, claimed, work, _, framed, scratchFrame, covered⟩ :=
    returned ⟨certificate, sourceWork⟩ basis tables claim reconstruction scratch after scratchAfter limits receipt accepted
  refine ⟨evidence, claimed, rfl, subject, exclusions, caseReasons, work, ?_, ?_, checked, observation, formula, ?_⟩
  · simpa only [required, subject] using framed
  · simpa only [Cases.nodes, subject, formula.2.1] using scratchFrame
  · subst Q
    exact slots_sound certificate.layout.subject basis.checked _ claim soundExclusions covered

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.receipt_getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.receipt_getters

/-- info: 'Intuit.Dense.Cases.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.returned

/-- info: 'Intuit.Dense.Cases.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.sufficient

/-- info: 'Intuit.Dense.Cases.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.constructed
