import Intuit.Funs

/-! Exact field retention by the captured dense producer's public accessors. -/

namespace Minerva.Verification.Intuit.DenseProduction.Access

open Aeneas Aeneas.Std Result intuit

/-- Public coverage accessors return the exact retained evidence and charged work. -/
theorem coverage_getters (covered : dense.production.DenseCoverage) :
    intuit_dense_coverage_saturation_extraction_root covered = ok covered.saturation ∧
    intuit_dense_coverage_reasons_extraction_root covered = ok covered.reasons ∧
    intuit_dense_coverage_claim_extraction_root covered = ok covered.claim ∧
    intuit_dense_coverage_work_extraction_root covered = ok covered.work := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Public counterassignment accessors retain the assignment, saturation and requested claim. -/
theorem counterassignment_getters (counter : dense.production.DenseCounterassignment) :
    intuit_dense_counterassignment_saturation_extraction_root counter = ok counter.saturation ∧
    intuit_dense_counterassignment_assignment_extraction_root counter = ok counter.assignment ∧
    intuit_dense_counterassignment_claim_extraction_root counter = ok counter.claim ∧
    intuit_dense_counterassignment_work_extraction_root counter = ok counter.work := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Minerva.Verification.Intuit.DenseProduction.Access

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Access.coverage_getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Access.coverage_getters

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Access.counterassignment_getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Access.counterassignment_getters
