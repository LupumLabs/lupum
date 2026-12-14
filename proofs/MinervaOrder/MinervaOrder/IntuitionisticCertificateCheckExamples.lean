import MinervaOrder.IntuitionisticTableAdmission
import MinervaOrder.IntuitionisticBoundaryCoverageExamples

namespace MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples

open CertificateCheck SignatureExamples InsertionExamples

def reflexivity : Certificate observed reflexive where
  exclusions := #v[some ⟨reflexiveReason, 1⟩, none]
  reasons := #v[.excluded 1, .conclusion]

theorem reflexivity_accepted :
    check observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced reflexivity =
      ⟨true, 6⟩ := by decide +kernel

theorem absence_is_not_exclusion :
    (check observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      { reflexivity with exclusions := #v[none, none] }).accepted = false := by decide +kernel

theorem opposite_claim_rejected :
    (check observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .notForced reflexivity).accepted = false := by
  decide +kernel

def waitingTable (sourceRank targetRank : ℕ+) : ExclusionTable PaletteExamples.implication :=
  Vector.ofFn (fun i => if i.val = 0 then some ⟨implicationReason, sourceRank⟩
    else if i.val = 1 then some ⟨implicationReason, targetRank⟩ else none)

theorem equal_rank_rejected :
    (checkRow PaletteExamples.implication (waitingTable 1 1) waiting.val ⟨implicationReason, 1⟩).accepted = false := by
  decide +kernel

theorem predecessor_needs_its_own_check :
    (checkRow PaletteExamples.implication (waitingTable 2 1) waiting.val ⟨implicationReason, 2⟩).accepted = true ∧
      (checkExclusions PaletteExamples.implication (waitingTable 2 1)).accepted = false := by decide +kernel

theorem omitted_witness_rejected :
    (checkExclusions PaletteExamples.implication
      (Vector.ofFn (fun i => if i.val = 0 then some ⟨implicationReason, 1⟩ else none))).accepted = false := by
  decide +kernel

theorem nonlocal_rows_are_ignored :
    (checkExclusions PaletteExamples.implication
      (Vector.ofFn (fun i => if i.val = 5 then some ⟨implicationReason, 1⟩ else none))).accepted = true := by
  decide +kernel

theorem local_failure_checked :
    checkCase observed valuation PaletteExamples.shared 1 0 .notForced (Vector.replicate 32 none)
      BoundaryAssignmentExamples.allTrue (.invalidLocal 1) = true := by decide +kernel

theorem recorded_nonpersistence_checked :
    checkCase observed valuation PaletteExamples.shared 0 0 .notForced (Vector.replicate 32 none)
      BoundaryAssignmentExamples.allTrue (.nonpersistent 1 0) = true := by decide +kernel

theorem missing_edge_rejected :
    checkCase observed valuation PaletteExamples.shared 0 0 .notForced (Vector.replicate 32 none)
      BoundaryAssignmentExamples.allTrue (.nonpersistent 0 0) = false := by decide +kernel

def nonforcing : Certificate observed PaletteExamples.shared where
  exclusions := Vector.replicate 32 none
  reasons := Vector.replicate 4 .conclusion

set_option maxRecDepth 4096 in
theorem nonforcing_accepted :
    check observed valuation PaletteExamples.shared 0 0 .notForced nonforcing = ⟨true, 36⟩ := by decide +kernel

set_option maxRecDepth 4096 in
theorem closed_boundary_has_one_case :
    check fullyClosed valuation PaletteExamples.shared 0 0 .notForced
      ⟨Vector.replicate 32 none, #v[.conclusion]⟩ = ⟨true, 33⟩ := by decide +kernel

theorem empty_bits_need_one_cell :
    TableAdmission.power 0 0 = none ∧ TableAdmission.power 0 1 = some 1 := by decide +kernel

theorem large_exponent_refused_early : TableAdmission.power 1000000 1 = none := rfl

theorem exact_inspection_limit :
    TableAdmission.admit 1 1 ⟨2, 8⟩ = .ok ⟨2, 2, 8⟩ ∧
      TableAdmission.admit 1 1 ⟨2, 7⟩ = .error .inspections := by decide +kernel

theorem independent_table_limits :
    TableAdmission.admit 2 1 ⟨2, 100⟩ = .error .signatures ∧
      TableAdmission.admit 1 2 ⟨2, 100⟩ = .error .assignments := by decide +kernel

theorem resource_refusal_is_distinct :
    TableAdmission.check observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      reflexivity ⟨2, 7⟩ = .refused .inspections ∧
    TableAdmission.check observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      reflexivity ⟨2, 8⟩ = .accepted ∧
    TableAdmission.check observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .notForced
      reflexivity ⟨2, 8⟩ = .rejected := by decide +kernel

end MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.reflexivity_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.reflexivity_accepted

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.absence_is_not_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.absence_is_not_exclusion

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.opposite_claim_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.opposite_claim_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.equal_rank_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.equal_rank_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.predecessor_needs_its_own_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.predecessor_needs_its_own_check

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.omitted_witness_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.omitted_witness_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.nonlocal_rows_are_ignored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.nonlocal_rows_are_ignored

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.local_failure_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.local_failure_checked

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.recorded_nonpersistence_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.recorded_nonpersistence_checked

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.missing_edge_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.missing_edge_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.nonforcing_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.nonforcing_accepted

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.closed_boundary_has_one_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.closed_boundary_has_one_case

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.empty_bits_need_one_cell' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.empty_bits_need_one_cell

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.large_exponent_refused_early' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.large_exponent_refused_early

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.exact_inspection_limit' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.exact_inspection_limit

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.independent_table_limits' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.independent_table_limits

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.resource_refusal_is_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheckExamples.resource_refusal_is_distinct
