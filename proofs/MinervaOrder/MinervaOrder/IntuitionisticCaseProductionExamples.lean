import MinervaOrder.IntuitionisticCaseProduction
import MinervaOrder.IntuitionisticCertificateCheckExamples

namespace MinervaOrder.Intuitionistic.Finite.CaseProductionExamples

open CertificateCheck BoundaryAssignment InsertionExamples SignatureExamples

theorem recorded_slots_skip_disabled_and_retain_duplicates :
    CaseSelection.rowReasons observed 0 =
      [.invalidLocal 0, .excluded 0, .nonpersistent 0 1, .nonpersistent 0 1] := rfl

theorem conclusion_precedes_invalid_profiles :
    CaseSelection.select observed valuation PaletteExamples.shared 0 0 .notForced (Vector.replicate 32 none)
      BoundaryAssignmentExamples.allTrue = some .conclusion := rfl

theorem closed_profile_exclusion_selected :
    CaseSelection.select observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      CertificateCheckExamples.reflexivity.exclusions (fun _ _ => false) = some (.excluded 0) := rfl

theorem rejected_reason_does_not_exhaust_search :
    checkCase observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      CertificateCheckExamples.reflexivity.exclusions (fun _ _ => false) .conclusion = false ∧
    CaseSelection.select observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      CertificateCheckExamples.reflexivity.exclusions (fun _ _ => false) = some (.excluded 0) := ⟨rfl, rfl⟩

theorem incomplete_search_has_no_countercompletion :
    CaseSelection.select observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      #v[none, none] (fun _ _ => false) = none ∧
    ∀ C : Completion (observed.exploration BoundaryAssignmentExamples.emptyVocabulary),
      C.Forces 0 (reflexive.formulas 1) :=
  ⟨rfl, BoundaryAssignmentExamples.excluded_cases_prove_reflexivity⟩

theorem reflexivity_produced :
    CaseProduction.produce observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      CertificateCheckExamples.reflexivity.exclusions = .ok #v[.excluded 0, .conclusion] := by decide +kernel

theorem incomplete_table_fails_first_assignment :
    CaseProduction.produce observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      #v[none, none] = .error 0 := by decide +kernel

theorem opposite_claim_fails_after_covered_assignment :
    CaseProduction.produce observed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .notForced
      CertificateCheckExamples.reflexivity.exclusions = .error 1 := by decide +kernel

set_option maxRecDepth 4096 in
theorem closed_boundary_still_produces_one_reason :
    CaseProduction.produce fullyClosed valuation PaletteExamples.shared 0 0 .notForced
      (Vector.replicate 32 none) = .ok #v[.conclusion] := rfl

theorem closed_reconstruction_ignores_pending_bits :
    CaseProduction.produce fullyClosed BoundaryAssignmentExamples.emptyVocabulary reflexive 0 1 .forced
      #v[none, none] = .ok #v[.conclusion] := rfl

theorem first_missing_index_retained :
    CaseProduction.collect (n := 2) (fun i : Fin 4 => if i.val < 2 then some .conclusion else none) =
      .error 2 := rfl

end MinervaOrder.Intuitionistic.Finite.CaseProductionExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.recorded_slots_skip_disabled_and_retain_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.recorded_slots_skip_disabled_and_retain_duplicates

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.conclusion_precedes_invalid_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.conclusion_precedes_invalid_profiles

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.closed_profile_exclusion_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.closed_profile_exclusion_selected

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.rejected_reason_does_not_exhaust_search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.rejected_reason_does_not_exhaust_search

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.incomplete_search_has_no_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.incomplete_search_has_no_countercompletion

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.reflexivity_produced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.reflexivity_produced

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.incomplete_table_fails_first_assignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.incomplete_table_fails_first_assignment

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.opposite_claim_fails_after_covered_assignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.opposite_claim_fails_after_covered_assignment

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.closed_boundary_still_produces_one_reason' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.closed_boundary_still_produces_one_reason

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.closed_reconstruction_ignores_pending_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.closed_reconstruction_ignores_pending_bits

/-- info: 'MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.first_missing_index_retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CaseProductionExamples.first_missing_index_retained
