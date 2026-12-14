import MinervaOrder.IntuitionisticBoundaryCoverage
import MinervaOrder.IntuitionisticInsertionExamples
import MinervaOrder.IntuitionisticSignatureExamples

namespace MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples

open BoundaryAssignment InsertionExamples PaletteExamples

variable {a n k : ℕ} {F : Frame n}

noncomputable def allCases (P : Presentation F) (code : Program (Fin a) k)
    (reason : Assignment P code → CaseReason n) : Cases P code (Fintype.card (Assignment P code)) where
  assignment := (Fintype.equivFin (Assignment P code)).symm
  reason i := reason ((Fintype.equivFin (Assignment P code)).symm i)

theorem all_cases_cover (P : Presentation F) (code : Program (Fin a) k)
    (reason : Assignment P code → CaseReason n) : (allCases P code reason).Covers P code :=
  (Fintype.equivFin (Assignment P code)).symm.surjective

theorem pending_only_cardinality : Fintype.card (Assignment observed shared) = 4 := by
  rw [cardinal]
  rfl

theorem fully_closed_single_case : Fintype.card (Assignment fullyClosed shared) = 1 := by
  rw [cardinal]
  rfl

def noExclusions (code : Program (Fin a) k) : Signature.Exclusions code := fun _ => none

def allTrue : Assignment observed shared := fun _ _ => true

theorem invalid_local_case :
    ValidCase observed valuation shared 1 0 .notForced (noExclusions shared)
      allTrue (.invalidLocal 1) := by
  simp only [ValidCase]
  intro lawful
  have law := lawful.1.2 () (by decide) (by decide)
  have botFalse : Signature.values shared (profile observed valuation shared allTrue 1) 5 = false := by
    decide
  exact Bool.false_ne_true (botFalse.symm.trans law)

theorem nonpersistent_case :
    ValidCase observed valuation shared 0 0 .notForced (noExclusions shared)
      allTrue (.nonpersistent 1 0) := by
  simp only [ValidCase]
  refine ⟨by simp [Presentation.system, rowSystem, observed], ?_⟩
  intro included
  have source : Signature.values shared (profile observed valuation shared allTrue 1) 6 = true := by
    decide
  have target : Signature.values shared (profile observed valuation shared allTrue 0) 6 = false := by
    decide
  exact Bool.false_ne_true (target.symm.trans (included.2 6 source))

theorem missing_edge_rejected :
    ¬ValidCase observed valuation shared 0 0 .notForced (noExclusions shared)
      allTrue (.nonpersistent 0 0) := by
  simp only [ValidCase]
  intro bad
  simpa [Presentation.system, rowSystem, observed] using bad.1

theorem fixed_atom_valid : Valid observed valuation shared 0 0 .notForced (noExclusions shared)
    (allCases observed shared (fun _ => .conclusion)) :=
  ⟨fun _ => trivial, all_cases_cover _ _ _, fun _ => rfl⟩

theorem nonforcing_does_not_certify_negation :
    (observed.exploration valuation).NotForces 0 (shared.formulas 0) ∧
      ¬(observed.exploration valuation).Forces 0 (shared.formulas 0).neg := by
  constructor
  · exact sound observed valuation shared 0 0 .notForced _ _ fixed_atom_valid
  · intro universal
    have negation := universal inserted
    have future := fresh_witness_from_closed_root
    exact negation ⟨Sum.inr 1⟩ future.1 future.2.1

def repeatedCases : Cases observed shared 4 where
  assignment _ _ _ := false
  reason _ := .conclusion

theorem duplicate_count_is_not_coverage : ¬repeatedCases.Covers observed shared := by
  intro covered
  obtain ⟨i, equal⟩ := covered (fun _ _ => true)
  have bit := congrFun (congrFun equal (⟨1, by decide⟩ : PendingWorld observed)) (Sum.inl (Sum.inr ()))
  exact Bool.noConfusion bit

def emptyCases : Cases fullyClosed shared 0 where
  assignment := Fin.elim0
  reason := Fin.elim0

theorem empty_table_rejected : ¬emptyCases.Covers fullyClosed shared := by
  intro covered
  have bound := coverage_bound fullyClosed shared emptyCases covered
  have one : 2 ^ (Fintype.card (PendingWorld fullyClosed) * shared.impCount) = 1 := rfl
  omega

theorem claim_change_rejected : ¬Valid observed valuation shared 0 0 .forced (noExclusions shared)
    (allCases observed shared (fun _ => .conclusion)) := by
  intro valid
  have forced := sound observed valuation shared 0 0 .forced _ _ valid inserted
  have nonforcing := nonforcing_does_not_certify_negation.1 inserted
  exact nonforcing forced

theorem root_change_rejected : ¬Valid observed valuation shared 0 7 .notForced (noExclusions shared)
    (allCases observed shared (fun _ => .conclusion)) := by
  intro valid
  have nonforcing := sound observed valuation shared 0 7 .notForced _ _ valid inserted
  exact nonforcing (fun _ _ bottom => bottom)

def emptyVocabulary : Model cycle (Fin 0) where
  value := Fin.elim0
  persistent atom := Fin.elim0 atom

abbrev reflexive := SignatureExamples.reflexive

def chosen (assignment : Assignment observed reflexive) : Bool :=
  assignment ⟨1, by decide⟩ SignatureExamples.reflexiveReason

theorem closed_root_reconstruction (assignment : Assignment observed reflexive) :
    rows observed emptyVocabulary reflexive assignment 1 0 = chosen assignment := by
  change observed.boundaryImp (fun _ => true) (fun _ => true)
    (inputs observed emptyVocabulary reflexive assignment 1) 0 = chosen assignment
  simp [Presentation.boundaryImp, observed, cycle, futureImp, List.finRange_succ,
    inputs, BoundaryAssignment.bits, reflexive, SignatureExamples.reflexive, Program.decode,
    Instruction.localValue, chosen, SignatureExamples.reflexiveReason]
  rfl

def exclusionReason (assignment : Assignment observed reflexive) : CaseReason 2 :=
  if chosen assignment then .conclusion else .excluded 1

theorem exclusion_case_valid (assignment : Assignment observed reflexive) :
    ValidCase observed emptyVocabulary reflexive 0 1 .forced SignatureExamples.baseRecords
      assignment (exclusionReason assignment) := by
  cases bit : chosen assignment with
  | true =>
    simp only [exclusionReason, bit, ↓reduceIte, ValidCase, RootClaim.value]
    exact (closed_root_reconstruction assignment).trans bit
  | false =>
    simp only [exclusionReason, bit, Bool.false_eq_true, ↓reduceIte, ValidCase]
    have same : profile observed emptyVocabulary reflexive assignment 1 = SignatureExamples.impossible.val := by
      apply Prod.ext
      · funext atom; exact Fin.elim0 atom
      · funext i
        have position : i = SignatureExamples.reflexiveReason := by
          cases i with
          | inl i => cases i <;> contradiction
          | inr i => cases i; rfl
        subst i
        exact bit
    refine ⟨?_, ?_⟩
    · rw [same]; exact SignatureExamples.impossible.property
    · intro absent
      have falseBit : (profile observed emptyVocabulary reflexive assignment 1).2
          SignatureExamples.reflexiveReason = false := bit
      simp [SignatureExamples.baseRecords, falseBit] at absent

theorem excluded_cases_prove_reflexivity :
    (observed.exploration emptyVocabulary).Forces 0 (reflexive.formulas 1) := by
  apply sound observed emptyVocabulary reflexive 0 1 .forced SignatureExamples.baseRecords
    (allCases observed reflexive exclusionReason)
  exact ⟨SignatureExamples.base_exclusion_valid, all_cases_cover _ _ _, fun i => exclusion_case_valid _⟩

end MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.all_cases_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.all_cases_cover

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.pending_only_cardinality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.pending_only_cardinality

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.fully_closed_single_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.fully_closed_single_case

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.fixed_atom_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.fixed_atom_valid

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.nonforcing_does_not_certify_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.nonforcing_does_not_certify_negation

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.duplicate_count_is_not_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.duplicate_count_is_not_coverage

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.empty_table_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.empty_table_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.claim_change_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.claim_change_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.root_change_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.root_change_rejected

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.closed_root_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.closed_root_reconstruction

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.exclusion_case_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.exclusion_case_valid

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.excluded_cases_prove_reflexivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.excluded_cases_prove_reflexivity

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.invalid_local_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.invalid_local_case

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.nonpersistent_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.nonpersistent_case

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.missing_edge_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignmentExamples.missing_edge_rejected
