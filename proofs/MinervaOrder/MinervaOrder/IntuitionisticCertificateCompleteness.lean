import MinervaOrder.IntuitionisticBoundaryRealization
import MinervaOrder.IntuitionisticTableAdmission

/-! Complete exclusion tables supply every impossible boundary case with a reason. -/

namespace MinervaOrder.Intuitionistic.Finite

variable {a n k : ℕ} {F : Frame n}

namespace BoundaryAssignment

theorem case_complete (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim)
    (universal : ∀ C : Completion (P.exploration M),
      request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root))
    (records : Signature.Exclusions code)
    (complete : ∀ source, records source = none → source ∈ Signature.Elimination.survivors code)
    (assignment : Assignment P code) :
    ∃ reason, ValidCase P M code world root request records assignment reason := by
  classical
  by_contra absent
  rw [not_exists] at absent
  have localRules : ∀ w, Signature.Local code (profile P M code assignment w) := by
    intro w
    by_contra invalid
    exact absent (.invalidLocal w) invalid
  have persistent : ∀ w v, P.system.step w () v →
      Signature.Includes code (profile P M code assignment w) (profile P M code assignment v) := by
    intro w v edge
    by_contra invalid
    exact absent (.nonpersistent w v) ⟨edge, invalid⟩
  have pending : ∀ w, (P.rows w).closed = false →
      ∃ localRules : Signature.Local code (profile P M code assignment w),
        (⟨profile P M code assignment w, localRules⟩ : Signature.LocalType code) ∈
          Signature.Elimination.survivors code := by
    intro w _
    refine ⟨localRules w, complete _ ?_⟩
    by_contra excluded
    exact absent (.excluded w) ⟨localRules w, excluded⟩
  obtain ⟨C, _, realizes⟩ := surviving_completion P M code assignment pending persistent
  have result : rows P M code assignment root world = request.value := by
    have claim := universal C
    cases request with
    | forced => exact (realizes root world).mp claim
    | notForced =>
      apply Bool.eq_false_iff.mpr
      intro truth
      exact claim ((realizes root world).mpr truth)
  exact absent .conclusion result

end BoundaryAssignment

namespace CertificateCheck

open BoundaryAssignment StorageNumbering

noncomputable def exclusionTable (code : Program (Fin a) k) (source : Signature.Exclusions code) :
    ExclusionTable code := by
  classical
  exact Vector.ofFn fun i =>
    let key := (signatureIndex code).symm i
    if localRules : Signature.Local code key then source ⟨key, localRules⟩ else none

theorem records_exclusionTable (code : Program (Fin a) k) (source : Signature.Exclusions code) :
    records code (exclusionTable code source) = source := by
  classical
  funext key
  simp [records, exclusionTable, key.property]

theorem exclusionTable_rank (code : Program (Fin a) k) (source : Signature.Exclusions code)
    (bound : ∀ key entry, source key = some entry → entry.rank.val ≤ 2 ^ (a + code.impCount))
    (i : Fin (2 ^ (a + code.impCount))) (entry : Signature.Exclusion code)
    (found : (exclusionTable code source)[i.val] = some entry) :
    entry.rank.val ≤ 2 ^ (a + code.impCount) := by
  classical
  simp only [exclusionTable, Vector.getElem_ofFn] at found
  split at found
  · exact bound _ entry found
  · cases found

theorem complete (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim)
    (universal : ∀ C : Completion (P.exploration M),
      request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root)) :
    ∃ certificate : Certificate P code,
      (check P M code world root request certificate).accepted = true ∧
      ∀ (i : Fin (2 ^ (a + code.impCount))) entry,
        certificate.exclusions[i.val] = some entry → entry.rank.val ≤ 2 ^ (a + code.impCount) := by
  classical
  obtain ⟨excluded, valid, survivors, ranks⟩ := Signature.Elimination.complete_exclusions code
  let table := exclusionTable code excluded
  have coverage : ∀ assignment, ∃ reason,
      ValidCase P M code world root request (records code table) assignment reason := by
    intro assignment
    rw [show records code table = excluded from records_exclusionTable code excluded]
    exact case_complete P M code world root request universal excluded
      (fun source => (survivors source).mp) assignment
  let reasons : ReasonTable P code := Vector.ofFn fun i =>
    (coverage ((assignmentIndex P code).symm i)).choose
  refine ⟨⟨table, reasons⟩, ?_, ?_⟩
  · apply (check_iff P M code world root request _).mpr
    refine ⟨?_, covers P code _, ?_⟩
    · simpa only [table, records_exclusionTable] using valid
    · intro i
      simpa only [cases, reasons, Vector.getElem_ofFn] using
        (coverage ((assignmentIndex P code).symm i)).choose_spec
  · exact exclusionTable_rank code excluded ranks

theorem accepted_iff_universal (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) :
    (∃ certificate : Certificate P code, (check P M code world root request certificate).accepted = true) ↔
      ∀ C : Completion (P.exploration M),
        request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  constructor
  · rintro ⟨certificate, accepted⟩
    exact sound P M code world root request certificate accepted
  · intro universal
    obtain ⟨certificate, accepted, _⟩ := complete P M code world root request universal
    exact ⟨certificate, accepted⟩

end CertificateCheck

namespace TableAdmission

theorem accepted_iff_universal (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : BoundaryAssignment.RootClaim) (limits : Limits)
    (ready : ∃ layout, prepare P code limits = .ok layout) :
    (∃ certificate : CertificateCheck.Certificate P code,
      check P M code world root request certificate limits = .accepted) ↔
      ∀ C : Completion (P.exploration M),
        request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  constructor
  · rintro ⟨certificate, accepted⟩
    exact accepted_sound P M code world root request certificate limits accepted
  · intro universal
    obtain ⟨certificate, accepted, _⟩ := CertificateCheck.complete P M code world root request universal
    obtain ⟨layout, prepared⟩ := ready
    exact ⟨certificate, by simp only [check, prepared, accepted, ↓reduceIte]⟩

end TableAdmission

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.case_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.case_complete

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.records_exclusionTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.records_exclusionTable

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.exclusionTable_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.exclusionTable_rank

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.complete

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.accepted_iff_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.accepted_iff_universal

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.accepted_iff_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.accepted_iff_universal
