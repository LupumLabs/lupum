import MinervaOrder.IntuitionisticBoundaryAssignments
import MinervaOrder.IntuitionisticCertificates

/-! Every boundary assignment must justify the selected claim or be impossible. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryAssignment

variable {a n k count : ℕ} {F : Frame n}

inductive RootClaim
  | forced
  | notForced
  deriving DecidableEq

def RootClaim.claim : RootClaim → Claim
  | .forced => .forced
  | .notForced => .notForced

def RootClaim.value : RootClaim → Bool
  | .forced => true
  | .notForced => false

inductive CaseReason (n : ℕ)
  | conclusion
  | invalidLocal (world : Fin n)
  | nonpersistent (source target : Fin n)
  | excluded (world : Fin n)
  deriving DecidableEq

structure Cases (P : Presentation F) (code : Program (Fin a) k) (count : ℕ) where
  assignment : Fin count → Assignment P code
  reason : Fin count → CaseReason n

def Cases.Covers (P : Presentation F) (code : Program (Fin a) k) (table : Cases P code count) : Prop :=
  Function.Surjective table.assignment

theorem coverage_bound (P : Presentation F) (code : Program (Fin a) k) (table : Cases P code count)
    (covered : table.Covers P code) :
    2 ^ (Fintype.card (PendingWorld P) * code.impCount) ≤ count := by
  rw [← cardinal P code, ← Fintype.card_fin count]
  exact Fintype.card_le_of_surjective table.assignment covered

def ValidCase (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (records : Signature.Exclusions code)
    (assignment : Assignment P code) : CaseReason n → Prop
  | .conclusion => rows P M code assignment root world = request.value
  | .invalidLocal w => ¬Signature.Local code (profile P M code assignment w)
  | .nonpersistent w v => P.system.step w () v ∧
      ¬Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)
  | .excluded w => ∃ localRules : Signature.Local code (profile P M code assignment w),
      records ⟨profile P M code assignment w, localRules⟩ ≠ none

structure Valid (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (records : Signature.Exclusions code)
    (table : Cases P code count) : Prop where
  exclusions : Signature.ValidExclusions code records
  covered : table.Covers P code
  cases : ∀ i, ValidCase P M code world root request records (table.assignment i) (table.reason i)

theorem actual_case (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) (world : Fin n) (root : Fin k) (request : RootClaim)
    (records : Signature.Exclusions code) (exclusions : Signature.ValidExclusions code records)
    (reason : CaseReason n)
    (valid : ValidCase P M code world root request records (actual P M code C) reason) :
    rows P M code (actual P M code C) root world = request.value := by
  cases reason with
  | conclusion => exact valid
  | invalidLocal w => exact False.elim (valid (actual_local P M code C w))
  | nonpersistent w v => exact False.elim (valid.2 (actual_persistent P M code C w v valid.1))
  | excluded w =>
    obtain ⟨localRules, excluded⟩ := valid
    exact False.elim (excluded (actual_survives P M code C records exclusions w localRules))

theorem sound (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (records : Signature.Exclusions code)
    (table : Cases P code count) (valid : Valid P M code world root request records table)
    (C : Completion (P.exploration M)) :
    request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  obtain ⟨i, same⟩ := valid.covered (actual P M code C)
  have checked := valid.cases i
  rw [same] at checked
  have result := actual_case P M code C world root request records valid.exclusions _ checked
  have truth := actual_rows P M code C root world
  cases request with
  | forced => exact truth.mp result
  | notForced =>
    intro forced
    exact Bool.false_ne_true (result.symm.trans (truth.mpr forced))

end MinervaOrder.Intuitionistic.Finite.BoundaryAssignment

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.coverage_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.coverage_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_case' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_case

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.sound
