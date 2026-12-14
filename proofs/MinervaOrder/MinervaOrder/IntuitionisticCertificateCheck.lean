import MinervaOrder.IntuitionisticNumbering

/-! Dense table shape supplies coverage; exclusion records supply only impossibility. -/

namespace MinervaOrder.Intuitionistic.Finite.CertificateCheck

open BoundaryAssignment StorageNumbering

variable {a n k : ℕ} {F : Frame n}

structure Checked where
  accepted : Bool
  inspections : ℕ
  deriving DecidableEq

def one (accepted : Bool) : Checked := ⟨accepted, 1⟩

def andThen (first : Checked) (next : Unit → Checked) : Checked :=
  if first.accepted then
    let last := next ()
    ⟨last.accepted, first.inspections + last.inspections⟩
  else first

theorem andThen_iff (first : Checked) (next : Unit → Checked) :
    (andThen first next).accepted = true ↔ first.accepted = true ∧ (next ()).accepted = true := by
  cases first with
  | mk accepted inspections => cases accepted <;> simp [andThen]

theorem andThen_bound (first : Checked) (next : Unit → Checked) (left right : ℕ)
    (earlier : first.inspections ≤ left) (later : (next ()).inspections ≤ right) :
    (andThen first next).inspections ≤ left + right := by
  unfold andThen
  split
  · exact Nat.add_le_add earlier later
  · omega

def all : {size : ℕ} → (Fin size → Checked) → Checked
  | 0, _ => ⟨true, 0⟩
  | size + 1, test => andThen (all (fun i => test i.castSucc)) (fun _ => test (Fin.last size))

theorem all_iff {size : ℕ} (test : Fin size → Checked) :
    (all test).accepted = true ↔ ∀ i, (test i).accepted = true := by
  induction size with
  | zero => simp [all]
  | succ size ih =>
    simp only [all, andThen_iff, ih]
    constructor
    · rintro ⟨earlier, last⟩ i
      induction i using Fin.lastCases with
      | last => exact last
      | cast i => exact earlier i
    · intro checked
      exact ⟨fun i => checked i.castSucc, checked (Fin.last size)⟩

theorem all_bound {size : ℕ} (test : Fin size → Checked) (maximum : ℕ)
    (bounded : ∀ i, (test i).inspections ≤ maximum) : (all test).inspections ≤ size * maximum := by
  induction size with
  | zero => simp [all]
  | succ size ih =>
    have bound := andThen_bound (all (fun i => test i.castSucc)) (fun _ => test (Fin.last size))
      (size * maximum) maximum (ih _ (fun i => bounded i.castSucc)) (bounded (Fin.last size))
    simpa only [all, Nat.succ_mul] using bound

abbrev ExclusionTable (code : Program (Fin a) k) :=
  Vector (Option (Signature.Exclusion code)) (2 ^ (a + code.impCount))

abbrev ReasonTable (P : Presentation F) (code : Program (Fin a) k) :=
  Vector (CaseReason n) (2 ^ (Fintype.card (PendingWorld P) * code.impCount))

structure Certificate (P : Presentation F) (code : Program (Fin a) k) where
  exclusions : ExclusionTable code
  reasons : ReasonTable P code

def records (code : Program (Fin a) k) (table : ExclusionTable code) :
    Signature.Exclusions code := fun source => table[(signatureIndex code source.val).val]

def precedes {code : Program (Fin a) k} (entry : Signature.Exclusion code) :
    Option (Signature.Exclusion code) → Bool
  | none => false
  | some predecessor => decide (predecessor.rank.val < entry.rank.val)

theorem precedes_iff {code : Program (Fin a) k} (entry : Signature.Exclusion code)
    (record : Option (Signature.Exclusion code)) :
    precedes entry record = true ↔ match record with
      | none => False
      | some predecessor => predecessor.rank.val < entry.rank.val := by
  cases record <;> simp [precedes]

def checkRow (code : Program (Fin a) k) (table : ExclusionTable code)
    (source : Signature a code) (entry : Signature.Exclusion code) : Checked :=
  andThen ⟨!source.2 entry.reason, 0⟩ (fun _ => all (fun i : Fin (2 ^ (a + code.impCount)) =>
    let target := (signatureIndex code).symm i
    one (if Signature.Local code target ∧ Signature.Witness code source entry.reason target then
      precedes entry table[i.val]
    else true)))

def checkExclusions (code : Program (Fin a) k) (table : ExclusionTable code) : Checked :=
  all (fun i : Fin (2 ^ (a + code.impCount)) =>
    let source := (signatureIndex code).symm i
    if Signature.Local code source then
      match table[i.val] with
      | none => one true
      | some entry =>
        let checked := checkRow code table source entry
        ⟨checked.accepted, checked.inspections + 1⟩
    else one true)

theorem check_row_iff (code : Program (Fin a) k) (table : ExclusionTable code)
    (source : Signature a code) (entry : Signature.Exclusion code) :
    (checkRow code table source entry).accepted = true ↔
      source.2 entry.reason = false ∧
        ∀ target : Signature.LocalType code, Signature.Witness code source entry.reason target.val →
          match records code table target with
          | none => False
          | some predecessor => predecessor.rank.val < entry.rank.val := by
  simp only [checkRow, andThen_iff, Bool.not_eq_true', all_iff, one]
  apply and_congr_right
  intro _
  constructor
  · intro checked target witness
    have found := checked (signatureIndex code target.val)
    simp only [Equiv.symm_apply_apply, target.property, witness, and_self, ↓reduceIte] at found
    simpa only [records] using (precedes_iff entry _).mp found
  · intro checked i
    split
    · rename_i valid
      have found := checked ⟨(signatureIndex code).symm i, valid.1⟩ valid.2
      apply (precedes_iff entry _).mpr
      simpa only [records, Equiv.apply_symm_apply] using found
    · rfl

theorem check_exclusions_iff (code : Program (Fin a) k) (table : ExclusionTable code) :
    (checkExclusions code table).accepted = true ↔ Signature.ValidExclusions code (records code table) := by
  rw [checkExclusions, all_iff]
  constructor
  · intro checked source
    have found := checked (signatureIndex code source.val)
    simp only [Equiv.symm_apply_apply, source.property, ↓reduceIte] at found
    unfold records
    cases row : table[(signatureIndex code source.val).val] with
    | none => trivial
    | some entry =>
      simp only [row] at found
      exact (check_row_iff code table source.val entry).mp found
  · intro checked i
    dsimp only
    split
    · rename_i lawful
      let source : Signature.LocalType code := ⟨(signatureIndex code).symm i, lawful⟩
      have found := checked source
      change (match records code table source with
        | none => True
        | some entry => _) at found
      simp only [records, source, Equiv.apply_symm_apply] at found
      cases row : table[i.val] with
      | none => rfl
      | some entry =>
        simp only [row] at found
        exact (check_row_iff code table _ entry).mpr found
    · rfl

theorem check_row_bound (code : Program (Fin a) k) (table : ExclusionTable code)
    (source : Signature a code) (entry : Signature.Exclusion code) :
    (checkRow code table source entry).inspections ≤ 2 ^ (a + code.impCount) := by
  unfold checkRow
  apply le_trans (andThen_bound _ _ 0 (2 ^ (a + code.impCount)) (by rfl) ?_)
  · simp only [Nat.zero_add, le_refl]
  · apply le_trans (all_bound _ 1 (fun _ => le_rfl))
    simp only [Nat.mul_one, le_refl]

theorem check_exclusions_bound (code : Program (Fin a) k) (table : ExclusionTable code) :
    (checkExclusions code table).inspections ≤
      2 ^ (a + code.impCount) * (2 ^ (a + code.impCount) + 1) := by
  unfold checkExclusions
  apply all_bound
  intro i
  dsimp only
  split
  · cases row : table[i.val] with
    | none => simp [one]
    | some entry => exact Nat.add_le_add_right (check_row_bound code table _ entry) 1
  · simp [one]

def checkCase (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) : CaseReason n → Bool
  | .conclusion => rows P M code assignment root world == request.value
  | .invalidLocal w => !decide (Signature.Local code (profile P M code assignment w))
  | .nonpersistent w v => decide (some v ∈ (P.rows w).slots) &&
      !decide (Signature.Includes code (profile P M code assignment w) (profile P M code assignment v))
  | .excluded w => decide (Signature.Local code (profile P M code assignment w)) &&
      table[(signatureIndex code (profile P M code assignment w)).val].isSome

theorem check_case_iff (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) (reason : CaseReason n) :
    checkCase P M code world root request table assignment reason = true ↔
      ValidCase P M code world root request (records code table) assignment reason := by
  cases reason <;>
    simp [checkCase, ValidCase, Presentation.system, rowSystem, records, Option.isSome_iff_ne_none]
  constructor <;> rintro ⟨lawful, found⟩ <;> exact ⟨lawful, found⟩

def check (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (certificate : Certificate P code) : Checked :=
  andThen (checkExclusions code certificate.exclusions) (fun _ =>
    all (fun i => one (checkCase P M code world root request certificate.exclusions
      ((assignmentIndex P code).symm i) certificate.reasons[i.val])))

theorem check_iff (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (certificate : Certificate P code) :
    (check P M code world root request certificate).accepted = true ↔
      Valid P M code world root request (records code certificate.exclusions)
        (cases P code (fun i => certificate.reasons[i.val])) := by
  simp only [check, andThen_iff, check_exclusions_iff, all_iff, one, check_case_iff]
  constructor
  · rintro ⟨exclusions, checked⟩
    exact ⟨exclusions, covers P code _, checked⟩
  · intro valid
    exact ⟨valid.exclusions, valid.cases⟩

theorem sound (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (certificate : Certificate P code)
    (accepted : (check P M code world root request certificate).accepted = true)
    (C : Completion (P.exploration M)) :
    request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) :=
  BoundaryAssignment.sound P M code world root request _ _
    ((check_iff P M code world root request certificate).mp accepted) C

theorem inspection_bound (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (certificate : Certificate P code) :
    (check P M code world root request certificate).inspections ≤
      2 ^ (a + code.impCount) + 2 ^ (a + code.impCount) * 2 ^ (a + code.impCount) +
        2 ^ (Fintype.card (PendingWorld P) * code.impCount) := by
  unfold check
  apply le_trans (andThen_bound _ _
    (2 ^ (a + code.impCount) * (2 ^ (a + code.impCount) + 1))
    (2 ^ (Fintype.card (PendingWorld P) * code.impCount))
    (check_exclusions_bound code certificate.exclusions) ?_)
  · simp only [Nat.mul_add, Nat.mul_one]
    omega
  · apply le_trans (all_bound _ 1 (fun _ => le_rfl))
    simp only [Nat.mul_one, le_refl]

end MinervaOrder.Intuitionistic.Finite.CertificateCheck

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.andThen_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.andThen_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.andThen_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.andThen_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.all_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.all_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.all_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.all_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.precedes_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.precedes_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_row_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_row_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_exclusions_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_exclusions_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_row_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_row_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_exclusions_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_exclusions_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_case_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_case_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.check_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.inspection_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.inspection_bound
