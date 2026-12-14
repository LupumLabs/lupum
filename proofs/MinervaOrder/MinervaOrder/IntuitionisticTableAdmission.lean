import MinervaOrder.IntuitionisticCertificateCheck

/-!
Admit dense table sizes and row inspections before evaluating a certificate.
Inspections exclude formula reconstruction, slot membership, and scalar-operation costs.
-/

namespace MinervaOrder.Intuitionistic.Finite.TableAdmission

variable {a n k : ℕ} {F : Frame n}

def power : ℕ → ℕ → Option ℕ
  | 0, maximum => if 1 ≤ maximum then some 1 else none
  | bits + 1, maximum =>
    if maximum < 2 then none else (power bits (maximum / 2)).map (2 * ·)

theorem power_iff (bits maximum value : ℕ) :
    power bits maximum = some value ↔ value = 2 ^ bits ∧ value ≤ maximum := by
  induction bits generalizing maximum value with
  | zero => simp [power]; omega
  | succ bits ih =>
    simp only [power]
    split
    · rename_i small
      have positive : 0 < 2 ^ bits := pow_pos (by decide) _
      simp only [pow_succ]
      constructor
      · intro impossible; cases impossible
      · rintro ⟨rfl, bound⟩; omega
    · rename_i large
      rw [Option.map_eq_some_iff]
      simp only [ih, pow_succ]
      constructor
      · rintro ⟨prior, ⟨rfl, bound⟩, rfl⟩
        constructor
        · omega
        · omega
      · rintro ⟨rfl, bound⟩
        refine ⟨2 ^ bits, ⟨rfl, ?_⟩, ?_⟩ <;> omega

def add (maximum left right : ℕ) : Option ℕ :=
  if left ≤ maximum ∧ right ≤ maximum - left then some (left + right) else none

theorem add_iff (maximum left right value : ℕ) :
    add maximum left right = some value ↔ value = left + right ∧ value ≤ maximum := by
  simp [add]
  omega

def multiply (maximum left right : ℕ) : Option ℕ :=
  if left = 0 then some 0
  else if right ≤ maximum / left then some (left * right) else none

theorem multiply_iff (maximum left right value : ℕ) :
    multiply maximum left right = some value ↔ value = left * right ∧ value ≤ maximum := by
  by_cases zero : left = 0
  · simp [multiply, zero]; omega
  · have positive : 0 < left := Nat.pos_of_ne_zero zero
    simp [multiply, zero, Nat.le_div_iff_mul_le positive, Nat.mul_comm]
    omega

structure Limits where
  /-- Each dense table is bounded separately. -/
  cells : ℕ
  inspections : ℕ

inductive Refusal
  | signatures
  | assignments
  | inspections
  deriving DecidableEq

structure Layout where
  signatures : ℕ
  assignments : ℕ
  inspections : ℕ
  deriving DecidableEq

def require (resource : Refusal) : Option ℕ → Except Refusal ℕ
  | none => .error resource
  | some value => .ok value

/-- Inspections count source rows, potential witness targets, and boundary cases. -/
def admit (signatureBits assignmentBits : ℕ) (limits : Limits) : Except Refusal Layout := do
  let signatures ← require .signatures (power signatureBits limits.cells)
  let assignments ← require .assignments (power assignmentBits limits.cells)
  let pairs ← require .inspections (multiply limits.inspections signatures signatures)
  let exclusions ← require .inspections (add limits.inspections signatures pairs)
  let inspections ← require .inspections (add limits.inspections exclusions assignments)
  return ⟨signatures, assignments, inspections⟩

def Valid (signatureBits assignmentBits : ℕ) (limits : Limits) (layout : Layout) : Prop :=
  layout.signatures = 2 ^ signatureBits ∧ layout.assignments = 2 ^ assignmentBits ∧
    layout.inspections = layout.signatures + layout.signatures * layout.signatures + layout.assignments ∧
    layout.signatures ≤ limits.cells ∧ layout.assignments ≤ limits.cells ∧
    layout.inspections ≤ limits.inspections

theorem admit_sound (signatureBits assignmentBits : ℕ) (limits : Limits) (layout : Layout)
    (accepted : admit signatureBits assignmentBits limits = .ok layout) :
    Valid signatureBits assignmentBits limits layout := by
  cases signaturesEq : power signatureBits limits.cells with
  | none => simp [admit, signaturesEq, require, bind, Except.bind] at accepted
  | some signatures =>
    cases assignmentsEq : power assignmentBits limits.cells with
    | none => simp [admit, signaturesEq, assignmentsEq, require, bind, Except.bind] at accepted
    | some assignments =>
      cases pairsEq : multiply limits.inspections signatures signatures with
      | none => simp [admit, signaturesEq, assignmentsEq, pairsEq, require, bind, Except.bind] at accepted
      | some pairs =>
        cases exclusionsEq : add limits.inspections signatures pairs with
        | none => simp [admit, signaturesEq, assignmentsEq, pairsEq, exclusionsEq, require, bind, Except.bind] at accepted
        | some exclusions =>
          cases inspectionsEq : add limits.inspections exclusions assignments with
          | none => simp [admit, signaturesEq, assignmentsEq, pairsEq, exclusionsEq, inspectionsEq, require, bind, Except.bind] at accepted
          | some inspections =>
            simp only [admit, signaturesEq, assignmentsEq, pairsEq, exclusionsEq, inspectionsEq,
              require, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at accepted
            subst layout
            have hs := (power_iff _ _ _).mp signaturesEq
            have ha := (power_iff _ _ _).mp assignmentsEq
            have hp := (multiply_iff _ _ _ _).mp pairsEq
            have he := (add_iff _ _ _ _).mp exclusionsEq
            have hi := (add_iff _ _ _ _).mp inspectionsEq
            exact ⟨hs.1, ha.1, by dsimp; omega, hs.2, ha.2, hi.2⟩

theorem admit_complete (signatureBits assignmentBits : ℕ) (limits : Limits) (layout : Layout)
    (valid : Valid signatureBits assignmentBits limits layout) :
    admit signatureBits assignmentBits limits = .ok layout := by
  obtain ⟨signatures, assignments, inspections, signatureBound, assignmentBound, inspectionBound⟩ := valid
  have hs := (power_iff signatureBits limits.cells layout.signatures).mpr ⟨signatures, signatureBound⟩
  have ha := (power_iff assignmentBits limits.cells layout.assignments).mpr ⟨assignments, assignmentBound⟩
  have hp := (multiply_iff limits.inspections layout.signatures layout.signatures _).mpr
    ⟨rfl, by omega⟩
  have he := (add_iff limits.inspections layout.signatures (layout.signatures * layout.signatures) _).mpr
    ⟨rfl, by omega⟩
  have hi := (add_iff limits.inspections
    (layout.signatures + layout.signatures * layout.signatures) layout.assignments layout.inspections).mpr
    ⟨inspections, inspectionBound⟩
  simp only [admit, hs, ha, hp, he, hi, require, bind, Except.bind, pure, Except.pure]

abbrev Admitted (P : Presentation F) (code : Program (Fin a) k) (limits : Limits) :=
  {layout : Layout // Valid (a + code.impCount)
    (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount) limits layout}

def prepare (P : Presentation F) (code : Program (Fin a) k) (limits : Limits) :
    Except Refusal (Admitted P code limits) :=
  match result : admit (a + code.impCount)
      (Fintype.card (BoundaryAssignment.PendingWorld P) * code.impCount) limits with
  | .error refusal => .error refusal
  | .ok layout => .ok ⟨layout, admit_sound _ _ limits layout result⟩

theorem inspections_fit (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : BoundaryAssignment.RootClaim)
    (certificate : CertificateCheck.Certificate P code) (limits : Limits) (admitted : Admitted P code limits) :
    (CertificateCheck.check P M code world root request certificate).inspections ≤ limits.inspections := by
  obtain ⟨signatures, assignments, inspections, _, _, bound⟩ := admitted.property
  rw [signatures, assignments] at inspections
  have visited := CertificateCheck.inspection_bound P M code world root request certificate
  omega

inductive Outcome
  | refused (resource : Refusal)
  | rejected
  | accepted
  deriving DecidableEq

def check (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : BoundaryAssignment.RootClaim)
    (certificate : CertificateCheck.Certificate P code) (limits : Limits) : Outcome :=
  match prepare P code limits with
  | .error refusal => .refused refusal
  | .ok _ => if (CertificateCheck.check P M code world root request certificate).accepted then .accepted else .rejected

theorem accepted_sound (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : BoundaryAssignment.RootClaim)
    (certificate : CertificateCheck.Certificate P code) (limits : Limits)
    (accepted : check P M code world root request certificate limits = .accepted)
    (C : Completion (P.exploration M)) :
    request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  unfold check at accepted
  split at accepted
  · contradiction
  · split at accepted
    · rename_i checked
      exact CertificateCheck.sound P M code world root request certificate checked C
    · contradiction

theorem accepted_inspections (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : BoundaryAssignment.RootClaim)
    (certificate : CertificateCheck.Certificate P code) (limits : Limits)
    (accepted : check P M code world root request certificate limits = .accepted) :
    (CertificateCheck.check P M code world root request certificate).inspections ≤ limits.inspections := by
  unfold check at accepted
  cases ready : prepare P code limits with
  | error refusal => simp [ready] at accepted
  | ok admitted => exact inspections_fit P M code world root request certificate limits admitted

end MinervaOrder.Intuitionistic.Finite.TableAdmission

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.power_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.power_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.add_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.multiply_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.multiply_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.admit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.admit_sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.admit_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.admit_complete

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.inspections_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.inspections_fit

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.accepted_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.accepted_sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.TableAdmission.accepted_inspections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.TableAdmission.accepted_inspections
