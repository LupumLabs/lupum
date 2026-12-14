import MinervaOrder.IntuitionisticCaseCountercompletion

/-! Numbered search returns a complete table or the first uncovered assignment. -/

namespace MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction

open BoundaryAssignment StorageNumbering

variable {a n k : ℕ} {F : Frame n}

def collect : {size : ℕ} → (Fin size → Option (CaseReason n)) → Except (Fin size) (Vector (CaseReason n) size)
  | 0, _ => .ok #v[]
  | size + 1, test =>
    match collect (fun i => test i.castSucc) with
    | .error index => .error index.castSucc
    | .ok earlier =>
      match test (Fin.last size) with
      | none => .error (Fin.last size)
      | some reason => .ok (earlier.push reason)

def Collection {size : ℕ} (test : Fin size → Option (CaseReason n)) :
    Except (Fin size) (Vector (CaseReason n) size) → Prop
  | .ok reasons => ∀ i, test i = some reasons[i.val]
  | .error index => test index = none ∧ ∀ i, i.val < index.val → (test i).isSome = true

theorem collect_spec {size : ℕ} (test : Fin size → Option (CaseReason n)) :
    Collection test (collect test) := by
  induction size with
  | zero => exact fun i => Fin.elim0 i
  | succ size ih =>
    have prior := ih (fun i => test i.castSucc)
    simp only [collect]
    cases earlier : collect (fun i => test i.castSucc) with
    | error index =>
      rw [earlier] at prior
      refine ⟨prior.1, ?_⟩
      intro i before
      exact prior.2 ⟨i.val, by omega⟩ before
    | ok reasons =>
      rw [earlier] at prior
      cases last : test (Fin.last size) with
      | none =>
        refine ⟨last, ?_⟩
        intro i before
        have found : test i = some reasons[i.val] := prior ⟨i.val, before⟩
        rw [found]
        rfl
      | some reason =>
        intro i
        induction i using Fin.lastCases with
        | last => simpa using last
        | cast i => simpa using prior i

def produce (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code) :
    Except (Fin (2 ^ (Fintype.card (PendingWorld P) * code.impCount))) (ReasonTable P code) :=
  collect (fun i => CaseSelection.select P M code world root request table ((assignmentIndex P code).symm i))

theorem produced_cases (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (reasons : ReasonTable P code) (produced : produce P M code world root request table = .ok reasons) :
    ∀ i, ValidCase P M code world root request (records code table)
      ((assignmentIndex P code).symm i) reasons[i.val] := by
  have meaning := collect_spec (fun i => CaseSelection.select P M code world root request table
    ((assignmentIndex P code).symm i))
  change Collection _ (produce P M code world root request table) at meaning
  rw [produced] at meaning
  exact fun i => CaseSelection.selected_valid P M code world root request table _ _ (meaning i)

theorem produced_accepted (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (valid : Signature.ValidExclusions code (records code table))
    (reasons : ReasonTable P code) (produced : produce P M code world root request table = .ok reasons) :
    (check P M code world root request ⟨table, reasons⟩).accepted = true := by
  apply (check_iff P M code world root request _).mpr
  exact ⟨valid, covers P code _, produced_cases P M code world root request table reasons produced⟩

theorem failed_first (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (index : Fin (2 ^ (Fintype.card (PendingWorld P) * code.impCount)))
    (failed : produce P M code world root request table = .error index) :
    CaseSelection.select P M code world root request table ((assignmentIndex P code).symm index) = none ∧
      ∀ i, i.val < index.val → ∃ reason, ValidCase P M code world root request (records code table)
        ((assignmentIndex P code).symm i) reason := by
  have meaning := collect_spec (fun i => CaseSelection.select P M code world root request table
    ((assignmentIndex P code).symm i))
  change Collection _ (produce P M code world root request table) at meaning
  rw [failed] at meaning
  refine ⟨meaning.1, ?_⟩
  intro i before
  have found := meaning.2 i before
  cases selected : CaseSelection.select P M code world root request table ((assignmentIndex P code).symm i) with
  | none => simp [selected] at found
  | some reason => exact ⟨reason, CaseSelection.selected_valid P M code world root request table _ _ selected⟩

theorem failed_countercompletion (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (complete : ∀ source, records code table source = none → source ∈ Signature.Elimination.survivors code)
    (index : Fin (2 ^ (Fintype.card (PendingWorld P) * code.impCount)))
    (failed : produce P M code world root request table = .error index) :
    ∃ C : Completion (P.exploration M), Finite C.World ∧ Nat.card C.World ≤ n + 2 ^ (a + code.impCount) ∧
      (∀ i w, C.Forces w (code.formulas i) ↔ rows P M code ((assignmentIndex P code).symm index) i w = true) ∧
      ¬request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) :=
  CaseSelection.none_countercompletion P M code world root request table _ complete
    (failed_first P M code world root request table index failed).1

theorem produced_iff_universal (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (valid : Signature.ValidExclusions code (records code table))
    (complete : ∀ source, records code table source = none → source ∈ Signature.Elimination.survivors code) :
    (∃ reasons, produce P M code world root request table = .ok reasons) ↔
      ∀ C : Completion (P.exploration M),
        request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  constructor
  · rintro ⟨reasons, produced⟩
    exact sound P M code world root request ⟨table, reasons⟩
      (produced_accepted P M code world root request table valid reasons produced)
  · intro universal
    cases result : produce P M code world root request table with
    | ok reasons => exact ⟨reasons, rfl⟩
    | error index =>
      obtain ⟨C, _, _, _, refutes⟩ := failed_countercompletion P M code world root request table complete index result
      exact False.elim (refutes (universal C))

end MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.collect_spec' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.collect_spec

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.produced_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.produced_cases

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.produced_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.produced_accepted

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.failed_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.failed_first

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.failed_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.failed_countercompletion

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.produced_iff_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseProduction.produced_iff_universal
