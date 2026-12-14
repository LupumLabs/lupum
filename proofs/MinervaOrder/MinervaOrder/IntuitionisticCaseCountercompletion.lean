import MinervaOrder.IntuitionisticCaseSelection
import MinervaOrder.IntuitionisticCertificateCompleteness
import MinervaOrder.IntuitionisticSerialCompletion
import Mathlib.SetTheory.Cardinal.NatCard

/-! Exhaustion becomes counterevidence only after exclusion completeness. -/

namespace MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection

open BoundaryAssignment

variable {a n k : ℕ} {F : Frame n}

structure Uncovered (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) : Prop where
  conclusion : rows P M code assignment root world ≠ request.value
  localRules : ∀ w, Signature.Local code (profile P M code assignment w)
  absent : ∀ w (lawful : Signature.Local code (profile P M code assignment w)),
    records code table ⟨profile P M code assignment w, lawful⟩ = none
  persistent : ∀ w v, P.system.step w () v →
    Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)

theorem none_iff_uncovered (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) :
    select P M code world root request table assignment = none ↔
      Uncovered P M code world root request table assignment := by
  classical
  rw [none_iff]
  constructor
  · intro absent
    refine ⟨absent .conclusion, ?_, ?_, ?_⟩
    · intro w
      exact not_not.mp (absent (.invalidLocal w))
    · intro w lawful
      by_contra present
      exact absent (.excluded w) ⟨lawful, present⟩
    · intro w v edge
      by_contra invalid
      exact absent (.nonpersistent w v) ⟨edge, invalid⟩
  · intro uncovered reason
    cases reason with
    | conclusion => exact uncovered.conclusion
    | invalidLocal w => exact fun invalid => invalid (uncovered.localRules w)
    | nonpersistent w v => exact fun invalid => invalid.2 (uncovered.persistent w v invalid.1)
    | excluded w => exact fun ⟨lawful, present⟩ => present (uncovered.absent w lawful)

theorem uncovered_countercompletion (P : Presentation F) (M : Model F (Fin a))
    (code : Program (Fin a) k) (world : Fin n) (root : Fin k) (request : RootClaim)
    (table : ExclusionTable code) (assignment : Assignment P code)
    (complete : ∀ source, records code table source = none → source ∈ Signature.Elimination.survivors code)
    (uncovered : Uncovered P M code world root request table assignment) :
    ∃ C : Completion (P.exploration M), Finite C.World ∧ Nat.card C.World ≤ n + 2 ^ (a + code.impCount) ∧
      (∀ i w, C.Forces w (code.formulas i) ↔ rows P M code assignment i w = true) ∧
      ¬request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) := by
  have pending : ∀ w, (P.rows w).closed = false →
      ∃ lawful : Signature.Local code (profile P M code assignment w),
        (⟨profile P M code assignment w, lawful⟩ : Signature.LocalType code) ∈
          Signature.Elimination.survivors code :=
    fun w _ => ⟨uncovered.localRules w, complete _ (uncovered.absent w _)⟩
  obtain ⟨s, bound, keys, _, _, supported, compatible⟩ :=
    compatible_palette P M code assignment (Signature.Elimination.survivors code)
      (Signature.Elimination.survivors_supported code) pending uncovered.persistent
  let C := Palette.Insertion.completion P M code (inputs P M code assignment)
    (Signature.palette code keys) compatible
  have realizes : ∀ i w, C.Forces w (code.formulas i) ↔ rows P M code assignment i w = true :=
    Palette.Insertion.forces_known_iff P M code (inputs P M code assignment)
      (Signature.palette code keys) supported compatible
  refine ⟨C, inferInstanceAs (Finite (Fin n ⊕ Fin s)), ?_, realizes, ?_⟩
  · change Nat.card (Fin n ⊕ Fin s) ≤ n + 2 ^ (a + code.impCount)
    simpa using Nat.add_le_add_left bound n
  · intro claim
    apply uncovered.conclusion
    cases request with
    | forced => exact (realizes root world).mp claim
    | notForced =>
      apply Bool.eq_false_iff.mpr
      exact fun truth => claim ((realizes root world).mpr truth)

theorem none_countercompletion (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code)
    (complete : ∀ source, records code table source = none → source ∈ Signature.Elimination.survivors code)
    (exhausted : select P M code world root request table assignment = none) :
    ∃ C : Completion (P.exploration M), Finite C.World ∧ Nat.card C.World ≤ n + 2 ^ (a + code.impCount) ∧
      (∀ i w, C.Forces w (code.formulas i) ↔ rows P M code assignment i w = true) ∧
      ¬request.claim.Holds C.model ⟨C.embed world⟩ (code.formulas root) :=
  uncovered_countercompletion P M code world root request table assignment complete
    ((none_iff_uncovered P M code world root request table assignment).mp exhausted)

theorem settled_complete (code : Program (Fin a) k) (state : Signature.Serial.State code)
    (settled : Signature.Serial.Settled code state) (source : Signature.LocalType code)
    (absent : records code (exclusionTable code state.records) source = none) :
    source ∈ Signature.Elimination.survivors code := by
  rw [records_exclusionTable] at absent
  rw [← (Signature.Serial.settled_iff_survivors code state).mp settled]
  exact (Signature.Serial.mem_remaining code state.records source).mpr absent

end MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.none_iff_uncovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.none_iff_uncovered

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.uncovered_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.uncovered_countercompletion

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.none_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.none_countercompletion

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.settled_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.settled_complete
