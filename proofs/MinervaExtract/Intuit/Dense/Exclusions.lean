import Intuit.Dense.ExclusionScan

/-! Public receipts retain the exact admitted evidence and establish sound ranked exclusions. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result WP intuit
open MinervaOrder.Intuitionistic.Finite

def Inputs (certificate : dense.certificate.DenseCertificate) (limits : error.Limits) : Prop :=
  InputsReady certificate.layout.subject limits ∧ certificate.exclusions.val.length ≤ limits.cells.val

def ValidationOutcome (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result (Option dense.exclusions.DenseExclusions) error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 certificate.layout.subject.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err refusal => (¬Inputs certificate limits ∧ pair.2 = scratch) ∨
        (Inputs certificate limits ∧ Refused certificate.layout.subject.query.formula.nodes.val.length scratch.val.length
          ⟨limits.work⟩ (scanCost certificate.layout) refusal)
    | .Ok none => Inputs certificate limits ∧ ¬(CertificateCheck.checkExclusions basis.code meaning.table).accepted = true
    | .Ok (some receipt) => Inputs certificate limits ∧
        (CertificateCheck.checkExclusions basis.code meaning.table).accepted = true ∧ receipt.certificate = certificate ∧
        receipt.work.val ≤ scanCost certificate.layout ∧ ∃ rest,
          dense.exclusions.scan certificate.layout certificate.exclusions scratch ⟨limits.work⟩ = ok (.Ok (true, rest), pair.2) ∧
          receipt.work.val + rest.remaining.val = limits.work.val

theorem extraction_root (certificate : dense.certificate.DenseCertificate) (scratch : Slice Bool) (limits : error.Limits) :
    intuit_dense_validate_exclusions_extraction_root certificate scratch limits =
      dense.exclusions.DenseCertificate.validate_exclusions certificate scratch limits := rfl

theorem certificate (receipt : dense.exclusions.DenseExclusions) :
    dense.exclusions.DenseExclusions.impl.certificate receipt = ok receipt.certificate ∧
      intuit_dense_exclusions_certificate_extraction_root receipt = ok receipt.certificate := ⟨rfl, rfl⟩

theorem work (receipt : dense.exclusions.DenseExclusions) :
    dense.exclusions.DenseExclusions.impl.work receipt = ok receipt.work ∧
      intuit_dense_exclusions_work_extraction_root receipt = ok receipt.work := ⟨rfl, rfl⟩

theorem validate_run (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, intuit_dense_validate_exclusions_extraction_root certificate scratch limits = ok pair ∧
      ValidationOutcome certificate basis meaning scratch limits pair := by
  simp only [extraction_root, dense.exclusions.DenseCertificate.validate_exclusions,
    dense.certificate.DenseCertificate.impl.layout, dense.DenseLayout.impl.subject, bind_tc_ok]
  obtain ⟨input, inputRun, inputOutcome⟩ := preflight certificate.layout.subject limits
  rw [inputRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases input with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨fun ready => inputOutcome ready.1, rfl⟩⟩
  | Ok done =>
    simp only [bind_tc_ok, dense.certificate.DenseCertificate.impl.exclusions]
    by_cases large : Slice.len certificate.exclusions > limits.cells
    · simp only [error.bound, if_pos large, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨fun ready => (not_le_of_gt large) ready.2, rfl⟩⟩
    · simp only [error.bound, if_neg large, bind_tc_ok]
      have ready : Inputs certificate limits := ⟨inputOutcome, le_of_not_gt large⟩
      obtain ⟨⟨result, after⟩, actual, preserved, outcome⟩ := scan_run basis meaning scratch ⟨limits.work⟩
      rw [actual]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, preserved, Or.inr ⟨ready, outcome⟩⟩
      | Ok pair =>
        rcases pair with ⟨flag, rest⟩
        simp only [bind_tc_ok, uncurry_apply_pair]
        have remaining : rest.remaining.val ≤ limits.work.val := outcome.1.1
        have bounded : limits.work.val ≤ rest.remaining.val + scanCost certificate.layout := outcome.1.2
        cases flag with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact ⟨_, rfl, preserved, ready, fun checked => Bool.false_ne_true
            (outcome.2.mpr (meaning.slots_iff.mp checked))⟩
        | true =>
          simp only [ite_true]
          obtain ⟨used, subtracted, difference⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := limits.work) (y := rest.remaining) (by scalar_tac))
          rw [subtracted]
          simp only [bind_tc_ok]
          have difference : used.val = limits.work.val - rest.remaining.val := difference.1
          exact ⟨_, rfl, preserved, ready, meaning.slots_iff.mpr (outcome.2.mp rfl), rfl,
            by change used.val ≤ _; omega, rest, actual, by change used.val + _ = _; omega⟩

theorem returned (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (scratch after : Slice Bool) (limits : error.Limits)
    (receipt : dense.exclusions.DenseExclusions)
    (accepted : intuit_dense_validate_exclusions_extraction_root certificate scratch limits = ok (.Ok (some receipt), after)) :
    receipt.certificate = certificate ∧ Signature.ValidExclusions basis.code (CertificateCheck.records basis.code meaning.table) ∧
      receipt.work.val ≤ limits.work.val ∧ receipt.work.val ≤ scanCost certificate.layout ∧
      Preserves scratch after 0 certificate.layout.subject.query.formula.nodes.val.length := by
  obtain ⟨pair, actual, safe, outcome⟩ := validate_run certificate basis meaning scratch limits
  rw [accepted] at actual
  cases actual
  obtain ⟨_, checked, retained, bounded, rest, _, cost⟩ := outcome
  exact ⟨retained, (CertificateCheck.check_exclusions_iff basis.code meaning.table).mp checked,
    by omega, bounded, safe⟩

theorem sufficient (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (scratch : Slice Bool) (limits : error.Limits)
    (ready : Inputs certificate limits)
    (capacity : certificate.layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (work : scanCost certificate.layout ≤ limits.work.val) :
    (∃ receipt after, intuit_dense_validate_exclusions_extraction_root certificate scratch limits = ok (.Ok (some receipt), after)) ↔
      Signature.ValidExclusions basis.code (CertificateCheck.records basis.code meaning.table) := by
  rw [←CertificateCheck.check_exclusions_iff]
  obtain ⟨⟨result, after⟩, actual, _, outcome⟩ := validate_run certificate basis meaning scratch limits
  rw [actual]
  cases result with
  | Err refusal =>
    rcases outcome with input | resource
    · exact False.elim (input.1 ready)
    · rcases resource.2 with workRefusal | storage
      · have short : limits.work.val < scanCost certificate.layout := workRefusal.2
        omega
      · have := storage.1; omega
  | Ok option =>
    cases option with
    | none => exact iff_of_false (by rintro ⟨_, _, bad⟩; cases bad) outcome.2
    | some receipt => exact iff_of_true ⟨receipt, after, rfl⟩ outcome.2.1

theorem rejected (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (scratch after : Slice Bool) (limits : error.Limits)
    (rejection : intuit_dense_validate_exclusions_extraction_root certificate scratch limits = ok (.Ok none, after)) :
    ¬Signature.ValidExclusions basis.code (CertificateCheck.records basis.code meaning.table) := by
  obtain ⟨pair, actual, _, outcome⟩ := validate_run certificate basis meaning scratch limits
  rw [rejection] at actual
  cases actual
  exact fun valid => outcome.2 ((CertificateCheck.check_exclusions_iff basis.code meaning.table).mpr valid)

theorem excludes_no_model (certificate : dense.certificate.DenseCertificate) (basis : Basis certificate.layout)
    (meaning : TableMeaning basis certificate.exclusions) (scratch after : Slice Bool) (limits : error.Limits)
    (receipt : dense.exclusions.DenseExclusions)
    (accepted : intuit_dense_validate_exclusions_extraction_root certificate scratch limits = ok (.Ok (some receipt), after))
    {W : Type*} [Preorder W] (M : MinervaOrder.Intuitionistic.Model W (Fin certificate.layout.subject.observation.atoms.val))
    (source : Signature.LocalType basis.code) (entry : Signature.Exclusion basis.code)
    (found : CertificateCheck.records basis.code meaning.table source = some entry) (world : W) :
    Signature.actual basis.code M world ≠ source.val := by
  have valid := (returned certificate basis meaning scratch after limits receipt accepted).2.1
  exact Signature.excluded_unrealizable basis.code M _ valid source entry found world

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.extraction_root

/-- info: 'Intuit.Dense.Exclusions.certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.certificate

/-- info: 'Intuit.Dense.Exclusions.work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.work

/-- info: 'Intuit.Dense.Exclusions.validate_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.validate_run

/-- info: 'Intuit.Dense.Exclusions.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.returned

/-- info: 'Intuit.Dense.Exclusions.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.sufficient

/-- info: 'Intuit.Dense.Exclusions.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.rejected

/-- info: 'Intuit.Dense.Exclusions.excludes_no_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.excludes_no_model
