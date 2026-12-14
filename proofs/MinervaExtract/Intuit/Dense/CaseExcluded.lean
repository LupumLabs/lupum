import Intuit.Dense.CaseProfile

/-! An exclusion reason needs both a local profile and a record at its exact retained index. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem exclusion_present {layout : dense.DenseLayout} {basis : Exclusions.Basis layout}
    {raw : Admission.Exclusions} (meaning : Exclusions.TableMeaning basis raw)
    (index : Fin layout.signatures.val) :
    raw.val.getD index.val none ≠ none ↔ meaning.table[(basis.index index).val] ≠ none := by
  have represents := meaning.represents index
  cases entry : meaning.table[(basis.index index).val] with
  | none =>
    simp only [entry, Admission.ExclusionRepresents] at represents
    rw [represents]
    simp
  | some record =>
    rw [entry] at represents
    obtain ⟨source, present, _, _⟩ := represents
    rw [present]
    simp

theorem profile_record (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout) {raw : Admission.Exclusions}
    (meaning : Exclusions.TableMeaning basis raw) (world index : Std.Usize)
    (view : Profile.View rows world ⟨rows.assignment.layout, index⟩)
    (localRules : Signature.Local basis.code (Profile.rowProfile rows basis.checked world)) :
    raw.val.getD index.val none ≠ none ↔ CertificateCheck.records basis.code meaning.table
      ⟨Profile.rowProfile rows basis.checked world, localRules⟩ ≠ none := by
  have numbered : basis.key ⟨index.val, view.valid.2⟩ = Profile.rowProfile rows basis.checked world :=
    Profile.numbered rows basis.checked world index view
  have position : StorageNumbering.signatureIndex basis.code (Profile.rowProfile rows basis.checked world) =
      basis.index ⟨index.val, view.valid.2⟩ := by
    rw [←numbered]
    exact (StorageNumbering.signatureIndex basis.code).apply_symm_apply _
  simpa only [CertificateCheck.records, position] using exclusion_present meaning ⟨index.val, view.valid.2⟩

theorem excluded_run (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout) (exclusions : Admission.Exclusions)
    (meaning : Exclusions.TableMeaning basis exclusions)
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (inside : world.val < (Profile.worlds rows).val)
    (claim : dense.universal.DenseClaim) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.universal.reason rows exclusions (.Excluded world) claim scratch initial = ok pair ∧
      Exclusions.Outcome (Profile.dag rows).nodes.val.length scratch initial (profileWork rows)
        (∃ localRules : Signature.Local basis.code (Profile.rowProfile rows basis.checked world),
          CertificateCheck.records basis.code meaning.table
            ⟨Profile.rowProfile rows basis.checked world, localRules⟩ ≠ none) pair := by
  obtain ⟨⟨result, after⟩, profiled, preserved, outcome⟩ :=
    local_profile_run rows basis.sized basis.checked storage world scratch initial
  simp only [dense.universal.reason, profiled, bind_tc_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, preserved, outcome⟩
  | Ok pair =>
    rcases pair with ⟨profile, rest⟩
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases profile with
    | none => exact False.elim ((not_le_of_gt inside) outcome.1)
    | some pair =>
      rcases pair with ⟨signature, localFlag⟩
      obtain ⟨_, view, spent, law⟩ := outcome
      cases localFlag with
      | false =>
        refine ⟨_, rfl, preserved, spent, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨localRules, _⟩
        exact Bool.false_ne_true (law.mpr localRules)
      | true =>
        rcases signature with ⟨layout, index⟩
        have retained := view.layout
        dsimp only at retained
        subst layout
        have bound : index.val < exclusions.val.length := by rw [meaning.length]; exact view.valid.2
        have localRules := law.mp rfl
        have same := profile_record rows basis meaning world index view localRules
        simp only [dense.access.DenseSignature.impl.index, bind_tc_ok]
        change ∃ pair, (do
          let entry ← Slice.index_usize exclusions index
          ok (core.result.Result.Ok (E := error.Refusal)
            (core.option.Option.is_some entry, rest), after)) = ok pair ∧ _
        rw [slice_index exclusions index none bound]
        simp only [bind_tc_ok]
        refine ⟨_, rfl, preserved, spent, ?_⟩
        have present : core.option.Option.is_some (exclusions.val.getD index.val none) = true ↔
            exclusions.val.getD index.val none ≠ none := by
          cases exclusions.val.getD index.val none <;> simp [core.option.Option.is_some]
        rw [present, same]
        exact ⟨fun found => ⟨localRules, found⟩, fun ⟨_, found⟩ => found⟩

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.exclusion_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.exclusion_present

/-- info: 'Intuit.Dense.Cases.profile_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.profile_record

/-- info: 'Intuit.Dense.Cases.excluded_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.excluded_run
