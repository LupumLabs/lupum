import Intuit.Dense.ExclusionDecode
import Intuit.Dense.ProfileMeaning
import Intuit.Dense.Inclusion

/-! Case profiles refer to the same assignment even when its reconstructed values are nonlocal. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem view_profile (rows : dense.reconstruct.DenseRows)
    (valid : Access.ValidAssignment rows.assignment)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (after : Slice Bool)
    (view : Reconstruct.View rows.assignment checked after rows)
    (world : Fin (Reconstruct.frame rows.assignment).worlds.val) (raw : Std.Usize)
    (position : raw.val = world.val) :
    Profile.rowProfile rows checked raw = BoundaryAssignment.profile
      (Intuit.Presentation.semantic checked.observation)
      (Reconstruct.interpretation rows.assignment checked)
      (BoundaryCoverage.program (Profile.subject rows) checked)
      ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
        (BoundaryCoverage.program (Profile.subject rows) checked)).symm
        (Access.assignmentIndex rows.assignment valid checked)) world := by
  apply Prod.ext
  · funext atom
    simp only [Profile.rowProfile, BoundaryAssignment.profile, Reconstruct.interpretation,
      Intuit.Model.semantic, Intuit.Model.value, checked.model, Intuit.Presentation.rawModel, position]
  · funext i
    have content := view.content
      ((BoundaryCoverage.program (Profile.subject rows) checked).implicationAt i).position world
    rw [Reconstruct.semantic_values rows.assignment valid checked] at content
    simpa only [Profile.rowProfile, Profile.worlds, checked.model, Intuit.Presentation.rawModel,
      position, BoundaryAssignment.profile, Program.encode, Reconstruct.frame] using content

theorem profile_includes (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source target : Std.Usize)
    (first second : dense.access.DenseSignature)
    (sourceView : Profile.View rows source first) (targetView : Profile.View rows target second) :
    Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
      (Profile.rowProfile rows checked source) (Profile.rowProfile rows checked target) ↔
      first.index &&& second.index = first.index := by
  rcases first with ⟨sourceLayout, sourceIndex⟩
  rcases second with ⟨targetLayout, targetIndex⟩
  have sourceSame := sourceView.layout
  have targetSame := targetView.layout
  dsimp only at sourceSame targetSame
  subst sourceLayout targetLayout
  rw [←Profile.numbered rows checked source sourceIndex sourceView,
    ←Profile.numbered rows checked target targetIndex targetView]
  exact Inclusion.numbered _ sourceIndex targetIndex
    (Access.signatureIndex _ sourceView.valid checked).isLt
    (Access.signatureIndex _ targetView.valid checked).isLt

abbrev profileWork (rows : dense.reconstruct.DenseRows) :=
  Profile.work rows + 2 * (Profile.dag rows).nodes.val.length

def ProfileOutcome (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (world : Std.Usize)
    (scratch : Slice Bool) (initial : error.Budget)
    (pair : core.result.Result (Option (dense.access.DenseSignature × Bool) × error.Budget)
      error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 (Profile.dag rows).nodes.val.length ∧
    match pair.1 with
    | .Err refusal => Exclusions.Refused (Profile.dag rows).nodes.val.length scratch.val.length initial
        (profileWork rows) refusal
    | .Ok (none, rest) => (Profile.worlds rows).val ≤ world.val ∧ rest = initial
    | .Ok (some (signature, localFlag), rest) => world.val < (Profile.worlds rows).val ∧
        Profile.View rows world signature ∧ Exclusions.Spent initial rest (profileWork rows) ∧
        (localFlag = true ↔ Signature.Local (BoundaryCoverage.program (Profile.subject rows) checked)
          (Profile.rowProfile rows checked world))

theorem local_profile_run (rows : dense.reconstruct.DenseRows)
    (matched : Matches (Profile.subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.universal.local_profile rows world scratch initial = ok pair ∧
      ProfileOutcome rows checked world scratch initial pair := by
  obtain ⟨result, profiled, outcome⟩ := Profile.budget_run rows matched checked storage world initial
  rw [dense.universal.local_profile, profiled]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨outcome.1,
      lt_of_lt_of_le outcome.2.2 (by dsimp [profileWork, Profile.dag]; omega)⟩⟩
  | Ok pair =>
    rcases pair with ⟨signature, remaining⟩
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases signature with
    | none => exact ⟨_, rfl, preserves_refl _ _ _, outcome⟩
    | some signature =>
      simp only []
      obtain ⟨inside, view, cost⟩ := outcome
      rcases signature with ⟨layout, index⟩
      have retained := view.layout
      dsimp only at retained
      subst layout
      let basis : Exclusions.Basis rows.assignment.layout := ⟨checked, matched⟩
      have spent : Exclusions.Spent initial remaining (Profile.work rows) := ⟨by omega, by omega⟩
      obtain ⟨⟨decodedResult, after⟩, decodedRun, preserved, decodedOutcome⟩ :=
        Exclusions.decode_run basis index view.valid.2 scratch remaining
      rw [decodedRun]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases decodedResult with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, preserved, Exclusions.refused_mono
          (Exclusions.refused_after spent decodedOutcome) (by dsimp [profileWork, Profile.dag]; omega)⟩
      | Ok pair =>
        rcases pair with ⟨decoded, rest⟩
        obtain ⟨decodeSpent, signature, meaning⟩ := decodedOutcome
        obtain ⟨localResult, localRun, localOutcome⟩ :=
          Exclusions.locality_run basis index view.valid.2 decoded signature meaning rest
        simp only [bind_tc_ok, uncurry_apply_pair, localRun]
        cases localResult with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, preserved, Exclusions.refused_mono
            (Exclusions.refused_after (Exclusions.spent_trans spent decodeSpent) (Or.inl localOutcome))
            (by dsimp [profileWork, Profile.dag]; omega)⟩
        | Ok pair =>
          rcases pair with ⟨localFlag, finalBudget⟩
          simp only [bind_tc_ok, uncurry_apply_pair]
          have numbered : basis.key ⟨index.val, view.valid.2⟩ = Profile.rowProfile rows checked world :=
            Profile.numbered rows checked world index view
          refine ⟨_, rfl, preserved, inside, view, ?_, ?_⟩
          · exact Exclusions.spent_mono
              (Exclusions.spent_trans (Exclusions.spent_trans spent decodeSpent) localOutcome.1)
              (by dsimp [profileWork, Profile.dag]; omega)
          · simpa only [numbered] using localOutcome.2

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.view_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.view_profile

/-- info: 'Intuit.Dense.Cases.profile_includes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.profile_includes

/-- info: 'Intuit.Dense.Cases.local_profile_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.local_profile_run
