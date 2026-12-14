import Intuit.Dense.CaseReason
import Intuit.Dense.CaseExcluded
import Intuit.Dense.CasePersistent

/-! Every admitted reason refers to the numbered assignment and retained exclusion table. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def Law (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (table : Exclusions.Table (BoundaryCoverage.program selected.layout.subject checked))
    (claim : dense.universal.DenseClaim)
    (reason : BoundaryAssignment.CaseReason selected.layout.subject.observation.reachability.frame.worlds.val) : Prop :=
  BoundaryAssignment.ValidCase (Intuit.Presentation.semantic checked.observation)
    (Reconstruct.interpretation selected checked) (BoundaryCoverage.program selected.layout.subject checked)
    (BoundaryCoverage.point selected.layout.subject checked)
    (Evaluation.root (Frontier.Check.subject selected.layout.subject checked)) (request claim)
    (CertificateCheck.records _ table)
    ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
      (BoundaryCoverage.program selected.layout.subject checked)).symm
      (Access.assignmentIndex selected valid checked)) reason

def reasonWork (layout : dense.DenseLayout) : ℕ :=
  let dag := layout.subject.query.formula
  max (dag.atoms.val + 3 * dag.nodes.val.length)
    (layout.subject.observation.reachability.rows.entries.val.length +
      2 * (dag.atoms.val + dag.nodes.val.length))

theorem outcome_mono {nodes : ℕ} {scratch : Slice Bool} {initial : error.Budget}
    {left right : ℕ} {before after : Prop}
    {pair : core.result.Result (Bool × error.Budget) error.Refusal × Slice Bool}
    (outcome : Exclusions.Outcome nodes scratch initial left before pair)
    (bound : left ≤ right) (law : before ↔ after) :
    Exclusions.Outcome nodes scratch initial right after pair := by
  refine ⟨outcome.1, ?_⟩
  rcases pair with ⟨result, updated⟩
  cases result with
  | Err refusal => exact Exclusions.refused_mono outcome.2 bound
  | Ok pair => exact ⟨Exclusions.spent_mono outcome.2.1 bound, outcome.2.2.trans law⟩

theorem reason_run (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout)
    (inside : rows.assignment.index.val < rows.assignment.layout.cases.val)
    (reconstruction : Slice Bool) (view : Reconstruct.View rows.assignment basis.checked reconstruction rows)
    (exclusions : Admission.Exclusions) (meaning : Exclusions.TableMeaning basis exclusions)
    (raw : dense.certificate.DenseReason)
    (reason : BoundaryAssignment.CaseReason (Profile.subject rows).observation.reachability.frame.worlds.val)
    (represents : Admission.ReasonRepresents raw reason)
    (claim : dense.universal.DenseClaim) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.universal.reason rows exclusions raw claim scratch initial = ok pair ∧
      Exclusions.Outcome (Profile.dag rows).nodes.val.length scratch initial (reasonWork rows.assignment.layout)
        (Law rows.assignment ⟨basis.sized, inside⟩ basis.checked meaning.table claim reason) pair := by
  have valid : Access.ValidAssignment rows.assignment := ⟨basis.sized, inside⟩
  have storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length := by
    rw [view.length, Reconstruct.required_cells rows.assignment basis.checked]
    simp only [Profile.worlds, Profile.dag, Reconstruct.frame, basis.checked.model, Intuit.Presentation.rawModel]
    exact le_rfl
  have localBound : profileWork rows ≤ reasonWork rows.assignment.layout := by
    dsimp [profileWork, Profile.work, Profile.dag, reasonWork]
    omega
  cases reason with
  | conclusion =>
    subst raw
    obtain ⟨flag, actual, law⟩ := conclusion_run rows basis.checked reconstruction view exclusions claim scratch initial
    refine ⟨_, actual, preserves_refl _ _ _, ⟨le_rfl, Nat.le_add_right _ _⟩, ?_⟩
    rw [law, Reconstruct.semantic_values rows.assignment valid basis.checked]
    rfl
  | invalidLocal world =>
    obtain ⟨source, rfl, position⟩ := represents
    have sourceInside : source.val < (Profile.worlds rows).val := by
      simpa only [Profile.worlds, basis.checked.model, Intuit.Presentation.rawModel, position] using world.isLt
    obtain ⟨pair, actual, outcome⟩ := invalid_local_run rows basis.sized basis.checked storage
      source sourceInside exclusions claim scratch initial
    refine ⟨pair, actual, outcome_mono outcome localBound ?_⟩
    rw [view_profile rows valid basis.checked reconstruction view world source position]
    rfl
  | nonpersistent source target =>
    obtain ⟨first, second, rfl, firstPosition, secondPosition⟩ := represents
    have worlds := congrArg (fun value : Std.Usize => value.val) basis.checked.observation.built.worlds
    change (Profile.subject rows).observation.reachability.frame.worlds.val =
      (recorded rows).prefixes.val.length at worlds
    have firstInside : first.val < (recorded rows).prefixes.val.length := by rw [firstPosition, ←worlds]; exact source.isLt
    have secondInside : second.val < (recorded rows).prefixes.val.length := by rw [secondPosition, ←worlds]; exact target.isLt
    obtain ⟨pair, actual, outcome⟩ := nonpersistent_run rows basis.sized basis.checked storage
      first second firstInside secondInside exclusions claim scratch initial
    refine ⟨pair, actual, outcome_mono outcome ?_ ?_⟩
    · have rowBound := basis.checked.observation.rows.1 first.val firstInside
      have bounded : edgeWork rows first ≤ (recorded rows).entries.val.length :=
        le_trans (Nat.sub_le _ _) rowBound.2
      exact le_trans (Nat.add_le_add_right bounded _) (le_max_right _ _)
    · rw [recorded_step (Profile.subject rows).observation basis.checked.observation source target
        first second firstPosition secondPosition firstInside secondInside,
        view_profile rows valid basis.checked reconstruction view source first firstPosition,
        view_profile rows valid basis.checked reconstruction view target second secondPosition]
      rfl
  | excluded world =>
    obtain ⟨source, rfl, position⟩ := represents
    have sourceInside : source.val < (Profile.worlds rows).val := by
      simpa only [Profile.worlds, basis.checked.model, Intuit.Presentation.rawModel, position] using world.isLt
    obtain ⟨pair, actual, outcome⟩ := excluded_run rows basis exclusions meaning storage
      source sourceInside claim scratch initial
    refine ⟨pair, actual, outcome_mono outcome localBound ?_⟩
    rw [view_profile rows valid basis.checked reconstruction view world source position]
    rfl

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.outcome_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.outcome_mono

/-- info: 'Intuit.Dense.Cases.reason_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.reason_run
