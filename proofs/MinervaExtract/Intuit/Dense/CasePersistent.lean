import Intuit.Dense.CaseEdge
import Intuit.Dense.CaseProfile

/-! Nonpersistence requires an immediate recorded edge and two profiles from the same reconstruction. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

abbrev recorded (rows : dense.reconstruct.DenseRows) :=
  (Profile.subject rows).observation.reachability.rows

abbrev edgeWork (rows : dense.reconstruct.DenseRows) (source : Std.Usize) :=
  Intuit.Rows.length (recorded rows) source.val

theorem recorded_step (P : presentation.Presentation) (valid : Intuit.Presentation.Valid P)
    (source target : Fin P.reachability.frame.worlds.val) (first second : Std.Usize)
    (sourcePosition : first.val = source.val) (targetPosition : second.val = target.val)
    (sourceInside : first.val < P.reachability.rows.prefixes.val.length)
    (targetInside : second.val < P.reachability.rows.prefixes.val.length) :
    some ⟨second.val, targetInside⟩ ∈
        (Intuit.Rows.semantic P.reachability.rows valid.rows ⟨first.val, sourceInside⟩).slots ↔
      (Intuit.Presentation.semantic valid).system.step source () target := by
  change _ ↔ some target ∈ ((Intuit.Presentation.semantic valid).rows source).slots
  rw [Intuit.Rows.semantic_mem_iff, Intuit.Presentation.semantic_mem_iff]
  simp only [sourcePosition, targetPosition]

theorem recorded_worlds (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) :
    (recorded rows).prefixes.val.length = (Profile.worlds rows).val := by
  have same := congrArg (fun value : Std.Usize => value.val) checked.observation.built.worlds
  change (Profile.subject rows).observation.reachability.frame.worlds.val =
    (recorded rows).prefixes.val.length at same
  simpa only [Profile.worlds, recorded, checked.model, Intuit.Presentation.rawModel] using same.symm

theorem nonpersistent_run (rows : dense.reconstruct.DenseRows)
    (matched : Matches (Profile.subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (source target : Std.Usize)
    (sourceInside : source.val < (recorded rows).prefixes.val.length)
    (targetInside : target.val < (recorded rows).prefixes.val.length)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.universal.reason rows exclusions (.Nonpersistent source target) claim scratch initial = ok pair ∧
      Exclusions.Outcome (Profile.dag rows).nodes.val.length scratch initial
        (edgeWork rows source + 2 * Profile.work rows)
        (some ⟨target.val, targetInside⟩ ∈
          (Intuit.Rows.semantic (recorded rows) checked.observation.rows ⟨source.val, sourceInside⟩).slots ∧
          ¬Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
            (Profile.rowProfile rows checked source) (Profile.rowProfile rows checked target)) pair := by
  have sourceWorld : source.val < (Profile.worlds rows).val := by
    simpa only [recorded_worlds rows checked] using sourceInside
  have targetWorld : target.val < (Profile.worlds rows).val := by
    simpa only [recorded_worlds rows checked] using targetInside
  obtain ⟨result, scanned, outcome⟩ := edge_run (recorded rows) checked.observation.rows
    source target sourceInside targetInside initial
  simp only [dense.universal.reason, dense.reconstruct.DenseRows.impl.assignment,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, bind_tc_ok, scanned,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, preserves_refl _ _ _, Or.inl ⟨outcome.1,
      lt_of_lt_of_le outcome.2 (Nat.le_add_right _ _)⟩⟩
  | Ok pair =>
    rcases pair with ⟨present, middle⟩
    obtain ⟨spent, membership⟩ := outcome
    change Exclusions.Spent initial middle (edgeWork rows source) at spent
    cases present with
    | false =>
      refine ⟨_, rfl, preserves_refl _ _ _, Exclusions.spent_mono spent (Nat.le_add_right _ _), ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun found => Bool.false_ne_true (membership.mpr found.1)
    | true =>
      simp only [bind_tc_ok, uncurry_apply_pair, ite_true]
      obtain ⟨firstResult, firstRun, firstOutcome⟩ :=
        Profile.budget_run rows matched checked storage source middle
      rw [firstRun]
      simp only [bind_tc_ok]
      cases firstResult with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, rfl, preserves_refl _ _ _, Exclusions.refused_mono
          (Exclusions.refused_after spent (Or.inl ⟨firstOutcome.1, firstOutcome.2.2⟩)) (by omega)⟩
      | Ok pair =>
        rcases pair with ⟨first, next⟩
        simp only [bind_tc_ok, uncurry_apply_pair]
        cases first with
        | none => exact False.elim ((not_le_of_gt sourceWorld) firstOutcome.1)
        | some first =>
          obtain ⟨_, firstView, firstCost⟩ := firstOutcome
          have firstSpent : Exclusions.Spent middle next (Profile.work rows) := ⟨by omega, by omega⟩
          obtain ⟨secondResult, secondRun, secondOutcome⟩ :=
            Profile.budget_run rows matched checked storage target next
          rw [secondRun]
          simp only [bind_tc_ok]
          cases secondResult with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
            exact ⟨_, rfl, preserves_refl _ _ _, Exclusions.refused_mono
              (Exclusions.refused_after (Exclusions.spent_trans spent firstSpent)
                (Or.inl ⟨secondOutcome.1, secondOutcome.2.2⟩)) (by omega)⟩
          | Ok pair =>
            rcases pair with ⟨second, rest⟩
            simp only [bind_tc_ok, uncurry_apply_pair]
            cases second with
            | none => exact False.elim ((not_le_of_gt targetWorld) secondOutcome.1)
            | some second =>
              obtain ⟨_, secondView, secondCost⟩ := secondOutcome
              have secondSpent : Exclusions.Spent next rest (Profile.work rows) := ⟨by omega, by omega⟩
              simp only [dense.access.DenseSignature.impl.index, bind_tc_ok, lift]
              refine ⟨_, rfl, preserves_refl _ _ _, Exclusions.spent_mono
                (Exclusions.spent_trans (Exclusions.spent_trans spent firstSpent) secondSpent) (by omega), ?_⟩
              have included := profile_includes rows checked source target first second firstView secondView
              simpa only [bne_iff_ne, membership.mp rfl, true_and] using not_congr included.symm

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.recorded_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.recorded_step

/-- info: 'Intuit.Dense.Cases.recorded_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.recorded_worlds

/-- info: 'Intuit.Dense.Cases.nonpersistent_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.nonpersistent_run
