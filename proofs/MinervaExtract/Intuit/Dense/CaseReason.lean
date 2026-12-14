import Intuit.Dense.CaseEdge
import Intuit.Dense.CaseProfile

/-! Individual reasons justify root truth or a precise failure of boundary realizability. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result WP intuit
open MinervaOrder.Intuitionistic.Finite

def request : dense.universal.DenseClaim → BoundaryAssignment.RootClaim
  | .Forced => .forced
  | .NotForced => .notForced

theorem claim_meaning (claim : dense.universal.DenseClaim) :
    intuit_dense_claim_extraction_root claim = ok (BoundaryCoverage.request (request claim)) := by
  cases claim <;> rfl

theorem conclusion_run (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (after : Slice Bool)
    (view : Reconstruct.View rows.assignment checked after rows)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ flag, dense.universal.reason rows exclusions .Conclusion claim scratch initial =
        ok (.Ok (flag, initial), scratch) ∧
      (flag = true ↔ Reconstruct.values rows.assignment checked
        (Evaluation.root (Frontier.Check.subject (Profile.subject rows) checked))
        (BoundaryCoverage.point (Profile.subject rows) checked) = (request claim).value) := by
  have nonempty : (Profile.dag rows).nodes.val.length ≠ 0 := checked.query.subject.nonempty
  obtain ⟨root, selected, position⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len (Profile.dag rows).nodes) (y := 1#usize)
      (by have positive := Nat.pos_of_ne_zero nonempty; scalar_tac))
  have rootValue : root.val = (Profile.dag rows).nodes.val.length - 1 := by simpa using position.1
  have nodeInside : root.val < (Profile.dag rows).nodes.val.length := by omega
  have worldInside : (Profile.subject rows).query.world.val < (Reconstruct.frame rows.assignment).worlds.val := by
    simpa only [Reconstruct.frame, checked.model, Presentation.rawModel] using checked.query.subject.world
  simp only [dense.universal.reason, dense.reconstruct.DenseRows.impl.assignment,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.subject,
    frontier.FrontierQuery.impl.query, query.Query.impl.world, query.Query.impl.formula,
    formula.Formula.impl.nodes, bind_tc_ok, selected]
  rw [Reconstruct.value_getter rows.assignment checked after rows view]
  simp only [worldInside, nodeInside, _root_.dite_true, bind_tc_ok]
  have sameRoot : (⟨root.val, nodeInside⟩ : Fin (Profile.dag rows).nodes.val.length) =
      Evaluation.root (Frontier.Check.subject (Profile.subject rows) checked) := Fin.ext rootValue
  simp only [sameRoot]
  cases claim <;>
    cases value : Reconstruct.values rows.assignment checked
      (Evaluation.root (Frontier.Check.subject (Profile.subject rows) checked))
      (BoundaryCoverage.point (Profile.subject rows) checked) <;>
    exact ⟨_, rfl, by simp [request, BoundaryAssignment.RootClaim.value]⟩

theorem invalid_local_run (rows : dense.reconstruct.DenseRows)
    (matched : Matches (Profile.subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (inside : world.val < (Profile.worlds rows).val)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim)
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.universal.reason rows exclusions (.InvalidLocal world) claim scratch initial = ok pair ∧
      Exclusions.Outcome (Profile.dag rows).nodes.val.length scratch initial (profileWork rows)
        (¬Signature.Local (BoundaryCoverage.program (Profile.subject rows) checked)
          (Profile.rowProfile rows checked world)) pair := by
  obtain ⟨⟨result, after⟩, profiled, preserved, outcome⟩ :=
    local_profile_run rows matched checked storage world scratch initial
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
      obtain ⟨_, _, spent, law⟩ := outcome
      cases localFlag with
      | false => exact ⟨_, rfl, preserved, spent, by simpa using not_congr law⟩
      | true => exact ⟨_, rfl, preserved, spent, by simpa using not_congr law⟩

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.claim_meaning' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.claim_meaning

/-- info: 'Intuit.Dense.Cases.conclusion_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.conclusion_run

/-- info: 'Intuit.Dense.Cases.invalid_local_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.invalid_local_run
