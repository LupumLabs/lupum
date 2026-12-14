import Intuit.Dense.CaseMeaning

/-! Reconstruction and reason validation consume one allowance and preserve both scratch tails. -/

namespace Intuit.Dense.Cases

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

abbrev nodes (layout : dense.DenseLayout) := layout.subject.query.formula.nodes.val.length
abbrev required (layout : dense.DenseLayout) := layout.subject.query.cells.val
abbrev caseWork (layout : dense.DenseLayout) := Reconstruct.work ⟨layout, 0#usize⟩ + reasonWork layout

def Outcome (layout : dense.DenseLayout) (reconstruction scratch : Slice Bool)
    (initial : error.Budget) (bound : ℕ) (law : Prop)
    (pair : core.result.Result (Bool × error.Budget) error.Refusal × Slice Bool × Slice Bool) : Prop :=
  Preserves reconstruction pair.2.1 0 (required layout) ∧ Preserves scratch pair.2.2 0 (nodes layout) ∧
    match pair.1 with
    | .Err refusal => refusal = workRefusal ∧ initial.remaining.val < bound
    | .Ok (flag, rest) => Exclusions.Spent initial rest bound ∧ (flag = true ↔ law)

theorem case_run (selected : dense.access.DenseAssignment) (basis : Exclusions.Basis selected.layout)
    (inside : selected.index.val < selected.layout.cases.val)
    (exclusions : Admission.Exclusions) (meaning : Exclusions.TableMeaning basis exclusions)
    (raw : dense.certificate.DenseReason)
    (reason : BoundaryAssignment.CaseReason selected.layout.subject.observation.reachability.frame.worlds.val)
    (represents : Admission.ReasonRepresents raw reason) (claim : dense.universal.DenseClaim)
    (reconstruction scratch : Slice Bool)
    (capacity : required selected.layout ≤ reconstruction.val.length)
    (scratchCapacity : nodes selected.layout ≤ scratch.val.length) (initial : error.Budget) :
    ∃ pair, dense.universal.case selected exclusions raw claim reconstruction scratch initial = ok pair ∧
      Outcome selected.layout reconstruction scratch initial (caseWork selected.layout)
        (Law selected ⟨basis.sized, inside⟩ basis.checked meaning.table claim reason) pair := by
  obtain ⟨⟨result, updated⟩, reconstructed, preserved, outcome⟩ :=
    Reconstruct.budget_run selected ⟨basis.sized, inside⟩ basis.checked reconstruction initial
  simp only [dense.universal.case, reconstructed, bind_tc_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    rcases outcome with ⟨short, _, _⟩ | ⟨_, short, refused⟩
    · exact False.elim ((not_lt_of_ge capacity) short)
    · exact ⟨_, rfl, preserved, preserves_refl _ _ _, refused,
        lt_of_lt_of_le short (Nat.le_add_right _ _)⟩
  | Ok pair =>
    rcases pair with ⟨rows, middle⟩
    obtain ⟨_, cost, view⟩ := outcome
    rcases rows with ⟨assignment, values, work⟩
    have retained := view.assignment
    change assignment = selected at retained
    subst assignment
    let rows : dense.reconstruct.DenseRows := ⟨selected, values, work⟩
    have spent : Exclusions.Spent initial middle (Reconstruct.work selected) := ⟨by omega, by omega⟩
    obtain ⟨⟨checked, after⟩, checkedRun, framed, checkedOutcome⟩ :=
      reason_run rows basis inside updated view exclusions meaning raw reason represents claim scratch middle
    dsimp only [rows] at checkedRun framed checkedOutcome
    simp only [bind_tc_ok, uncurry_apply_pair, checkedRun]
    cases checked with
    | Err refusal =>
      rcases checkedOutcome with ⟨refused, short⟩ | ⟨short, _⟩
      · refine ⟨_, rfl, preserved, framed, refused, ?_⟩
        have used := spent.2
        change middle.remaining.val < reasonWork selected.layout at short
        change initial.remaining.val < Reconstruct.work selected + reasonWork selected.layout
        omega
      · exact False.elim ((not_lt_of_ge scratchCapacity) short)
    | Ok pair =>
      rcases pair with ⟨flag, rest⟩
      exact ⟨_, rfl, preserved, framed, Exclusions.spent_trans spent checkedOutcome.1, checkedOutcome.2⟩

end Intuit.Dense.Cases

/-- info: 'Intuit.Dense.Cases.case_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Cases.case_run
