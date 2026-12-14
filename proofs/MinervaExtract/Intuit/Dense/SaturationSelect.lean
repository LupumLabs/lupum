import Intuit.Dense.SaturationReason

/-! Only a local profile with an unsupported false implication grants a removal reason. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

theorem selection_run {layout : dense.DenseLayout} (basis : Basis layout) (raw : Admission.Exclusions)
    (capacity : layout.signatures.val ≤ raw.val.length) (source : Std.Usize)
    (inside : source.val < layout.signatures.val) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.saturation.select ⟨layout, source⟩ raw scratch initial = ok pair ∧
      SelectionOutcome basis raw ⟨source.val, inside⟩ scratch initial
        (3 * layout.subject.query.formula.nodes.val.length + basis.code.impCount *
          (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length))) pair := by
  obtain ⟨⟨result, after⟩, scanned, safe, outcome⟩ := local_run basis source inside scratch initial
  simp only [dense.saturation.select, scanned, bind_tc_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, safe, refused_mono outcome (by omega)⟩
  | Ok pair =>
    rcases pair with ⟨flag, middle⟩
    obtain ⟨spent, lawful⟩ := outcome
    cases flag with
    | false =>
      dsimp only
      refine ⟨_, rfl, safe, spent_mono spent (by omega), ?_⟩
      intro localRules
      exact False.elim (Bool.false_ne_true (lawful.mpr localRules))
    | true =>
      dsimp only
      obtain ⟨⟨result, finalScratch⟩, selected, preserved, outcome⟩ :=
        reason_run basis raw capacity source inside (lawful.mp rfl) after middle
      refine ⟨_, selected, preserves_trans safe preserved, ?_⟩
      cases result with
      | Err refusal =>
        have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length middle
            (layout.subject.query.formula.nodes.val.length + basis.code.impCount *
              (layout.signatures.val * (1 + 2 * layout.subject.query.formula.nodes.val.length))) refusal := by
          simpa only [safe.1] using outcome
        exact refused_mono (refused_after spent refused) (by omega)
      | Ok pair => exact ⟨spent_mono (spent_trans spent outcome.1) (by omega), outcome.2⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.selection_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.selection_run
