import Intuit.Dense.SaturationMeaning
import Intuit.Dense.ExclusionDecode

/-! A local-law result owns no decoded borrow when selection resumes. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

theorem local_run {layout : dense.DenseLayout} (basis : Basis layout) (position : Std.Usize)
    (inside : position.val < layout.signatures.val) (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.saturation.is_local ⟨layout, position⟩ scratch initial = ok pair ∧
      Outcome layout.subject.query.formula.nodes.val.length scratch initial
        (2 * layout.subject.query.formula.nodes.val.length)
        (Signature.Local basis.code (basis.key ⟨position.val, inside⟩)) pair := by
  obtain ⟨⟨result, after⟩, decoding, preserved, outcome⟩ := decode_run basis position inside scratch initial
  simp only [dense.saturation.is_local, decoding, bind_tc_ok, uncurry_apply_pair]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, preserved, refused_mono outcome (by omega)⟩
  | Ok pair =>
    rcases pair with ⟨decoded, middle⟩
    obtain ⟨decodeSpent, retained, values⟩ := outcome
    obtain ⟨result, scanned, outcome⟩ := locality_run basis position inside decoded retained values middle
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    rw [scanned]
    refine ⟨(result, after), rfl, preserved, ?_⟩
    cases result with
    | Err refusal => exact refused_mono (refused_after decodeSpent (Or.inl outcome)) (by omega)
    | Ok pair => exact ⟨spent_mono (spent_trans decodeSpent outcome.1) (by omega), outcome.2⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.local_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.local_run
