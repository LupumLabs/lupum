import Intuit.Dense.SaturationInitialize
import Intuit.Dense.SaturationClose

/-! Successful production retains a saturated serial state in the exact borrowed view. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result WP intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def work {layout : dense.DenseLayout} (basis : Basis layout) : ℕ := layout.signatures.val + closeWork basis

def ReceiptMeaning {layout : dense.DenseLayout} (basis : Basis layout) (receipt : dense.saturation.DenseSaturation) : Prop :=
  receipt.layout = layout ∧ receipt.exclusions.val.length = layout.signatures.val ∧
    ∃ state steps, Represents basis receipt.exclusions state ∧
      Signature.Serial.Run basis.code (Signature.Serial.initial basis.code) steps state ∧
      receipt.removed.val = state.count ∧ Signature.Serial.Settled basis.code state

def Production {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (scratch : Slice Bool) (limits : error.Limits)
    (pair : core.result.Result dense.saturation.DenseSaturation error.Refusal × Admission.Exclusions × Slice Bool) : Prop :=
  TableFrame storage pair.2.1 layout.signatures.val ∧
    Preserves scratch pair.2.2 0 layout.subject.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err refusal => refusal = workRefusal ∧ limits.work.val < work basis
    | .Ok receipt => ReceiptMeaning basis receipt ∧
        receipt.exclusions.val = pair.2.1.val.take layout.signatures.val ∧ receipt.work.val ≤ work basis ∧
        ∃ initialized begin rest,
          dense.saturation.initialize layout.signatures storage ⟨limits.work⟩ = ok (.Ok begin, initialized) ∧
          dense.saturation.close layout initialized scratch begin = ok (.Ok (receipt.removed, rest), pair.2.1, pair.2.2) ∧
          receipt.work.val + rest.remaining.val = limits.work.val

theorem produce_ready {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (scratch : Slice Bool) (limits : error.Limits) (ready : InputsReady layout.subject limits)
    (cells : layout.signatures.val ≤ limits.cells.val) (capacity : layout.signatures.val ≤ storage.val.length)
    (scratchCapacity : layout.subject.query.formula.nodes.val.length ≤ scratch.val.length) :
    ∃ pair, intuit_dense_saturate_extraction_root layout storage scratch limits = ok pair ∧
      Production basis storage scratch limits pair := by
  have cellsFit : ¬layout.signatures > limits.cells := not_lt_of_ge cells
  have storageFit : ¬Slice.len storage < layout.signatures := not_lt_of_ge capacity
  have scratchFit : ¬Slice.len scratch < Slice.len layout.subject.query.formula.nodes := not_lt_of_ge scratchCapacity
  simp only [intuit_dense_saturate_extraction_root, dense.saturation.DenseLayout.saturate,
    dense.DenseLayout.impl.subject, Access.preflight_ready layout.subject limits ready, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, dense.DenseLayout.impl.signatures, error.bound,
    cellsFit, ite_false, dense.saturation.capacity, storageFit, frontier.FrontierQuery.impl.query,
    query.Query.impl.formula, formula.Formula.impl.nodes, scratchFit]
  obtain ⟨⟨result, initialized⟩, initialization, initializedFrame, cleared, outcome⟩ :=
    initialize_run layout.signatures storage capacity ⟨limits.work⟩
  rw [initialization]
  simp only [bind_tc_ok, uncurry_apply_pair]
  have initialFrame : TableFrame storage initialized layout.signatures.val :=
    table_frame_mono initializedFrame (Nat.min_le_left _ _)
  cases result with
  | Err refusal =>
    change refusal = workRefusal ∧ limits.work.val < layout.signatures.val at outcome
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, initialFrame, preserves_refl _ _ _, outcome.1, by have := outcome.2; unfold work; omega⟩
  | Ok begin =>
    change begin.remaining.val + layout.signatures.val = limits.work.val at outcome
    change ∀ i < min layout.signatures.val limits.work.val, initialized.val.getD i none = none at cleared
    have initializedCapacity : layout.signatures.val ≤ initialized.val.length := by rw [initialFrame.1]; exact capacity
    have affordable : layout.signatures.val ≤ limits.work.val := by omega
    have initialState : Represents basis initialized (Signature.Serial.initial basis.code) := by
      apply initial_represents basis initialized initializedCapacity
      simpa only [Nat.min_eq_left affordable] using cleared
    have initializedCost : Spent ⟨limits.work⟩ begin layout.signatures.val := by
      change begin.remaining.val ≤ limits.work.val ∧ limits.work.val ≤ begin.remaining.val + layout.signatures.val
      constructor <;> omega
    obtain ⟨⟨result, after, values⟩, closure, tableFrame, scratchFrame, outcome⟩ := close_run basis initialized initialState scratch begin
    simp only [bind_tc_ok]
    rw [closure]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, table_frame_trans initialFrame tableFrame, scratchFrame, ?_⟩
      rcases refused_after initializedCost outcome with exhausted | short
      · exact exhausted
      · exact False.elim (Nat.not_lt_of_ge scratchCapacity short.1)
    | Ok pair =>
      rcases pair with ⟨removed, rest⟩
      obtain ⟨consumed, state, steps, represented, path, counted, settled⟩ := outcome
      have totalSpent := spent_trans initializedCost consumed
      have totalRemaining : rest.remaining.val ≤ limits.work.val := totalSpent.1
      have totalBound : limits.work.val ≤ rest.remaining.val + work basis := totalSpent.2
      have finalCapacity := represented.capacity
      obtain ⟨view, selected, prefixValue⟩ := Access.slice_prefix after layout.signatures finalCapacity
      simp only [bind_tc_ok, uncurry_apply_pair]
      rw [selected]
      simp only [bind_tc_ok]
      obtain ⟨used, subtraction, usedValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := limits.work) (y := rest.remaining) totalSpent.1)
      rw [subtraction]
      simp only [bind_tc_ok]
      have usedValue : used.val = limits.work.val - rest.remaining.val := by simpa using usedValue.1
      have prefixLength : view.val.length = layout.signatures.val := by
        rw [prefixValue, List.length_take, Nat.min_eq_left finalCapacity]
      have prefixRepresents : Represents basis view state := by
        refine ⟨by rw [prefixLength], ?_⟩
        intro i
        have same : view.val.getD i.val none = after.val.getD i.val none := by
          simp only [prefixValue, List.getD, List.getElem?_take, i.isLt, ite_true]
        rw [same]
        exact represented.slots i
      refine ⟨_, rfl, table_frame_trans initialFrame tableFrame, scratchFrame,
        ⟨rfl, prefixLength, state, steps, prefixRepresents, path, counted, settled⟩,
        prefixValue, ?_, initialized, begin, rest, initialization, closure, ?_⟩
      · change used.val ≤ work basis
        omega
      · change used.val + rest.remaining.val = limits.work.val
        omega

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.produce_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.produce_ready
