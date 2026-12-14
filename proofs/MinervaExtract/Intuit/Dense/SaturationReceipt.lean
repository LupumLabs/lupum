import Intuit.Dense.SaturationValidation
import MinervaOrder.IntuitionisticSerialRanks

/-! A successful generated return supplies the settled state required by realization. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

theorem returned {layout : dense.DenseLayout} (basis : Basis layout) (storage after : Admission.Exclusions)
    (scratch values : Slice Bool) (limits : error.Limits) (receipt : dense.saturation.DenseSaturation)
    (accepted : intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Ok receipt, after, values)) :
    ReceiptMeaning basis receipt ∧ receipt.work.val ≤ work basis ∧ receipt.work.val ≤ limits.work.val ∧
      receipt.exclusions.val = after.val.take layout.signatures.val ∧
      TableFrame storage after layout.signatures.val ∧ Preserves scratch values 0 layout.subject.query.formula.nodes.val.length := by
  obtain ⟨pair, actual, outcome⟩ := producer_run basis storage scratch limits
  rw [accepted] at actual
  cases actual
  cases failed : firstFailure layout storage scratch limits with
  | some refusal => simp only [failed] at outcome; cases outcome
  | none =>
    simp only [failed, Production] at outcome
    obtain ⟨tableFrame, scratchFrame, meaning, view, bounded, initialized, begin, rest, _, _, spent⟩ := outcome
    exact ⟨meaning, bounded, by omega, view, tableFrame, scratchFrame⟩

theorem sufficient {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (scratch : Slice Bool) (limits : error.Limits) (ready : firstFailure layout storage scratch limits = none)
    (affordable : work basis ≤ limits.work.val) :
    ∃ receipt after values, intuit_dense_saturate_extraction_root layout storage scratch limits =
      ok (.Ok receipt, after, values) := by
  obtain ⟨⟨result, after, values⟩, actual, outcome⟩ := producer_run basis storage scratch limits
  simp only [ready, Production] at outcome
  cases result with
  | Err refusal => exact False.elim (Nat.not_lt_of_ge affordable outcome.2.2.2)
  | Ok receipt => exact ⟨receipt, after, values, actual⟩

theorem returned_work {layout : dense.DenseLayout} (basis : Basis layout) (storage after : Admission.Exclusions)
    (scratch values : Slice Bool) (limits : error.Limits) (receipt : dense.saturation.DenseSaturation)
    (accepted : intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Ok receipt, after, values)) :
    ∃ initialized begin rest,
      dense.saturation.initialize layout.signatures storage ⟨limits.work⟩ = ok (.Ok begin, initialized) ∧
      dense.saturation.close layout initialized scratch begin = ok (.Ok (receipt.removed, rest), after, values) ∧
      receipt.work.val = limits.work.val - rest.remaining.val := by
  obtain ⟨pair, actual, outcome⟩ := producer_run basis storage scratch limits
  rw [accepted] at actual
  cases actual
  cases failed : firstFailure layout storage scratch limits with
  | some refusal => simp only [failed] at outcome; cases outcome
  | none =>
    simp only [failed, Production] at outcome
    obtain ⟨_, _, _, _, _, initialized, begin, rest, initialization, closure, spent⟩ := outcome
    exact ⟨initialized, begin, rest, initialization, closure, by omega⟩

theorem returned_prefix {layout : dense.DenseLayout} (basis : Basis layout) (storage after : Admission.Exclusions)
    (scratch values : Slice Bool) (limits : error.Limits) (receipt : dense.saturation.DenseSaturation)
    (accepted : intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Ok receipt, after, values)) :
    (∀ i < layout.signatures.val, receipt.exclusions.val.getD i none = after.val.getD i none) ∧
      (∀ i, layout.signatures.val ≤ i → after.val.getD i none = storage.val.getD i none) := by
  obtain ⟨_, _, _, view, frame, _⟩ := returned basis storage after scratch values limits receipt accepted
  refine ⟨?_, frame.2⟩
  intro i active
  rw [view]
  simp only [List.getD, List.getElem?_take, active, ite_true]

theorem receipt_realizable {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt)
    (i : Fin layout.signatures.val) (lawful : Signature.Local basis.code (basis.key i)) :
    receipt.exclusions.val.getD i.val none = none ↔
      ∃ n ≤ 2 ^ (layout.subject.observation.atoms.val + basis.code.impCount), ∃ F : Frame n,
        ∃ M : Model F (Fin layout.subject.observation.atoms.val), ∃ w : Fin n,
          Signature.actual basis.code M.semantic ⟨w⟩ = basis.key i := by
  obtain ⟨_, _, state, steps, represented, _, _, settled⟩ := meaning
  exact (absent_iff represented i lawful).trans
    (Signature.Serial.settled_realizable basis.code state settled ⟨basis.key i, lawful⟩)

theorem receipt_nonlocal {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt)
    (i : Fin layout.signatures.val) (nonlocal : ¬Signature.Local basis.code (basis.key i)) :
    receipt.exclusions.val.getD i.val none = none := by
  classical
  obtain ⟨_, _, state, steps, represented, _, _, _⟩ := meaning
  have slot := represented.slots i
  simp only [CertificateCheck.exclusionTable, Vector.getElem_ofFn] at slot
  change Admission.ExclusionRepresents layout.subject basis.checked (receipt.exclusions.val.getD i.val none)
    (if lawful : Signature.Local basis.code (basis.key i) then state.records ⟨basis.key i, lawful⟩ else none) at slot
  simpa only [dif_neg nonlocal, Admission.ExclusionRepresents] using slot

theorem receipt_state {layout : dense.DenseLayout} (basis : Basis layout)
    (receipt : dense.saturation.DenseSaturation) (meaning : ReceiptMeaning basis receipt) :
    ∃ state : Signature.Serial.State basis.code, Represents basis receipt.exclusions state ∧
      state.count = receipt.removed.val ∧ Signature.Serial.Settled basis.code state ∧ Signature.Serial.Ranked basis.code state := by
  obtain ⟨_, _, state, steps, represented, path, counted, settled⟩ := meaning
  exact ⟨state, represented, counted.symm, settled, Signature.Serial.initial_run_ranked basis.code path⟩

theorem layout_return (receipt : dense.saturation.DenseSaturation) :
    intuit_dense_saturation_layout_extraction_root receipt = ok receipt.layout := rfl

theorem exclusions_return (receipt : dense.saturation.DenseSaturation) :
    intuit_dense_saturation_exclusions_extraction_root receipt = ok receipt.exclusions := rfl

theorem removed_return (receipt : dense.saturation.DenseSaturation) :
    intuit_dense_saturation_removed_extraction_root receipt = ok receipt.removed := rfl

theorem work_return (receipt : dense.saturation.DenseSaturation) :
    intuit_dense_saturation_work_extraction_root receipt = ok receipt.work := rfl

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.returned

/-- info: 'Intuit.Dense.Saturation.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.sufficient

/-- info: 'Intuit.Dense.Saturation.returned_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.returned_work

/-- info: 'Intuit.Dense.Saturation.returned_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.returned_prefix

/-- info: 'Intuit.Dense.Saturation.receipt_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_realizable

/-- info: 'Intuit.Dense.Saturation.receipt_nonlocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_nonlocal

/-- info: 'Intuit.Dense.Saturation.receipt_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.receipt_state

/-- info: 'Intuit.Dense.Saturation.layout_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.layout_return

/-- info: 'Intuit.Dense.Saturation.exclusions_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.exclusions_return

/-- info: 'Intuit.Dense.Saturation.removed_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.removed_return

/-- info: 'Intuit.Dense.Saturation.work_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.work_return
