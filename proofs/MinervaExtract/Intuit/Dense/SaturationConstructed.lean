import Intuit.Dense.SaturationRanks

/-! Query and layout construction discharge the producer's semantic basis. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result intuit
open Exclusions

theorem constructed (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (storage after : Admission.Exclusions) (scratch values : Slice Bool) (limits : error.Limits)
    (receipt : dense.saturation.DenseSaturation)
    (accepted : intuit_dense_saturate_extraction_root layout storage scratch limits = ok (.Ok receipt, after, values)) :
    receipt.layout = layout ∧ layout.subject = Q ∧ receipt.work.val ≤ limits.work.val ∧
      receipt.exclusions.val = after.val.take layout.signatures.val ∧
      TableFrame storage after layout.signatures.val ∧ Preserves scratch values 0 F.nodes.val.length ∧
      ∃ basis : Basis layout, ReceiptMeaning basis receipt ∧ receipt.work.val ≤ work basis := by
  obtain ⟨_, formula, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  have dimensions := (layout_sound Q sizing layout sized).1
  have checkedLayout : Frontier.Query.Valid layout.subject := dimensions.retained ▸ checked
  have sizedLayout : Matches layout.subject layout := dimensions.retained ▸ dimensions
  let basis : Basis layout := ⟨checkedLayout, sizedLayout⟩
  obtain ⟨meaning, bound, spent, view, tableFrame, scratchFrame⟩ := returned basis storage after scratch values limits receipt accepted
  refine ⟨meaning.1, dimensions.retained, spent, view, tableFrame, ?_, basis, meaning, bound⟩
  simpa only [dimensions.retained, formula.2.1] using scratchFrame

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.constructed
