import Minerva.Verification.Intuit.SymbolicForcing.Representation

/-! Derived dimensions bound every captured table access. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Access

open Aeneas Aeneas.Std Result intuit
open Representation

private theorem checked_mul_fits (left right : Std.Usize) (fits : left.val * right.val ≤ Usize.max) :
    ∃ value, Usize.checked_mul left right = some value ∧ value.val = left.val * right.val := by
  have specification := Usize.checked_mul_bv_spec left right
  cases run : Usize.checked_mul left right with
  | none =>
    simp only [run] at specification
    exact False.elim (by scalar_tac)
  | some value =>
    simp only [run] at specification
    exact ⟨value, rfl, specification.2.1⟩

theorem index {layout : symbolic.check.Layout} (prepared : Prepared layout)
    (node mask residue : Std.Usize) (nodeBound : node.val < layout.formula.nodes.val.length)
    (maskBound : mask.val < layout.masks.val) (residueBound : residue.val < layout.delta.val) :
    ∃ position, symbolic.check.index layout node mask residue = ok (.Ok position) ∧
      position.val = (node.val * layout.masks.val + mask.val) * layout.delta.val + residue.val ∧
      position.val < layout.cells.val := by
  have positiveMask : 0 < layout.masks.val := by rw [prepared.masksEq]; positivity
  have rowBound : node.val * layout.masks.val + mask.val <
      layout.formula.nodes.val.length * layout.masks.val := by
    have multiply := Nat.mul_le_mul_right layout.masks.val
      (by omega : node.val + 1 ≤ layout.formula.nodes.val.length)
    nlinarith
  have positionBound : (node.val * layout.masks.val + mask.val) * layout.delta.val + residue.val <
      layout.cells.val := by rw [prepared.cellsEq]; nlinarith
  have cellFits : layout.cells.val ≤ Usize.max := by scalar_tac
  have combinedFits : node.val * layout.masks.val + mask.val ≤ Usize.max := by
    nlinarith [prepared.deltaPositive]
  obtain ⟨row, rowRun, rowValue⟩ := checked_mul_fits node layout.masks (by scalar_tac)
  obtain ⟨combined, combinedRun, combinedValue⟩ := Arithmetic.add_success row mask (by scalar_tac)
  have combinedExact : combined.val = node.val * layout.masks.val + mask.val := by omega
  obtain ⟨offset, offsetRun, offsetValue⟩ := checked_mul_fits combined layout.delta (by scalar_tac)
  obtain ⟨position, positionRun, positionValue⟩ := Arithmetic.add_success offset residue (by scalar_tac)
  have positionExact : position.val =
      (node.val * layout.masks.val + mask.val) * layout.delta.val + residue.val := by
    rw [positionValue, offsetValue, combinedExact]
  refine ⟨position, ?_, ?_, ?_⟩
  · simp only [symbolic.check.index, rowRun, lift, bind_tc_ok, combinedRun,
      core.result.Result.Insts.CoreOpsTry.branch, offsetRun, positionRun]
  · exact positionExact
  · rw [positionExact]
    exact positionBound

theorem cutoff_index {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Prepared layout) (tables : Tables layout candidate)
    (node mask residue position : Std.Usize)
    (nodeBound : node.val < layout.formula.nodes.val.length)
    (maskBound : mask.val < layout.masks.val) (residueBound : residue.val < layout.delta.val)
    (positionExact : position.val =
      (node.val * layout.masks.val + mask.val) * layout.delta.val + residue.val) :
    Slice.index_usize candidate.cutoffs position =
      ok (cutoff layout candidate node.val mask.val residue.val) := by
  obtain ⟨index, _, exactIndex, indexBound⟩ := Access.index prepared node mask residue
    nodeBound maskBound residueBound
  have bound : position.val < candidate.cutoffs.val.length := by
    rw [tables.cutoffsLength, positionExact, ← exactIndex]
    exact indexBound
  rw [Intuit.slice_index candidate.cutoffs position .Infinity bound]
  simp only [cutoff, positionExact]

theorem artifact_getters (artifact : symbolic.SymbolicArtifact) :
    intuit_symbolic_formula_extraction_root artifact = ok artifact.layout.formula ∧
    intuit_symbolic_weights_extraction_root artifact = ok artifact.layout.weights ∧
    intuit_symbolic_demands_extraction_root artifact = ok artifact.layout.demands ∧
    intuit_symbolic_phase_extraction_root artifact = ok artifact.layout.phase ∧
    intuit_symbolic_modulus_extraction_root artifact = ok artifact.layout.modulus ∧
    intuit_symbolic_delta_extraction_root artifact = ok artifact.layout.delta ∧
    intuit_symbolic_masks_extraction_root artifact = ok artifact.layout.masks ∧
    intuit_symbolic_minima_extraction_root artifact = ok artifact.evidence.minima ∧
    intuit_symbolic_parents_extraction_root artifact = ok artifact.evidence.parents ∧
    intuit_symbolic_cutoffs_extraction_root artifact = ok artifact.evidence.cutoffs ∧
    intuit_symbolic_work_extraction_root artifact = ok artifact.work := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem answer_getters (answer : symbolic.query.SymbolicAnswer) :
    intuit_symbolic_answer_artifact_extraction_root answer = ok answer.artifact ∧
    intuit_symbolic_answer_node_extraction_root answer = ok answer.node ∧
    intuit_symbolic_answer_mask_extraction_root answer = ok answer.mask ∧
    intuit_symbolic_answer_credit_extraction_root answer = ok answer.credit ∧
    intuit_symbolic_answer_is_forced_extraction_root answer = ok answer.forced ∧
    intuit_symbolic_answer_work_extraction_root answer = ok answer.work := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Minerva.Verification.Intuit.SymbolicForcing.Access

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Access.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Access.index

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Access.cutoff_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Access.cutoff_index

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Access.artifact_getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Access.artifact_getters

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Access.answer_getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Access.answer_getters
