import Intuit.Dense.ExclusionDecode

/-! Source classification retains scalar operands only after decoding and checking local laws. -/

namespace Intuit.Dense.Exclusions

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def SourceLaw {layout : dense.DenseLayout} (basis : Basis layout) (index : Fin layout.signatures.val)
    (entry : Signature.Exclusion basis.code) : dense.exclusions.Source → Prop
  | .Ignored => ¬Signature.Local basis.code (basis.key index)
  | .Invalid => Signature.Local basis.code (basis.key index) ∧ (basis.key index).2 entry.reason = true
  | .Witnesses left right => Signature.Local basis.code (basis.key index) ∧ (basis.key index).2 entry.reason = false ∧
      left.val = (basis.code.implicationAt entry.reason).antecedent.val ∧
      right.val = (basis.code.implicationAt entry.reason).consequent.val

theorem classify_run {layout : dense.DenseLayout} (basis : Basis layout) (position : Std.Usize)
    (inside : position.val < layout.signatures.val) (entry : dense.certificate.DenseExclusion)
    (semantic : Signature.Exclusion basis.code)
    (represents : Admission.ExclusionRepresents layout.subject basis.checked (some entry) (some semantic))
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.exclusions.classify ⟨layout, position⟩ entry scratch initial = ok pair ∧
      Preserves scratch pair.2 0 layout.subject.query.formula.nodes.val.length ∧
      match pair.1 with
      | .Err refusal => Refused layout.subject.query.formula.nodes.val.length scratch.val.length initial
          (2 * layout.subject.query.formula.nodes.val.length) refusal
      | .Ok (state, rest) => Spent initial rest (2 * layout.subject.query.formula.nodes.val.length) ∧
          SourceLaw basis ⟨position.val, inside⟩ semantic state := by
  obtain ⟨⟨result, after⟩, decoding, preserved, outcome⟩ := decode_run basis position inside scratch initial
  simp only [dense.exclusions.classify, decoding, bind_tc_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, preserved, refused_mono outcome (by omega)⟩
  | Ok pair =>
    rcases pair with ⟨decoded, middle⟩
    simp only [bind_tc_ok, uncurry_apply_pair]
    obtain ⟨decodeSpent, retained, meaning⟩ := outcome
    obtain ⟨result, scanned, outcome⟩ := locality_run basis position inside decoded retained meaning middle
    rw [scanned]
    simp only [bind_tc_ok]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, preserved, ?_⟩
      exact refused_mono (refused_after decodeSpent (Or.inl outcome)) (by omega)
    | Ok pair =>
      rcases pair with ⟨flag, rest⟩
      simp only [bind_tc_ok, uncurry_apply_pair]
      obtain ⟨scanSpent, lawful⟩ := outcome
      have spent : Spent initial rest (2 * layout.subject.query.formula.nodes.val.length) :=
        spent_mono (spent_trans decodeSpent scanSpent) (by omega)
      cases flag with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, preserved, spent, fun h => Bool.false_ne_true (lawful.mpr h)⟩
      | true =>
        have lawful := lawful.mp rfl
        simp only [ite_true, dense.decode.DenseValues.impl.values, bind_tc_ok]
        obtain ⟨_, coordinate, left, right, node, antecedent, consequent⟩ := represented_operands basis entry semantic represents
        have rawInside : entry.implication.val < layout.subject.query.formula.nodes.val.length := by
          rw [←coordinate]
          exact (basis.code.implicationAt semantic.reason).position.isLt
        rw [slice_index decoded.values entry.implication false (by rw [meaning.1]; exact rawInside)]
        simp only [bind_tc_ok]
        have bit : decoded.values.val.getD entry.implication.val false =
            (basis.key ⟨position.val, inside⟩).2 semantic.reason := by
          rw [←coordinate, meaning.2, Signature.implication_value]
        rw [bit]
        cases sourceBit : (basis.key ⟨position.val, inside⟩).2 semantic.reason with
        | true =>
          simp only [ite_true]
          exact ⟨_, rfl, preserved, spent, lawful, sourceBit⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, dense.access.DenseSignature.impl.layout,
            dense.DenseLayout.impl.subject, frontier.FrontierQuery.impl.query, query.Query.impl.formula,
            formula.Formula.impl.nodes, bind_tc_ok,
            slice_index layout.subject.query.formula.nodes entry.implication .Bottom rawInside, node]
          exact ⟨_, rfl, preserved, spent, lawful, sourceBit, antecedent, consequent⟩

end Intuit.Dense.Exclusions

/-- info: 'Intuit.Dense.Exclusions.classify_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Exclusions.classify_run
