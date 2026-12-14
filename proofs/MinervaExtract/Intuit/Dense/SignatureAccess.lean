import Intuit.Dense.Access

/-! Generated signature reads preserve raw node order and exact prefix work. -/

namespace Intuit.Dense.Access

open Aeneas Aeneas.Std Result WP intuit

theorem signature (selected : dense.access.DenseSignature) (valid : ValidSignature selected)
    (node : Std.Usize) (limits : error.Limits) (ready : InputsReady selected.layout.subject limits) :
    dense.access.DenseSignature.implication selected node limits = ok
      (if implicationNode selected.layout.subject.query.formula.nodes node then
        if node.val ≤ limits.work.val then
          .Ok (some (selected.index.val.testBit (selected.layout.subject.query.formula.atoms.val +
            (selected.layout.subject.query.formula.nodes.val.take node.val).countP isImplication)))
        else .Err (.Budget .Work)
      else .Ok none) := by
  simp only [dense.access.DenseSignature.implication,
    preflight_ready selected.layout.subject limits ready, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, frontier.FrontierQuery.impl.query,
    query.Query.impl.formula, formula.Formula.impl.nodes, implication_node]
  by_cases chosen : implicationNode selected.layout.subject.query.formula.nodes node = true
  · simp only [chosen, ite_true]
    obtain ⟨inside, _⟩ := implication_selected _ node chosen
    obtain ⟨part, partRun, partValue⟩ := slice_prefix selected.layout.subject.query.formula.nodes node (by omega)
    rw [partRun]
    simp only [bind_tc_ok]
    obtain ⟨result, countRun, outcome⟩ := count_implications part ⟨limits.work⟩
    rw [countRun]
    simp only [bind_tc_ok]
    have length : part.val.length = node.val := by rw [partValue, List.length_take]; omega
    cases result with
    | Err refusal =>
      obtain ⟨same, short⟩ := outcome
      simp only [length] at short
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, same, if_neg (by omega : ¬node.val ≤ limits.work.val)]
    | Ok pair =>
      rcases pair with ⟨ordinal, remaining⟩
      obtain ⟨exactCount, exactWork⟩ := outcome
      simp only [partValue] at exactCount
      simp only [length] at exactWork
      have fits : node.val ≤ limits.work.val := by omega
      have prefixBound := implication_prefix_bound _ node chosen
      have width := signature_width_bound valid.1
      have offsetBound : selected.layout.subject.query.formula.atoms.val + ordinal.val < Usize.numBits := by
        unfold signatureBits implications at width
        omega
      obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := selected.layout.subject.query.formula.atoms) (y := ordinal)
          (coordinate_fits offsetBound))
      have offsetInside : offset.val < Usize.numBits := by scalar_tac
      simp only [bind_tc_ok, uncurry_apply_pair,
        formula.Formula.impl.atoms, offsetRun, bit selected.index offset offsetInside,
        fits, ite_true]
      simp only [offsetValue, exactCount]
  · simp [chosen]

theorem signature_total (selected : dense.access.DenseSignature) (valid : ValidSignature selected)
    (node : Std.Usize) (limits : error.Limits) :
    ∃ result, dense.access.DenseSignature.implication selected node limits = ok result := by
  obtain ⟨result, run, outcome⟩ := preflight selected.layout.subject limits
  cases result with
  | Err refusal =>
    refine ⟨.Err refusal, ?_⟩
    simp only [dense.access.DenseSignature.implication, run, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | Ok value => exact ⟨_, signature selected valid node limits outcome⟩

end Intuit.Dense.Access

/-- info: 'Intuit.Dense.Access.signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature
/-- info: 'Intuit.Dense.Access.signature_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature_total
