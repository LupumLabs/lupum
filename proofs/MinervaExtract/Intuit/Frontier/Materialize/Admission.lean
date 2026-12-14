import Intuit.Frontier.Materialize.Layout

/-! Admission reserves all output storage and work before any write. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result intuit

structure Capacity (witness : frontier.FrontierWitness) (layout : frontier.materialize.FrontierLayout)
    (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (valuation : Slice Bool) (embedding : Slice Std.Usize) (limits : error.Limits) : Prop where
  worlds : layout.worlds.val ≤ limits.worlds.val
  atoms : witness.subject.observation.atoms.val ≤ limits.atoms.val
  slots : layout.entries.val ≤ limits.cells.val
  values : layout.valuation.val ≤ limits.cells.val
  prefixes : layout.worlds.val ≤ prefixes.val.length
  entries : layout.entries.val ≤ entries.val.length
  valuation : layout.valuation.val ≤ valuation.val.length
  embedding : layout.embedding.val ≤ embedding.val.length
  work : layout.work.val ≤ limits.work.val

theorem admit (witness : frontier.FrontierWitness) (layout : frontier.materialize.FrontierLayout)
    (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (valuation : Slice Bool) (embedding : Slice Std.Usize) (limits : error.Limits) :
    ∃ result, frontier.materialize.FrontierWitness.admit witness layout prefixes entries valuation embedding limits = ok result ∧
      (result = .Ok () ↔ Capacity witness layout prefixes entries valuation embedding limits) := by
  simp only [frontier.materialize.FrontierWitness.admit, error.bound, frontier.materialize.storage,
    presentation.Presentation.model, reachability.Reachability.impl.frame, model.Model.impl.atoms]
  by_cases h0 : layout.worlds > limits.worlds
  · simp only [h0, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
    refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
    intro capacity
    have bound := capacity.worlds
    scalar_tac
  · simp only [h0, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases h1 : witness.subject.observation.atoms > limits.atoms
    · simp only [h1, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
      refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
      intro capacity
      have bound := capacity.atoms
      scalar_tac
    · simp only [h1, ite_false, bind_tc_ok]
      by_cases h2 : layout.entries > limits.cells
      · simp only [h2, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
        refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
        intro capacity
        have bound := capacity.slots
        scalar_tac
      · simp only [h2, ite_false, bind_tc_ok]
        by_cases h3 : layout.valuation > limits.cells
        · simp only [h3, ite_true, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
          refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
          intro capacity
          have bound := capacity.values
          scalar_tac
        · simp only [h3, ite_false, bind_tc_ok]
          by_cases h4 : Slice.len prefixes < layout.worlds
          · simp only [h4, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
            refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
            intro capacity
            have bound := capacity.prefixes
            scalar_tac
          · simp only [h4, ite_false, bind_tc_ok]
            by_cases h5 : Slice.len entries < layout.entries
            · simp only [h5, ite_true, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
              refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
              intro capacity
              have bound := capacity.entries
              scalar_tac
            · simp only [h5, ite_false, bind_tc_ok]
              by_cases h6 : Slice.len valuation < layout.valuation
              · simp only [h6, ite_true, bind_tc_ok,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from, frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
                refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
                intro capacity
                have bound := capacity.valuation
                scalar_tac
              · simp only [h6, ite_false, bind_tc_ok]
                by_cases h7 : Slice.len embedding < layout.embedding
                · simp only [h7, ite_true, bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
                  refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
                  intro capacity
                  have bound := capacity.embedding
                  scalar_tac
                · simp only [h7, ite_false, bind_tc_ok]
                  by_cases h8 : layout.work > limits.work
                  · simp only [h8, ite_true, bind_tc_ok,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                      frontier.materialize.MaterializationError.Insts.CoreConvertFromRefusal.from]
                    refine ⟨_, rfl, iff_of_false (by intro h; cases h) ?_⟩
                    intro capacity
                    have bound := capacity.work
                    scalar_tac
                  · simp only [h8, ite_false, bind_tc_ok]
                    exact ⟨_, rfl, ⟨fun _ => ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
                      by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩, fun _ => rfl⟩⟩

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.Capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Capacity

/-- info: 'Intuit.Frontier.Materialize.admit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.admit
