import Intuit.Frontier.Negation.Source

/-! A sufficient source allowance remains sufficient and bounds larger-budget executions. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result WP intuit

private theorem dispatch_remainder (work : Std.Usize) (positive : 0 < work.val) :
    ∃ remaining : Std.Usize, remaining.val + 1 = work.val := by
  obtain ⟨remaining, _, difference⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac))
  exact ⟨remaining, by have := difference.1; scalar_tac⟩

theorem SourceReady.more_work {encoding : cnf.Cnf} {Q : frontier.FrontierQuery} {valid : Query.Valid Q}
    {source : Std.Usize} {inside : source.val < Q.observation.reachability.frame.worlds.val}
    {proofs : frontier.negation.FrontierProofs} {position : Std.Usize}
    {scratch : frontier.negation.NegationScratch} {limits : error.Limits}
    (ready : SourceReady encoding Q valid source inside proofs position scratch limits)
    (work : Std.Usize) (larger : limits.work.val ≤ work.val) :
    SourceReady encoding Q valid source inside proofs position scratch { limits with work } := by
  refine ⟨lt_of_lt_of_le ready.1 larger, ?_⟩
  intro reached
  have capacity := ready.2 reached
  by_cases exhausted : (Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true
  · simp only [exhausted, ite_true] at capacity ⊢
    refine ⟨capacity.1.trans larger, ?_⟩
    intro sealed values bound
    obtain ⟨space, budget⟩ := capacity.2 sealed values bound
    exact ⟨⟨space.worlds, space.atoms, space.nodes, space.access, space.values, space.cells, space.storage⟩,
      budget.trans larger⟩
  · simp only [exhausted] at capacity ⊢
    refine ⟨capacity.1, ?_⟩
    intro values bound selected selectedCells remaining spending
    obtain ⟨prior, priorSpending⟩ := dispatch_remainder limits.work ready.1
    have available := capacity.2 values bound selected selectedCells prior priorSpending
    apply available.more_work remaining
    change prior.val ≤ remaining.val
    change remaining.val + 1 = work.val at spending
    omega

theorem SourceReady.same_lengths {encoding : cnf.Cnf} {Q : frontier.FrontierQuery} {valid : Query.Valid Q}
    {source : Std.Usize} {inside : source.val < Q.observation.reachability.frame.worlds.val}
    {proofs : frontier.negation.FrontierProofs} {position : Std.Usize}
    {scratch : frontier.negation.NegationScratch} {limits : error.Limits}
    (ready : SourceReady encoding Q valid source inside proofs position scratch limits)
    (next : frontier.negation.NegationScratch)
    (assignments : next.assignments.val.length = scratch.assignments.val.length)
    (trail : next.trail.val.length = scratch.trail.val.length)
    (evaluation : next.evaluation.val.length = scratch.evaluation.val.length) :
    SourceReady encoding Q valid source inside proofs position next limits := by
  refine ⟨ready.1, ?_⟩
  intro reached
  have capacity := ready.2 reached
  by_cases exhausted : (Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true
  · simp only [exhausted, ite_true] at capacity ⊢
    refine ⟨capacity.1, ?_⟩
    intro sealed values bound
    obtain ⟨space, budget⟩ := capacity.2 sealed values bound
    exact ⟨⟨space.worlds, space.atoms, space.nodes, space.access, space.values, space.cells,
      by rw [evaluation]; exact space.storage⟩, budget⟩
  · simp only [exhausted] at capacity ⊢
    exact ⟨capacity.1, fun values bound selected cells remaining spending =>
      (capacity.2 values bound selected cells remaining spending).same_lengths next.assignments next.trail assignments trail⟩

theorem source_bounded
    {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits}
    {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
    {encodingLimits : error.Limits} {encoding : cnf.Cnf}
    (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula))
    (encoded : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (allowance : Std.Usize)
    (ready : SourceReady encoding Q valid source inside proofs position scratch { limits with work := allowance })
    (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (result : frontier.negation.SourceOutcome)
    (returned : SourceReturned encoding Q valid source inside proofs position scratch limits assignments trail result) :
    (sourceUsed result).val ≤ allowance.val := by
  have positive : 0 < allowance.val := ready.1
  cases result with
  | Skipped used =>
    change used.val ≤ allowance.val
    obtain ⟨absent, _, cost⟩ := returned
    rw [cost]
    by_cases reached : Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source.val = true
    · rw [if_pos reached]
      have exhausted : (Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true := by
        cases closed : (Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted with
        | false => exact False.elim (absent ⟨reached, closed⟩)
        | true => rfl
      have capacity := ready.2 reached
      simp only [exhausted, ite_true] at capacity
      exact capacity.1
    · rw [if_neg reached]
      omega
  | Refuted used =>
    change used.val ≤ allowance.val
    obtain ⟨pending, _, _, values, bound, selected, remaining, leafUsed, selectedCells, _, checked, cost⟩ := returned
    have exhausted : ¬(Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true := by
      rw [pending.2]
      decide
    have capacity := ready.2 pending.1
    simp only [exhausted] at capacity
    obtain ⟨prior, priorSpending⟩ := dispatch_remainder allowance positive
    have available := capacity.2 values bound selected selectedCells prior priorSpending
    have leafBound := pending_bounded formed encoded selected values scratch.assignments scratch.trail
      { limits with work := remaining } leafUsed assignments trail checked
    have enough : pendingWork encoding selected values ≤ prior.val := available.work
    omega
  | Sealed forced used =>
    change used.val ≤ allowance.val
    obtain ⟨sealed, _, values, bound, cost⟩ := returned
    have exhausted := sealed_exhausted Q.observation valid.observation (root Q valid) ⟨source.val, inside⟩ sealed
    have capacity := ready.2 sealed.1
    simp only [exhausted, ite_true] at capacity
    rw [cost]
    exact (capacity.2 ((sealed_iff ..).mp sealed).2 values bound).2

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.SourceReady.more_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.SourceReady.more_work

/-- info: 'Intuit.Frontier.Negation.SourceReady.same_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.SourceReady.same_lengths

/-- info: 'Intuit.Frontier.Negation.source_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_bounded
