import Intuit.Dense.ReconstructCell

/-! Completed cells preserve all prior node rows and all excess scratch. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem row_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (node : formula.Node)
    (position ordinal : Std.Usize)
    (hn : Intuit.Formula.NodeValid selected.layout.subject.observation.atoms.val position.val node)
    (impBound : isImplication node = true → ordinal.val < implications selected.layout.subject)
    (ordinalCount : ordinal.val = (selected.layout.subject.query.formula.nodes.val.take position.val).countP isImplication)
    (prior : Fin position.val → Fin (frame selected).worlds.val → Bool)
    (table : Slice Bool) (budget : error.Budget)
    (ht : (position.val + 1) * (frame selected).worlds.val ≤ table.val.length)
    (hp : Row.Prior table (frame selected).worlds.val position.val prior) :
    ∃ result updated, dense.reconstruct.row selected node position ordinal table budget = ok (result, updated) ∧
      Preserves table updated (position.val * (frame selected).worlds.val)
        ((position.val + 1) * (frame selected).worlds.val) ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < rowWork selected node (frame selected).worlds.val
      | .Ok rest =>
        rest.remaining.val + rowWork selected node (frame selected).worlds.val = budget.remaining.val ∧
        ∀ w : Fin (frame selected).worlds.val,
          updated.val.getD (position.val * (frame selected).worlds.val + w.val) false =
            meaning selected checked position.val node hn prior w := by
  let inv := fun p : formula.Node × Slice Bool × error.Budget × Std.Usize × Std.Usize =>
    p.1 = node ∧ p.2.2.2.2.val ≤ (frame selected).worlds.val ∧
    p.2.2.2.1.val = pendingBefore selected p.2.2.2.2.val ∧
    p.2.2.1.remaining.val + rowWork selected node p.2.2.2.2.val = budget.remaining.val ∧
    Preserves table p.2.1 (position.val * (frame selected).worlds.val)
      ((position.val + 1) * (frame selected).worlds.val) ∧
    ∀ w : Fin (frame selected).worlds.val, w.val < p.2.2.2.2.val →
      p.2.1.val.getD (position.val * (frame selected).worlds.val + w.val) false =
        meaning selected checked position.val node hn prior w
  suffices complete : ∃ pair, dense.reconstruct.row selected node position ordinal table budget = ok pair ∧
      Preserves table pair.2 (position.val * (frame selected).worlds.val)
        ((position.val + 1) * (frame selected).worlds.val) ∧
      (match pair.1 with
      | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < rowWork selected node (frame selected).worlds.val
      | .Ok rest =>
        rest.remaining.val + rowWork selected node (frame selected).worlds.val = budget.remaining.val ∧
        ∀ w : Fin (frame selected).worlds.val,
          pair.2.val.getD (position.val * (frame selected).worlds.val + w.val) false =
            meaning selected checked position.val node hn prior w) by
    obtain ⟨⟨result, updated⟩, run, outcome⟩ := complete
    exact ⟨result, updated, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => (frame selected).worlds.val - p.2.2.2.2.val)
  · rintro ⟨nextNode, current, remaining, pending, world⟩ ⟨same, hw, hc, hb, hs, hrow⟩
    dsimp only at same
    subst nextNode
    dsimp at hw hc hb hs hrow ⊢
    by_cases more : world.val < (frame selected).worlds.val
    · have capacity : (position.val + 1) * (frame selected).worlds.val ≤ current.val.length := by
        rw [hs.1]; exact ht
      have previous : Row.Prior current (frame selected).worlds.val position.val prior := by
        intro i w
        have index : i.val * (frame selected).worlds.val + w.val < position.val * (frame selected).worlds.val := by
          have := i.isLt; have := w.isLt; nlinarith
        exact (hs.2 _ (Or.inl index)).trans (hp i w)
      obtain ⟨result, run, step⟩ := cell_run selected valid checked node position ordinal pending world
        hn impBound ordinalCount hc prior current remaining capacity more previous
      dsimp only [cellBody] at run
      rw [run]
      simp only [spec_ok]
      cases result with
      | done pair =>
        rcases pair with ⟨result, updated⟩
        cases result with
        | Ok rest => exact False.elim step
        | Err refusal =>
          rcases step with ⟨equal, cost, rfl⟩
          have headerInside : world.val < (headers selected).val.length := by
            rw [headers_length selected checked]; exact more
          have bound := rowWork_mono selected node (show world.val + 1 ≤ (frame selected).worlds.val by omega)
          rw [rowWork_succ selected node world.val headerInside] at bound
          exact ⟨hs, equal, by omega⟩
      | cont state =>
        rcases state with ⟨nextNode, updated, rest, nextPending, nextWorld⟩
        rcases step with ⟨same, advanced, counted, cost, rfl⟩
        subst nextNode
        have writeInside : position.val * (frame selected).worlds.val + world.val < current.val.length := by nlinarith
        have headerInside : world.val < (headers selected).val.length := by
          rw [headers_length selected checked]; exact more
        dsimp only [inv]
        refine ⟨⟨rfl, by omega, by simpa only [advanced] using counted, ?_,
          preserves_update _ hs (by omega) (by nlinarith) writeInside, ?_⟩, by omega⟩
        · rw [advanced, rowWork_succ selected node world.val headerInside]
          omega
        · intro w hw
          rw [updated_value _ _ _ _ writeInside]
          by_cases equal : world.val = w.val
          · simp only [equal, ite_true]
          · rw [if_neg (by omega)]
            exact hrow w (by omega)
    · rw [dense.reconstruct.row_loop.body]
      have outside : ¬world < (frame selected).worlds := more
      have last : world.val = (frame selected).worlds.val := by omega
      simp only [checked.model, Presentation.rawModel, outside, ite_false, spec_ok]
      exact ⟨hs, by simpa only [last] using hb, fun w => hrow w (by omega)⟩
  · exact ⟨rfl, by simp, by simp [pendingBefore], by simp [rowWork], ⟨rfl, fun _ _ => rfl⟩, by simp⟩

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.row_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.row_run
