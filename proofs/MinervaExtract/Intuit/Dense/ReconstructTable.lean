import Intuit.Dense.ReconstructRow

/-! The metered table loop implements every instruction of the retained DAG. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def TableOutcome (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (budget : error.Budget)
    (pair : core.result.Result error.Budget error.Refusal × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 (selected.layout.subject.query.formula.nodes.val.length * (frame selected).worlds.val) ∧
    match pair.1 with
    | .Err refusal => refusal = workRefusal ∧
        budget.remaining.val < tableWork selected selected.layout.subject.query.formula.nodes.val.length
    | .Ok rest =>
        rest.remaining.val + tableWork selected selected.layout.subject.query.formula.nodes.val.length = budget.remaining.val ∧
        ∀ i w, pair.2.val.getD (i.val * (frame selected).worlds.val + w.val) false = values selected checked i w

theorem table_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch : Slice Bool) (budget : error.Budget)
    (capacity : selected.layout.subject.query.formula.nodes.val.length * (frame selected).worlds.val ≤ scratch.val.length) :
    ∃ pair, dense.reconstruct.table selected scratch budget = ok pair ∧ TableOutcome selected checked scratch budget pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize × Std.Usize =>
    p.2.2.2.val ≤ selected.layout.subject.query.formula.nodes.val.length ∧
    p.2.2.1.val = (selected.layout.subject.query.formula.nodes.val.take p.2.2.2.val).countP isImplication ∧
    p.2.1.remaining.val + tableWork selected p.2.2.2.val = budget.remaining.val ∧
    Preserves scratch p.1 0 (selected.layout.subject.query.formula.nodes.val.length * (frame selected).worlds.val) ∧
    ∀ i : Fin selected.layout.subject.query.formula.nodes.val.length, i.val < p.2.2.2.val → ∀ w : Fin (frame selected).worlds.val,
      p.1.val.getD (i.val * (frame selected).worlds.val + w.val) false = values selected checked i w
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => selected.layout.subject.query.formula.nodes.val.length - p.2.2.2.val)
  · rintro ⟨current, remaining, ordinal, position⟩ ⟨hk, hc, hb, hs, hrows⟩
    dsimp at hk hc hb hs hrows ⊢
    rw [dense.reconstruct.table_loop.body]
    by_cases more : position.val < selected.layout.subject.query.formula.nodes.val.length
    · have inside : position < Slice.len selected.layout.subject.query.formula.nodes := more
      simp only [inside, ite_true]
      have bound := tableWork_mono selected (show position.val + 1 ≤ selected.layout.subject.query.formula.nodes.val.length by omega)
      rw [tableWork_succ selected checked position.val more] at bound
      obtain ⟨result, spendRun, spent⟩ := spend remaining
      rw [spendRun]
      simp only [bind_tc_ok]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨hs, spent.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨node, readRun, nodeValue⟩ := spec_imp_exists (Slice.index_usize_spec selected.layout.subject.query.formula.nodes position more)
        rw [readRun]
        simp only [bind_tc_ok, nodeValue]
        have rowCapacity : (position.val + 1) * (frame selected).worlds.val ≤ current.val.length := by
          rw [hs.1]
          have := Nat.mul_le_mul_right (frame selected).worlds.val (show position.val + 1 ≤ selected.layout.subject.query.formula.nodes.val.length by omega)
          omega
        have previous : Row.Prior current (frame selected).worlds.val position.val
            (fun j => values selected checked ⟨j.val, lt_trans j.isLt more⟩) := by
          intro i w
          exact hrows ⟨i.val, lt_trans i.isLt more⟩ i.isLt w
        have impBound : isImplication selected.layout.subject.query.formula.nodes.val[position.val] = true → ordinal.val < implications selected.layout.subject := by
          intro chosen
          rw [hc]
          exact Ordinal.prefix_count_lt selected.layout.subject.query.formula.nodes.val isImplication ⟨⟨position.val, more⟩, chosen⟩
        obtain ⟨result, updated, run, preserved, row⟩ := row_run selected valid checked selected.layout.subject.query.formula.nodes.val[position.val]
          position ordinal ((Frontier.Check.subject selected.layout.subject checked).nodes ⟨position.val, more⟩)
          impBound hc _ current rest rowCapacity previous
        erw [run]
        simp only [bind_tc_ok, uncurry_apply_pair]
        have allPreserved : Preserves scratch updated 0 (selected.layout.subject.query.formula.nodes.val.length * (frame selected).worlds.val) := by
          refine ⟨preserved.1.trans hs.1, ?_⟩
          intro queried hq
          have := Nat.mul_le_mul_right (frame selected).worlds.val (show position.val + 1 ≤ selected.layout.subject.query.formula.nodes.val.length by omega)
          exact (preserved.2 queried (Or.inr (by omega))).trans (hs.2 queried hq)
        cases result with
        | Err refusal =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          exact ⟨allPreserved, row.1, by omega⟩
        | Ok after =>
          have ordinalBound : ordinal.val < Usize.max := by
            have count := List.countP_le_length (p := isImplication) (l := selected.layout.subject.query.formula.nodes.val.take position.val)
            rw [List.length_take] at count
            have upper := Slice.length_ineq selected.layout.subject.query.formula.nodes
            omega
          obtain ⟨nextOrdinal, ordinalRun, ordinalValue⟩ := implication_increment selected.layout.subject.query.formula.nodes.val[position.val] ordinal ordinalBound
          obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          have nextVal : next.val = position.val + 1 := by simpa using nextValue
          have advanced : inv (updated, after, nextOrdinal, next) ∧
              selected.layout.subject.query.formula.nodes.val.length - next.val <
                selected.layout.subject.query.formula.nodes.val.length - position.val := by
            dsimp only [inv]
            refine ⟨⟨by omega, ?_, ?_, allPreserved, ?_⟩, by omega⟩
            · rw [nextVal, List.take_succ_eq_append_getElem more, List.countP_append,
                List.countP_singleton, ordinalValue, hc]
              rfl
            · rw [nextVal, tableWork_succ selected checked position.val more]
              have := row.1
              omega
            · intro i hi w
              by_cases earlier : i.val < position.val
              · have index : i.val * (frame selected).worlds.val + w.val < position.val * (frame selected).worlds.val := by
                  have := w.isLt; nlinarith
                exact (preserved.2 _ (Or.inl index)).trans (hrows i earlier w)
              · have equal : i = ⟨position.val, more⟩ := by
                  apply Fin.ext
                  change i.val = position.val
                  omega
                subst i
                exact (row.2 w).trans (congrFun (meaning_node selected checked ⟨position.val, more⟩) w)
          cases nodeEq : selected.layout.subject.query.formula.nodes.val[position.val] <;>
            simp only [nodeEq] at ordinalRun ⊢ <;>
            simp only [ordinalRun, bind_tc_ok, nextRun, spec_ok] <;> exact advanced
    · have outside : ¬position < Slice.len selected.layout.subject.query.formula.nodes := more
      have last : position.val = selected.layout.subject.query.formula.nodes.val.length := by omega
      simp only [outside, ite_false, spec_ok]
      exact ⟨hs, by simpa only [last] using hb, fun i w => hrows i (by omega) w⟩
  · exact ⟨by simp, by simp, by simp [tableWork], ⟨rfl, fun _ _ => rfl⟩, by simp⟩

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.TableOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.TableOutcome

/-- info: 'Intuit.Dense.Reconstruct.table_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.table_run
