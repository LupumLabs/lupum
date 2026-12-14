import Intuit.Frontier.Classical
import Intuit.Frontier.Scan

/-! Admission bounds retained inputs independently of the singleton evaluator. -/

namespace Intuit.Frontier

open Aeneas Aeneas.Std Result intuit

structure Capacity (Q : frontier.FrontierQuery) (scratch : Slice Bool) (limits : error.Limits) : Prop where
  worlds : Q.query.model.frame.worlds.val ≤ limits.worlds.val
  atoms : Q.query.model.atoms.val ≤ limits.atoms.val
  nodes : Q.query.formula.nodes.val.length ≤ limits.nodes.val
  access : Q.query.model.frame.access.val.length ≤ limits.cells.val
  values : Q.query.model.values.val.length ≤ limits.cells.val
  slots : Q.observation.reachability.rows.entries.val.length ≤ limits.cells.val
  cells : Q.query.formula.nodes.val.length ≤ limits.cells.val
  storage : Q.query.formula.nodes.val.length ≤ scratch.val.length

theorem preflight (Q : frontier.FrontierQuery) (scratch : Slice Bool) (limits : error.Limits) :
    ∃ r, frontier.FrontierQuery.preflight Q scratch limits = ok r ∧
      (r = .Ok () ↔ Capacity Q scratch limits) := by
  simp only [frontier.FrontierQuery.preflight, frontier.FrontierQuery.required_cells,
    presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
    rows.Rows.impl.entries, bind_tc_ok, error.bound]
  split <;> simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.worlds; scalar_tac⟩
  · split <;> simp only [bind_tc_ok]
    · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.atoms; scalar_tac⟩
    · split <;> simp only [bind_tc_ok]
      · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.nodes; scalar_tac⟩
      · split <;> simp only [bind_tc_ok]
        · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.access; scalar_tac⟩
        · split <;> simp only [bind_tc_ok]
          · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.values; scalar_tac⟩
          · split <;> simp only [bind_tc_ok]
            · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.slots; scalar_tac⟩
            · split <;> simp only [bind_tc_ok]
              · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.cells; scalar_tac⟩
              · split
                · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.storage; scalar_tac⟩
                · refine ⟨_, rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
                  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
                    by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem Capacity.classical {Q : frontier.FrontierQuery} (valid : Query.Valid Q)
    {scratch : Slice Bool} {limits : error.Limits} (capacity : Capacity Q scratch limits)
    (values : Slice Bool) (length : values.val.length = Q.query.formula.atoms.val) :
    Evaluation.Capacity (Classical.query Q.query.formula values) scratch limits := by
  have model : Intuit.Model.Valid Q.query.model := valid.model ▸ valid.observation.model
  have nonempty : 0 < Q.query.model.frame.worlds.val := by
    have := valid.query.subject.world
    omega
  have vocabulary := congrArg (fun u : Std.Usize => u.val) valid.query.subject.vocabulary
  refine ⟨?_, ?_, capacity.nodes, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ limits.worlds.val
    have := capacity.worlds
    omega
  · change Q.query.formula.atoms.val ≤ limits.atoms.val
    rw [vocabulary]
    exact capacity.atoms
  · change 1 ≤ limits.cells.val
    have := capacity.access
    rw [model.1.1] at this
    nlinarith
  · change values.val.length ≤ limits.cells.val
    rw [length, vocabulary]
    have := capacity.values
    rw [model.2.1] at this
    nlinarith
  · exact capacity.cells
  · exact capacity.storage

end Intuit.Frontier

/-- info: 'Intuit.Frontier.Capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Capacity

/-- info: 'Intuit.Frontier.preflight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.preflight

/-- info: 'Intuit.Frontier.Capacity.classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Capacity.classical
