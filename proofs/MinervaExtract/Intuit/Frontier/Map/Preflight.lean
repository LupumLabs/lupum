import Intuit.Frontier.Map.Spec

/-! Dimension admission precedes every mapping lookup and atom scan. -/

namespace Intuit.Frontier.Map

open Aeneas Aeneas.Std Result intuit

structure Capacity (P : presentation.Presentation) (root : Std.Usize)
    (mapping : Table) (limits : error.Limits) : Prop where
  root : root.val < P.reachability.frame.worlds.val
  length : mapping.val.length = P.reachability.frame.worlds.val
  worlds : P.reachability.frame.worlds.val ≤ limits.worlds.val
  atoms : P.atoms.val ≤ limits.atoms.val
  access : P.reachability.frame.access.val.length ≤ limits.cells.val
  values : P.values.val.length ≤ limits.cells.val
  entries : P.reachability.rows.entries.val.length ≤ limits.cells.val
  mapping : mapping.val.length ≤ limits.cells.val

theorem preflight (P : presentation.Presentation) (root : Std.Usize)
    (mapping : Table) (limits : error.Limits) :
    ∃ result, frontier.cover.preflight P root mapping limits = ok result ∧
      (result = .Ok () ↔ Capacity P root mapping limits) := by
  simp only [frontier.cover.preflight, presentation.Presentation.model,
    reachability.Reachability.impl.frame, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, rows.Rows.impl.entries, bind_tc_ok, error.bound]
  split <;> try simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    frontier.cover.CoverError.Insts.CoreConvertFromRefusal.from]
  · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.root; scalar_tac⟩
  · split <;> try simp only [bind_tc_ok]
    · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.length; scalar_tac⟩
    · split <;> simp only [bind_tc_ok]
      · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.worlds; scalar_tac⟩
      · split <;> simp only [bind_tc_ok]
        · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.atoms; scalar_tac⟩
        · split <;> simp only [bind_tc_ok]
          · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.access; scalar_tac⟩
          · split <;> simp only [bind_tc_ok]
            · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.values; scalar_tac⟩
            · split <;> simp only [bind_tc_ok]
              · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.entries; scalar_tac⟩
              · split <;> simp only [bind_tc_ok]
                · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.mapping; scalar_tac⟩
                · refine ⟨_, rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
                  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
                    by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

end Intuit.Frontier.Map

/-- info: 'Intuit.Frontier.Map.preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.preflight
