import Intuit.Frontier.Negation.CoverageSpec

/-! Whole-query admission bounds every retained table and each scratch prefix. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result intuit

structure Capacity (encoding : cnf.Cnf) (Q : frontier.FrontierQuery)
    (proofs : frontier.negation.FrontierProofs) (assignments trail : Std.Usize)
    (evaluation : Slice Bool) (limits : error.Limits) : Prop where
  «variables» : encoding.«variables».val ≤ limits.cells.val
  clauses : encoding.ends.val.length ≤ limits.cells.val
  baseLiterals : encoding.literals.val.length ≤ limits.cells.val
  entries : proofs.entries.val.length ≤ limits.cells.val
  steps : proofs.steps.val.length ≤ limits.cells.val
  literals : proofs.literals.val.length ≤ limits.cells.val
  hints : proofs.hints.val.length ≤ limits.cells.val
  assignments : encoding.«variables».val ≤ assignments.val
  trail : encoding.«variables».val ≤ trail.val
  query : Intuit.Frontier.Capacity Q evaluation limits

theorem preflight (encoding : cnf.Cnf) (Q : frontier.FrontierQuery)
    (proofs : frontier.negation.FrontierProofs) (assignments trail : Std.Usize)
    (evaluation : Slice Bool) (limits : error.Limits) :
    ∃ result, frontier.negation.preflight encoding Q proofs assignments trail evaluation limits = ok result ∧
      (result = .Ok () ↔ Capacity encoding Q proofs assignments trail evaluation limits) := by
  obtain ⟨queryResult, queryRun, queryCapacity⟩ := Intuit.Frontier.preflight Q evaluation limits
  simp only [frontier.negation.preflight, cnf.Cnf.impl.variables, cnf.Cnf.impl.ends,
    cnf.Cnf.impl.literals, frontier.FrontierQuery.required_cells, bind_tc_ok, error.bound,
    frontier.negation.storage]
  split <;> simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from, core.convert.FromSame.from]
  · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.variables; scalar_tac⟩
  · split <;> simp only [bind_tc_ok]
    · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.clauses; scalar_tac⟩
    · split <;> simp only [bind_tc_ok]
      · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.baseLiterals; scalar_tac⟩
      · split <;> simp only [bind_tc_ok]
        · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.entries; scalar_tac⟩
        · split <;> simp only [bind_tc_ok]
          · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.steps; scalar_tac⟩
          · split <;> simp only [bind_tc_ok]
            · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.literals; scalar_tac⟩
            · split <;> simp only [bind_tc_ok]
              · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.hints; scalar_tac⟩
              · split <;> simp only [bind_tc_ok]
                · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.assignments; scalar_tac⟩
                · split <;> simp only [bind_tc_ok]
                  · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.trail; scalar_tac⟩
                  · split <;> simp only [bind_tc_ok]
                    · exact ⟨_, rfl, by constructor; intro h; cases h; intro h; exfalso; have := h.query.storage; scalar_tac⟩
                    · rw [queryRun]
                      simp only [bind_tc_ok]
                      cases queryResult with
                      | Err failure =>
                        simp only [bind_tc_ok]
                        refine ⟨_, rfl, ?_, ?_⟩
                        · intro impossible
                          cases impossible
                        · intro capacity
                          have impossible := queryCapacity.mpr capacity.query
                          cases impossible
                      | Ok accepted =>
                        cases accepted
                        simp only [bind_tc_ok]
                        refine ⟨_, rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
                        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
                          by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac,
                          by scalar_tac, queryCapacity.mp rfl⟩

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.preflight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.preflight
