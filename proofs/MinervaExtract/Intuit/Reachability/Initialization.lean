import Intuit.Reachability.Seed

/-! Initialization clears stale cells before seeding the recorded relation. -/

namespace Intuit.Reachability.Initialization

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit
open MinervaOrder.Intuitionistic.Finite.Reachability

def work (R : rows.Rows) : ℕ :=
  R.prefixes.val.length * R.prefixes.val.length + R.prefixes.val.length + R.entries.val.length

theorem run (R : rows.Rows) (valid : Intuit.Rows.Valid R) (table : Slice Bool)
    (cells : Std.Usize) (budget : error.Budget)
    (square : cells.val = R.prefixes.val.length * R.prefixes.val.length)
    (capacity : cells.val ≤ table.val.length) :
    ∃ pair, reachability.initialize R table cells budget = ok pair ∧
      Closure.Outcome R.prefixes.val.length table budget (work R)
        (stage (edges (Intuit.Rows.semantic R valid)) 0) pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    p.2.2.val ≤ cells.val ∧ p.2.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      Preserves table p.1 0 cells.val ∧
      ∀ i, i < p.2.2.val → p.1.val.getD i false = false
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => cells.val - p.2.2.val)
  · rintro ⟨current, remaining, cell⟩ ⟨hc, hb, preserved, cleared⟩
    dsimp at hc hb preserved cleared ⊢
    rw [reachability.initialize_loop.body]
    by_cases within : cell < cells
    · simp only [within, ite_true]
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨by simpa only [square] using preserved, spent.1, by dsimp [work]; scalar_tac⟩
      | Ok rest =>
        have bound : cell.val < current.val.length := by rw [preserved.1]; scalar_tac
        obtain ⟨next, hn, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
        have nextValue' : next.val = cell.val + 1 := by simpa using nextValue
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          slice_update current cell false bound, hn, spec_ok]
        change (next.val ≤ cells.val ∧ rest.remaining.val + next.val = budget.remaining.val ∧
          Preserves table (current.setAtNat cell.val false) 0 cells.val ∧
          ∀ i, i < next.val → (current.setAtNat cell.val false).val.getD i false = false) ∧
          cells.val - next.val < cells.val - cell.val
        refine ⟨⟨by scalar_tac, by scalar_tac,
          preserves_update false preserved (by omega) within bound, ?_⟩, by scalar_tac⟩
        intro i hi
        rw [updated_value current cell.val i false bound]
        split
        · rfl
        · exact cleared i (by omega)
    · have last : cell.val = cells.val := by scalar_tac
      simp only [within, ite_false]
      have space : R.prefixes.val.length * R.prefixes.val.length ≤ current.val.length := by
        rw [preserved.1, ← square]; exact capacity
      have contents : Closure.Content current R.prefixes.val.length (fun _ _ => false) := by
        intro a b
        apply cleared
        rw [last, square]
        have := a.isLt; have := b.isLt
        nlinarith
      obtain ⟨⟨result, updated⟩, runSeed, kept, checked⟩ := Seed.seed R valid current remaining space contents
      rw [runSeed]
      simp only [bind_tc_ok]
      refine ⟨preserves_trans (by simpa only [square] using preserved) kept, ?_⟩
      cases result with
      | Err e => exact ⟨checked.1, by dsimp [work]; omega⟩
      | Ok rest => exact ⟨by have cost := checked.1; dsimp [work]; omega, checked.2⟩
  · exact ⟨by simp, by simp, preserves_refl _ _ _, by simp⟩

end Intuit.Reachability.Initialization

/-- info: 'Intuit.Reachability.Initialization.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Initialization.run
