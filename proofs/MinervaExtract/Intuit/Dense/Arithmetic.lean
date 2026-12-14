import Intuit.Memory

/-! Return contracts for the generated machine arithmetic and owned budget. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit intuit.error

abbrev Refusal := intuit.error.Refusal

theorem coordinates (atoms implications pending : Std.Usize) :
    ∃ r, dense.coordinates atoms implications pending = ok r ∧
      match r with
      | .Err e => e = .Overflow ∧
          (Usize.max < atoms.val + implications.val ∨ Usize.max < pending.val * implications.val)
      | .Ok pair => pair.1.val = atoms.val + implications.val ∧
          pair.2.val = pending.val * implications.val := by
  rw [dense.coordinates]
  have addition := Std.Usize.checked_add_bv_spec atoms implications
  cases addRun : Std.Usize.checked_add atoms implications with
  | none =>
    simp only [addRun] at addition
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, rfl, Or.inl (by scalar_tac)⟩
  | some signature =>
    simp only [addRun] at addition
    simp only [lift, bind_tc_ok]
    have multiplication := Std.Usize.checked_mul_bv_spec pending implications
    cases mulRun : Std.Usize.checked_mul pending implications with
    | none =>
      simp only [mulRun] at multiplication
      exact ⟨_, rfl, rfl, Or.inr (by scalar_tac)⟩
    | some assignment =>
      simp only [mulRun] at multiplication
      exact ⟨_, rfl, addition.2.1, multiplication.2.1⟩

def PowerOutcome (bits cells : Std.Usize) (budget : Budget)
    (result : core.result.Result (Std.Usize × Budget) Refusal) : Prop :=
  match result with
  | .Err e =>
      (e = .Budget .Work ∧ budget.remaining.val < bits.val) ∨
      (e = .Overflow ∧ Usize.max < 2 ^ bits.val) ∨
      (e = .Budget .Cells ∧ cells.val < 2 ^ bits.val)
  | .Ok pair => pair.1.val = 2 ^ bits.val ∧ pair.1.val ≤ cells.val ∧
      pair.2.remaining.val + bits.val = budget.remaining.val

theorem power_loop (bits cells : Std.Usize) (budget : Budget) (one : 1 ≤ cells.val) :
    ∃ result, dense.power_loop bits cells budget 1#usize 0#usize = ok result ∧
      PowerOutcome bits cells budget result := by
  let inv := fun state : Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ bits.val ∧ state.2.1.val = 2 ^ state.2.2.val ∧
      state.2.1.val ≤ cells.val ∧ state.1.remaining.val + state.2.2.val = budget.remaining.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => bits.val - state.2.2.val)
  · rintro ⟨current, rows, bit⟩ ⟨bounded, exactRows, rowBound, exactWork⟩
    dsimp at bounded exactRows rowBound exactWork ⊢
    rw [dense.power_loop.body]
    by_cases more : bit < bits
    · simp only [more, ite_true]
      obtain ⟨spent, spentRun, spentOutcome⟩ := spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact Or.inl ⟨spentOutcome.1, by scalar_tac⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have multiplication := Std.Usize.checked_mul_bv_spec rows 2#usize
        have nextBound : 2 ^ (bit.val + 1) ≤ 2 ^ bits.val := by
          apply Nat.pow_le_pow_right (by omega : 0 < 2)
          scalar_tac
        have stepRows : rows.val * 2 = 2 ^ (bit.val + 1) := by
          rw [exactRows, Nat.pow_succ]
        cases mulRun : Std.Usize.checked_mul rows 2#usize with
        | none =>
          simp only [mulRun] at multiplication
          simp only [lift, bind_tc_ok, spec_ok]
          apply Or.inr
          apply Or.inl
          refine ⟨rfl, ?_⟩
          have overflow : Usize.max < rows.val * 2 := by scalar_tac
          omega
        | some nextRows =>
          simp only [mulRun] at multiplication
          simp only [lift, bind_tc_ok, bound]
          have nextExact : nextRows.val = 2 ^ (bit.val + 1) := by
            have value : nextRows.val = rows.val * 2 := by simpa using multiplication.2.1
            omega
          by_cases excessive : nextRows > cells
          · simp only [excessive, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, spec_ok]
            exact Or.inr (Or.inr ⟨rfl, by scalar_tac⟩)
          · simp only [excessive, ite_false, bind_tc_ok]
            obtain ⟨nextBit, nextRun, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := bit) (y := 1#usize) (by scalar_tac))
            have nextIndex : nextBit.val = bit.val + 1 := by simpa using nextValue
            rw [nextRun]
            simp only [bind_tc_ok, spec_ok]
            change (nextBit.val ≤ bits.val ∧ nextRows.val = 2 ^ nextBit.val ∧
              nextRows.val ≤ cells.val ∧ remaining.remaining.val + nextBit.val = budget.remaining.val) ∧
              bits.val - nextBit.val < bits.val - bit.val
            rw [nextIndex]
            exact ⟨⟨by scalar_tac, nextExact, le_of_not_gt excessive, by omega⟩, by scalar_tac⟩
    · have last : bit.val = bits.val := by scalar_tac
      simp only [more, ite_false, spec_ok, PowerOutcome]
      exact ⟨last ▸ exactRows, rowBound, last ▸ exactWork⟩
  · simp [inv, one]

theorem power (bits cells : Std.Usize) (budget : Budget) :
    ∃ result, dense.power bits cells budget = ok result ∧
      PowerOutcome bits cells budget result := by
  rw [dense.power, bound]
  by_cases insufficient : 1#usize > cells
  · simp only [insufficient, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    refine ⟨_, rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
    have positive : 0 < 2 ^ bits.val := Nat.pow_pos (by omega)
    scalar_tac
  · simp only [insufficient, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact power_loop bits cells budget (by scalar_tac)

theorem coordinates_accept_iff (atoms implications pending : Std.Usize) :
    (∃ pair, dense.coordinates atoms implications pending = ok (.Ok pair)) ↔
      atoms.val + implications.val ≤ Usize.max ∧ pending.val * implications.val ≤ Usize.max := by
  obtain ⟨result, run, outcome⟩ := coordinates atoms implications pending
  rw [run]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro fits
      rcases outcome.2 with overflow | overflow <;> omega
  | Ok pair =>
    constructor
    · intro _
      have := pair.1.hBounds
      have := pair.2.hBounds
      scalar_tac
    · intro _; exact ⟨pair, rfl⟩

theorem power_accept_iff (bits cells : Std.Usize) (budget : Budget) :
    (∃ pair, dense.power bits cells budget = ok (.Ok pair)) ↔
      2 ^ bits.val ≤ cells.val ∧ bits.val ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := power bits cells budget
  rw [run]
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro fits
      rcases outcome with work | overflow | cells
      · omega
      · have := cells.hBounds; scalar_tac
      · omega
  | Ok pair =>
    constructor
    · intro _
      dsimp [PowerOutcome] at outcome
      exact ⟨by omega, by omega⟩
    · intro _; exact ⟨pair, rfl⟩

end Intuit.Dense


/-- info: 'Intuit.Dense.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.coordinates

/-- info: 'Intuit.Dense.power_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_loop

/-- info: 'Intuit.Dense.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power

/-- info: 'Intuit.Dense.coordinates_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.coordinates_accept_iff

/-- info: 'Intuit.Dense.power_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_accept_iff
