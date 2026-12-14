import Intuit.Memory
import Mathlib.Data.Nat.GCD.Basic

/-! Exact work accounting for the captured Euclidean loop. `steps` counts only
its charged iterations; the value specification uses the existing `Nat.gcd`. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Gcd

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def steps (left right : Nat) : Nat :=
  if zero : right = 0 then 0 else 1 + steps right (left % right)
termination_by right
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero zero)

theorem steps_zero (left : Nat) : steps left 0 = 0 := by
  rw [steps]
  simp

theorem steps_succ (left right : Nat) (positive : 0 < right) :
    steps left right = 1 + steps right (left % right) := by
  rw [steps, dif_neg (Nat.ne_of_gt positive)]

def Outcome (left right : Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Std.Usize × error.Budget) error.Refusal) : Prop :=
  match result with
  | .Err refusal => refusal = Intuit.workRefusal ∧
      budget.remaining.val < steps left.val right.val
  | .Ok pair => pair.1.val = Nat.gcd left.val right.val ∧
      pair.2.remaining.val + steps left.val right.val = budget.remaining.val

theorem gcd (left right : Std.Usize) (budget : error.Budget) :
    ∃ result, symbolic.arithmetic.gcd left right budget = ok result ∧
      Outcome left right budget result := by
  let inv := fun state : Std.Usize × Std.Usize × error.Budget =>
    Nat.gcd state.1.val state.2.1.val = Nat.gcd left.val right.val ∧
      state.2.2.remaining.val + steps left.val right.val =
        budget.remaining.val + steps state.1.val state.2.1.val
  unfold symbolic.arithmetic.gcd symbolic.arithmetic.gcd_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => state.2.1.val)
  · rintro ⟨a, b, current⟩ ⟨same, account⟩
    dsimp at same account ⊢
    rw [symbolic.arithmetic.gcd_loop.body]
    by_cases zero : b = 0#usize
    · have bz : b.val = 0 := by scalar_tac
      simp only [bne_iff_ne, if_neg (not_ne_iff.mpr zero), spec_ok, Outcome]
      rw [bz, Nat.gcd_zero_right] at same
      rw [bz, steps_zero] at account
      exact ⟨same, by omega⟩
    · have positive : 0 < b.val := by scalar_tac
      simp only [bne_iff_ne, if_pos zero]
      obtain ⟨spent, spentRun, spentOutcome⟩ := Intuit.spend current
      rw [spentRun]
      simp only [bind_tc_ok]
      have count := steps_succ a.val b.val positive
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok, Outcome]
        exact ⟨spentOutcome.1, by omega⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        obtain ⟨remainder, remainderRun, remainderValue⟩ := spec_imp_exists
          (Std.Usize.rem_spec a (by omega : b.val ≠ 0))
        rw [remainderRun]
        simp only [bind_tc_ok, spec_ok]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [remainderValue, Nat.gcd_comm b.val, ← Nat.gcd_rec]
          simpa only [Nat.gcd_comm] using same
        · dsimp
          rw [remainderValue]
          omega
        · simpa only [remainderValue] using Nat.mod_lt a.val positive
  · simp [inv]

theorem success_iff (left right : Std.Usize) (budget : error.Budget) :
    (∃ pair, symbolic.arithmetic.gcd left right budget = ok (.Ok pair)) ↔
      steps left.val right.val ≤ budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := gcd left right budget
  cases result with
  | Err refusal =>
    simp only [Outcome] at outcome
    constructor
    · rintro ⟨pair, accepted⟩
      rw [run] at accepted
      cases accepted
    · intro enough
      omega
  | Ok pair =>
    simp only [Outcome] at outcome
    exact ⟨fun _ => by omega, fun _ => ⟨pair, run⟩⟩

theorem refusal_iff (left right : Std.Usize) (budget : error.Budget) (refusal : error.Refusal) :
    symbolic.arithmetic.gcd left right budget = ok (.Err refusal) ↔
      refusal = Intuit.workRefusal ∧ budget.remaining.val < steps left.val right.val := by
  obtain ⟨result, run, outcome⟩ := gcd left right budget
  cases result with
  | Err rejected =>
    simp only [Outcome] at outcome
    rw [run]
    constructor
    · intro equal
      cases equal
      exact outcome
    · rintro ⟨equal, _⟩
      rw [equal, outcome.1]
  | Ok pair =>
    simp only [Outcome] at outcome
    rw [run]
    constructor
    · intro equal
      cases equal
    · rintro ⟨_, short⟩
      omega

theorem success_value_budget (left right : Std.Usize) (budget : error.Budget)
    (pair : Std.Usize × error.Budget)
    (returned : symbolic.arithmetic.gcd left right budget = ok (.Ok pair)) :
    pair.1.val = Nat.gcd left.val right.val ∧
      pair.2.remaining.val + steps left.val right.val = budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := gcd left right budget
  rw [returned] at run
  cases run
  exact outcome

theorem zero_right_no_charge (left : Std.Usize) (budget : error.Budget) :
    symbolic.arithmetic.gcd left 0#usize budget = ok (.Ok (left, budget)) := by
  unfold symbolic.arithmetic.gcd symbolic.arithmetic.gcd_loop
  rw [loop]
  simp [symbolic.arithmetic.gcd_loop.body]

end Minerva.Verification.Intuit.SymbolicForcing.Gcd

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.steps_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.steps_zero

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.steps_succ' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.steps_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.gcd

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.success_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.refusal_iff

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.success_value_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.success_value_budget

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.zero_right_no_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.zero_right_no_charge


/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.steps' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.steps

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Gcd.Outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Gcd.Outcome
