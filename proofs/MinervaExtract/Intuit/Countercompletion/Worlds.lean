import Intuit.Countercompletion.Atoms
import Intuit.Countercompletion.Recorded
import Intuit.Countercompletion.Closed

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result ControlFlow WP intuit Validation

def ClosedIf (C : completion.Completion) (world : ℕ) : Prop :=
  (Intuit.Rows.header C.observation.reachability.rows world).exhausted = true → Closed C world

def closedIfWork (C : completion.Completion) (world : ℕ) : ℕ :=
  if (Intuit.Rows.header C.observation.reachability.rows world).exhausted then closedWork C world else 0

def WorldAt (C : completion.Completion) (world : ℕ) : Prop :=
  AtomsAt C world ∧ Recorded C world ∧ ClosedIf C world

def worldWork (C : completion.Completion) (world : ℕ) : ℕ :=
  C.observation.atoms.val + (recordedWork C world + closedIfWork C world) + 1

def worldsWork (C : completion.Completion) : ℕ := prefixCost (worldWork C) C.embedding.val.length

private def closedIfTest (C : completion.Completion) (world : Std.Usize) (budget : error.Budget) :
    Result (core.result.Result error.Budget error.Error) := do
  let row ← Slice.index_usize C.observation.reachability.rows.prefixes world
  if row.exhausted then completion.Completion.check_closed C world budget else ok (.Ok budget)

private theorem closedIf_checked (C : completion.Completion) (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, closedIfTest C world budget = ok r ∧
      Outcome (ClosedIf C world.val) budget.remaining.val (closedIfWork C world.val) id r := by
  rw [closedIfTest, slice_index _ world ⟨0#usize, false⟩ (shape.observed_row world inside)]
  simp only [bind_tc_ok]
  change ∃ r, (if (Intuit.Rows.header C.observation.reachability.rows world.val).exhausted
    then completion.Completion.check_closed C world budget else ok (.Ok budget)) = ok r ∧ _
  cases exhausted : (Intuit.Rows.header C.observation.reachability.rows world.val).exhausted with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, budget, rfl, by simp only [closedIfWork, exhausted, Bool.false_eq_true, ite_false, Nat.add_zero],
      by simp only [ClosedIf, exhausted, Bool.false_eq_true, false_implies]⟩
  | true =>
    simpa only [closedIfWork, ClosedIf, exhausted, ite_true, true_implies] using
      check_closed C shape world inside budget

private def worldTest (C : completion.Completion) (world : Std.Usize) :=
  andThen (completion.Completion.check_atoms C world)
    (andThen (completion.Completion.check_recorded C world) (closedIfTest C world))

private theorem world_checked (C : completion.Completion) (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, worldTest C world budget = ok r ∧
      Outcome (WorldAt C world.val) budget.remaining.val
        (C.observation.atoms.val + (recordedWork C world.val + closedIfWork C world.val)) id r := by
  exact and_then _ _ _ _ _ _ (check_atoms C shape world inside)
    (fun remaining _ => and_then _ _ _ _ _ _ (check_recorded C shape world inside)
      (fun rest _ => closedIf_checked C shape world inside rest) remaining) budget

theorem check_worlds (C : completion.Completion) (shape : Shape C) (budget : error.Budget) :
    ∃ r, completion.Completion.check_worlds C budget = ok r ∧
      Outcome (∀ world, world < C.embedding.val.length → WorldAt C world)
        budget.remaining.val (worldsWork C) id r := by
  unfold completion.Completion.check_worlds completion.Completion.check_worlds_loop
  simpa only [worldsWork, show (0#usize).val = 0 from rfl, prefixCost, Nat.sub_zero,
    Nat.zero_le, true_implies, Slice.len_val] using
    scan_from 0#usize (Slice.len C.embedding) (Nat.zero_le _) (worldWork C) (WorldAt C)
      (fun world => charge (worldTest C world)) id
      (fun (remaining, world) => completion.Completion.check_worlds_loop.body
        C.observation.reachability.rows.prefixes C.observation.reachability.rows.entries
        C.observation.reachability.frame.worlds C.observation.reachability.frame.access
        C.observation.atoms C.observation.values C.candidate.reachability.rows.prefixes
        C.candidate.reachability.rows.entries C.candidate.reachability.frame.worlds
        C.candidate.reachability.frame.access C.candidate.atoms C.candidate.values
        C.embedding remaining world)
      (by
        intro remaining world
        simp only [completion.Completion.check_worlds_loop.body, charge, worldTest, andThen,
          closedIfTest, presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
          rows.Rows.impl.prefixes, bind_tc_ok]
        split
        · cases spent : error.Budget.spend remaining with
          | fail _ => simp
          | div => simp
          | ok result =>
            cases result with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                error.Error.Insts.CoreConvertFromRefusal.from]
            | Ok rest =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
              congr 1
              funext atoms
              cases atoms with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from]
              | Ok rest =>
                simp only [bind_tc_ok, bind_assoc]
                congr 1
                funext recorded
                cases recorded with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from]
                | Ok rest =>
                  simp only [bind_tc_ok, bind_assoc]
                  congr 1
                  funext row
                  cases row.exhausted with
                  | false => simp only [Bool.false_eq_true, ite_false, bind_tc_ok]
                  | true =>
                    simp only [ite_true]
                    congr 1
                    funext result
                    cases result <;>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        core.convert.FromSame.from]
        · rfl)
      (fun world _ inside remaining => charged _ _ _ (world_checked C shape world inside) remaining) budget

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.ClosedIf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.ClosedIf

/-- info: 'Intuit.Countercompletion.closedIfWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.closedIfWork

/-- info: 'Intuit.Countercompletion.WorldAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.WorldAt

/-- info: 'Intuit.Countercompletion.worldWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.worldWork

/-- info: 'Intuit.Countercompletion.worldsWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.worldsWork

/-- info: 'Intuit.Countercompletion.check_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_worlds
