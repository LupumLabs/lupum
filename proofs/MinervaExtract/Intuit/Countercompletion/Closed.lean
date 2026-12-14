import Intuit.Countercompletion.Membership

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result ControlFlow WP intuit Validation

def ClosedAt (C : completion.Completion) (world slot : ℕ) : Prop :=
  ∀ target, C.candidate.reachability.rows.entries.val.getD slot none = some target →
    MappedMember C world target

def Closed (C : completion.Completion) (world : ℕ) : Prop :=
  ∀ slot, (Intuit.Rows.boundary C.candidate.reachability.rows (mapped C world)).val ≤ slot →
    slot < (Intuit.Rows.header C.candidate.reachability.rows (mapped C world)).«end».val → ClosedAt C world slot

def closedExtra (C : completion.Completion) (world slot : ℕ) : ℕ :=
  match C.candidate.reachability.rows.entries.val.getD slot none with
  | none => 0
  | some _ => Intuit.Rows.length C.observation.reachability.rows world

def closedWork (C : completion.Completion) (world : ℕ) : ℕ :=
  prefixCost (fun slot => closedExtra C world slot + 1)
      (Intuit.Rows.header C.candidate.reachability.rows (mapped C world)).«end».val -
    prefixCost (fun slot => closedExtra C world slot + 1)
      (Intuit.Rows.boundary C.candidate.reachability.rows (mapped C world)).val

private def closedTest (C : completion.Completion) (world slot : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let entry ← Slice.index_usize C.candidate.reachability.rows.entries slot
  match entry with
  | none => ok (.Ok budget)
  | some target => do
    let result ← completion.Completion.contains_mapped C world target budget
    ok (requireMatch (.ClosedStep world target) result)

private theorem closed_checked (C : completion.Completion) (shape : Shape C)
    (world slot : Std.Usize) (inside : world.val < C.embedding.val.length)
    (slotInside : slot.val < C.candidate.reachability.rows.entries.val.length)
    (budget : error.Budget) :
    ∃ r, closedTest C world slot budget = ok r ∧
      Outcome (ClosedAt C world.val slot.val) budget.remaining.val
        (closedExtra C world.val slot.val) id r := by
  rw [closedTest, slice_index _ slot none slotInside]
  simp only [bind_tc_ok]
  cases entry : C.candidate.reachability.rows.entries.val.getD slot.val none with
  | none =>
    refine ⟨_, rfl, budget, rfl, ?_, ?_⟩
    · simp only [closedExtra, entry, Nat.add_zero]
    · simp only [ClosedAt, entry, reduceCtorEq, false_implies, implies_true]
  | some target =>
    simp only
    obtain ⟨result, returned, outcome⟩ := contains_mapped C shape world target inside budget
    rw [returned]
    refine ⟨_, rfl, ?_⟩
    simpa only [ClosedAt, closedExtra, entry, Option.some.injEq, forall_eq'] using
      requireMatch_outcome _ _ _ (.ClosedStep world target) result outcome

theorem check_closed (C : completion.Completion) (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, completion.Completion.check_closed C world budget = ok r ∧
      Outcome (Closed C world.val) budget.remaining.val (closedWork C world.val) id r := by
  have rowInside := shape.candidate_row world inside
  have bounds := shape.candidate.rows.1 (mapped C world.val) rowInside
  simp only [completion.Completion.check_closed, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, bind_tc_ok]
  rw [slice_index C.embedding world 0#usize inside]
  simp only [bind_tc_ok]
  rw [Intuit.Rows.start _ _ (Nat.le_of_lt rowInside)]
  simp only [bind_tc_ok, completion.Completion.check_closed_loop]
  apply scan_from (Intuit.Rows.boundary C.candidate.reachability.rows (mapped C world.val))
    (Intuit.Rows.header C.candidate.reachability.rows (mapped C world.val)).«end» bounds.1
    (fun slot => closedExtra C world.val slot + 1) (ClosedAt C world.val)
    (fun slot => charge (closedTest C world slot)) id
  · intro remaining slot
    simp only [completion.Completion.check_closed_loop.body, rows.Rows.impl.prefixes, bind_tc_ok]
    rw [slice_index _ _ ⟨0#usize, false⟩ rowInside]
    simp only [bind_tc_ok, charge, closedTest]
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
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
            rows.Rows.impl.entries, bind_assoc]
          congr 1
          funext entry
          cases entry with
          | none => rfl
          | some target =>
            simp only [bind_assoc]
            congr 1
            funext result
            cases result with
            | Err _ => simp [requireMatch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
            | Ok pair =>
              rcases pair with ⟨found, rest⟩
              cases found <;> simp [requireMatch, core.convert.IntoFrom.into,
                error.Error.Insts.CoreConvertFromRejection.from]
    · rfl
  · intro slot _ before remaining
    exact charged _ _ _ (closed_checked C shape world slot inside (Nat.lt_of_lt_of_le before bounds.2)) remaining

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.ClosedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.ClosedAt

/-- info: 'Intuit.Countercompletion.Closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Closed

/-- info: 'Intuit.Countercompletion.closedExtra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.closedExtra

/-- info: 'Intuit.Countercompletion.closedWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.closedWork

/-- info: 'Intuit.Countercompletion.check_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_closed
