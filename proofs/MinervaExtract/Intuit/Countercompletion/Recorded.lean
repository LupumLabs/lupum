import Intuit.Countercompletion.Membership

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result ControlFlow WP intuit Validation

def RecordedAt (C : completion.Completion) (world slot : ℕ) : Prop :=
  ∀ target, C.observation.reachability.rows.entries.val.getD slot none = some target →
    StepMember C.candidate.reachability.rows (mapped C world) (C.embedding.val.getD target.val 0#usize)

def Recorded (C : completion.Completion) (world : ℕ) : Prop :=
  ∀ slot, (Intuit.Rows.boundary C.observation.reachability.rows world).val ≤ slot →
    slot < (Intuit.Rows.header C.observation.reachability.rows world).«end».val → RecordedAt C world slot

def recordedExtra (C : completion.Completion) (world slot : ℕ) : ℕ :=
  match C.observation.reachability.rows.entries.val.getD slot none with
  | none => 0
  | some _ => Intuit.Rows.length C.candidate.reachability.rows (mapped C world)

def recordedWork (C : completion.Completion) (world : ℕ) : ℕ :=
  prefixCost (fun slot => recordedExtra C world slot + 1)
      (Intuit.Rows.header C.observation.reachability.rows world).«end».val -
    prefixCost (fun slot => recordedExtra C world slot + 1)
      (Intuit.Rows.boundary C.observation.reachability.rows world).val

private def recordedTest (C : completion.Completion) (world slot : Std.Usize)
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let entry ← Slice.index_usize C.observation.reachability.rows.entries slot
  match entry with
  | none => ok (.Ok budget)
  | some target => do
    let source ← Slice.index_usize C.embedding world
    let image ← Slice.index_usize C.embedding target
    let result ← completion.contains_step C.candidate.reachability.rows source image budget
    ok (requireMatch (.MissingStep world target) result)

private theorem recorded_checked (C : completion.Completion) (shape : Shape C)
    (world slot : Std.Usize) (inside : world.val < C.embedding.val.length)
    (slotInside : slot.val < C.observation.reachability.rows.entries.val.length)
    (budget : error.Budget) :
    ∃ r, recordedTest C world slot budget = ok r ∧
      Outcome (RecordedAt C world.val slot.val) budget.remaining.val
        (recordedExtra C world.val slot.val) id r := by
  rw [recordedTest, slice_index _ slot none slotInside]
  simp only [bind_tc_ok]
  cases entry : C.observation.reachability.rows.entries.val.getD slot.val none with
  | none =>
    refine ⟨_, rfl, budget, rfl, ?_, ?_⟩
    · simp only [recordedExtra, entry, Nat.add_zero]
    · simp only [RecordedAt, entry, reduceCtorEq, false_implies, implies_true]
  | some target =>
    have targetInside : target.val < C.embedding.val.length := by
      rw [shape.row_size]
      exact shape.observation.rows.2.2 slot.val slotInside target entry
    rw [slice_index C.embedding world 0#usize inside]
    simp only [bind_tc_ok]
    rw [slice_index C.embedding target 0#usize targetInside]
    simp only [bind_tc_ok]
    obtain ⟨result, returned, outcome⟩ := contains_step C.candidate.reachability.rows shape.candidate.rows
      (C.embedding.val.getD world.val 0#usize) (C.embedding.val.getD target.val 0#usize)
      (shape.candidate_row world inside) budget
    rw [returned]
    refine ⟨_, rfl, ?_⟩
    simpa only [RecordedAt, recordedExtra, entry, Option.some.injEq, forall_eq'] using
      requireMatch_outcome _ _ _ (.MissingStep world target) result outcome

theorem check_recorded (C : completion.Completion) (shape : Shape C)
    (world : Std.Usize) (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, completion.Completion.check_recorded C world budget = ok r ∧
      Outcome (Recorded C world.val) budget.remaining.val (recordedWork C world.val) id r := by
  have rowInside := shape.observed_row world inside
  have bounds := shape.observation.rows.1 world.val rowInside
  simp only [completion.Completion.check_recorded, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, bind_tc_ok]
  rw [Intuit.Rows.start _ world (Nat.le_of_lt rowInside)]
  simp only [bind_tc_ok, completion.Completion.check_recorded_loop]
  apply scan_from (Intuit.Rows.boundary C.observation.reachability.rows world.val)
    (Intuit.Rows.header C.observation.reachability.rows world.val).«end» bounds.1
    (fun slot => recordedExtra C world.val slot + 1) (RecordedAt C world.val)
    (fun slot => charge (recordedTest C world slot)) id
  · intro remaining slot
    simp only [completion.Completion.check_recorded_loop.body, rows.Rows.impl.prefixes, bind_tc_ok]
    rw [slice_index _ world ⟨0#usize, false⟩ rowInside]
    simp only [bind_tc_ok, charge, recordedTest]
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
            funext source
            congr 1
            funext image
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
    exact charged _ _ _ (recorded_checked C shape world slot inside (Nat.lt_of_lt_of_le before bounds.2)) remaining

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.RecordedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.RecordedAt

/-- info: 'Intuit.Countercompletion.Recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Recorded

/-- info: 'Intuit.Countercompletion.recordedExtra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.recordedExtra

/-- info: 'Intuit.Countercompletion.recordedWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.recordedWork

/-- info: 'Intuit.Countercompletion.check_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_recorded
