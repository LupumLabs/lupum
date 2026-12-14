import ExactHistory.ReplayValidation

/-! Successful generated validation owns a legal selected execution word. -/

namespace ExactHistory.Replay

open Aeneas Aeneas.Std Result ControlFlow WP exact_history replay physical

def LegalStep (tables : Tables) (history : List Std.Usize) (event : Std.Usize) : Prop :=
  ∃ he : event.val < tables.events.val.length,
    event ∉ history ∧
    (∀ edge ∈ tables.prerequisites.val, edge.after = event → edge.before ∈ history) ∧
    SelectedBorn tables.outputs.val tables.inputs.val history tables.events.val[event.val]

def eventWork (tables : Tables) (position : ℕ) (event : Std.Usize) : ℕ :=
  if he : event.val < tables.events.val.length then
    position + prerequisiteWork tables.prerequisites.val position event +
      endpointsWork tables.outputs.val tables.inputs.val position tables.events.val[event.val]
  else 0

private def freshTest (word : Slice Std.Usize) (position event budget : Std.Usize) :
    Result (core.result.Result Std.Usize ReplayError) := do
  let result ← CheckedReplay.prior word position event budget
  match result with
  | .Err error => ok (.Err error)
  | .Ok (found, remaining) =>
      if found then ok (.Err (.Repeated position event)) else ok (.Ok remaining)

private theorem fresh_checked (word : Slice Std.Usize) (position event budget : Std.Usize)
    (bound : position.val ≤ word.val.length) :
    ∃ r, freshTest word position event budget = ok r ∧
      BudgetScan.Checked r (event ∉ word.val.take position.val) position.val budget.val := by
  obtain ⟨r, hr, hp⟩ := prior word position event budget bound
  rw [freshTest, hr]
  cases r with
  | Err error =>
      refine ⟨.Err error, rfl, ?_⟩
      simp only [PriorChecked] at hp
      rintro ⟨_, enough⟩
      omega
  | Ok pair =>
      rcases pair with ⟨found, remaining⟩
      cases found
      · exact ⟨.Ok remaining, rfl, by simpa [PriorChecked, BudgetScan.Checked] using hp⟩
      · refine ⟨.Err (.Repeated position event), rfl, ?_⟩
        rintro ⟨absent, _⟩
        exact absent (hp.1.mp rfl)

theorem step (tables : Tables) (valid : Physical.Valid tables) (word : Slice Std.Usize)
    (position budget : Std.Usize) (inside : position.val < word.val.length) :
    ∃ r, CheckedReplay.step tables.outputs tables.inputs tables.events tables.prerequisites word
        position budget = ok r ∧
      BudgetScan.Checked r (LegalStep tables (word.val.take position.val) word.val[position.val])
        (eventWork tables position.val word.val[position.val]) budget.val := by
  let event := word.val[position.val]
  by_cases he : event.val < tables.events.val.length
  · let rest := fun remaining => BudgetScan.chain
      (CheckedReplay.prerequisites tables.prerequisites word position event remaining)
      (CheckedReplay.endpoints tables.outputs tables.inputs word position tables.events.val[event.val])
    have selected := valid.2.2.1 _ (List.getElem_mem he)
    have after := fun remaining => BudgetScan.checked_bind _ _ _ _ _ _ _
      (prerequisites tables.prerequisites word position event remaining (Nat.le_of_lt inside))
      (fun budget => endpoints tables.outputs tables.inputs word position budget
        tables.events.val[event.val] selected (Nat.le_of_lt inside))
    obtain ⟨r, hr, hp⟩ := BudgetScan.checked_bind (freshTest word position event budget) rest _ _ _ _ _
      (fresh_checked word position event budget (Nat.le_of_lt inside)) after
    have program : CheckedReplay.step tables.outputs tables.inputs tables.events tables.prerequisites word
        position budget = BudgetScan.chain (freshTest word position event budget) rest := by
      have less : ¬event >= Slice.len tables.events := by simpa using Nat.not_le_of_lt he
      simp only [CheckedReplay.step, slice_index word position inside, bind_tc_ok, ← show event = word.val[position.val] from rfl,
        less, if_false, BudgetScan.chain, freshTest, bind_assoc]
      congr 1
      funext result
      cases result with
      | Err error => rfl
      | Ok pair =>
          rcases pair with ⟨found, remaining⟩
          cases found
          · change (do
              let result ← CheckedReplay.prerequisites tables.prerequisites word position event remaining
              let cf ← core.result.Result.Insts.CoreOpsTry.branch result
              match cf with
              | core.ops.control_flow.ControlFlow.Continue rest => do
                  let selection ← Slice.index_usize tables.events event
                  CheckedReplay.endpoints tables.outputs tables.inputs word position selection rest
              | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Std.Usize (core.convert.FromSame ReplayError) residual) =
                BudgetScan.chain (CheckedReplay.prerequisites tables.prerequisites word position event remaining)
                  (CheckedReplay.endpoints tables.outputs tables.inputs word position tables.events.val[event.val])
            rw [BudgetScan.chain]
            congr 1
            funext result
            cases result with
            | Err error => rfl
            | Ok remaining => simp only [slice_index tables.events event he, bind_tc_ok]; rfl
          · rfl
    refine ⟨r, program.trans hr, ?_⟩
    change BudgetScan.Checked r (LegalStep tables (word.val.take position.val) event)
      (eventWork tables position.val event) budget.val
    cases r <;> simpa [BudgetScan.Checked, LegalStep, eventWork, he, Nat.add_assoc] using hp
  · refine ⟨.Err (.Event position event), ?_, ?_⟩
    · have outside : event >= Slice.len tables.events := by simpa using Nat.le_of_not_gt he
      simp only [CheckedReplay.step, slice_index word position inside, bind_tc_ok, ← show event = word.val[position.val] from rfl,
        outside, if_pos]
    · change BudgetScan.Checked (.Err (ReplayError.Event position event))
        (LegalStep tables (word.val.take position.val) event) (eventWork tables position.val event) budget.val
      simp [BudgetScan.Checked, LegalStep, he]

def Legal (tables : Tables) (word : List Std.Usize) : Prop :=
  ∀ position, ∀ inside : position < word.length, LegalStep tables (word.take position) word[position]

def work (tables : Tables) (word : List Std.Usize) : ℕ :=
  BudgetScan.work (fun position => match word[position]? with
    | none => 0
    | some event => eventWork tables position event) word.length

theorem validate (tables : Tables) (valid : Physical.Valid tables) (word : Slice Std.Usize)
    (budget : Std.Usize) :
    ∃ r, CheckedReplay.validate tables.outputs tables.inputs tables.events tables.prerequisites word budget = ok r ∧
      BudgetScan.Checked r (Legal tables word.val) (work tables word.val) budget.val := by
  let P := fun position => ∀ inside : position < word.val.length,
    LegalStep tables (word.val.take position) word.val[position]
  let extra := fun position => match word.val[position]? with
    | none => 0
    | some event => eventWork tables position event
  let test := CheckedReplay.step tables.outputs tables.inputs tables.events tables.prerequisites word
  obtain ⟨r, hr, hp⟩ := BudgetScan.scan ReplayError.WorkBudget (Slice.len word) budget P extra test (by
    intro position remaining inside
    have bound : position.val < word.val.length := inside
    simpa only [P, extra, test, List.getElem?_eq_getElem bound, forall_prop_of_true bound] using
      step tables valid word position remaining bound)
  have bodies : (fun (rem, i) => CheckedReplay.validate_loop.body tables.outputs tables.inputs tables.events
      tables.prerequisites word rem i) =
      (fun (rem, i) => BudgetScan.body ReplayError.WorkBudget (Slice.len word) test rem i) := by
    funext ⟨rem, i⟩
    simp only [CheckedReplay.validate_loop.body, BudgetScan.body, test]
    split
    · split
      · rfl
      · congr 1
        funext remaining
        congr 1
        funext result
        cases result <;> rfl
    · rfl
  refine ⟨r, ?_, ?_⟩
  · simpa only [CheckedReplay.validate, CheckedReplay.validate_loop, bodies] using hr
  · cases r <;> simpa [BudgetScan.Checked, Legal, P, work, extra] using hp

theorem check (configuration : physical.Configuration) (valid : Physical.Valid configuration.tables)
    (word : Slice Std.Usize) (budget : Std.Usize) :
    ∃ r, CheckedReplay.check configuration word budget = ok r ∧
      match r with
      | .Err _ => ¬(Legal configuration.tables word.val ∧ work configuration.tables word.val ≤ budget.val)
      | .Ok (checked, remaining) => checked.word = word ∧ Legal configuration.tables word.val ∧
          work configuration.tables word.val + remaining.val = budget.val := by
  obtain ⟨r, hr, hp⟩ := validate configuration.tables valid word budget
  simp only [CheckedReplay.check, physical.Configuration.impl.tables, bind_tc_ok, hr]
  cases r with
  | Err error => exact ⟨.Err error, rfl, hp⟩
  | Ok remaining => exact ⟨.Ok (⟨word⟩, remaining), rfl, rfl, hp⟩

theorem check_iff (configuration : physical.Configuration) (valid : Physical.Valid configuration.tables)
    (word : Slice Std.Usize) (budget : Std.Usize) :
    (∃ checked remaining, CheckedReplay.check configuration word budget = ok (.Ok (checked, remaining))) ↔
      Legal configuration.tables word.val ∧ work configuration.tables word.val ≤ budget.val := by
  obtain ⟨r, hr, hp⟩ := check configuration valid word budget
  rw [hr]
  cases r with
  | Err error => simpa using hp
  | Ok pair =>
      obtain ⟨checked, remaining⟩ := pair
      constructor
      · intro _
        exact ⟨hp.2.1, by omega⟩
      · intro _
        exact ⟨checked, remaining, rfl⟩

end ExactHistory.Replay

/-- info: 'ExactHistory.Replay.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.step

/-- info: 'ExactHistory.Replay.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.validate

/-- info: 'ExactHistory.Replay.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.check

/-- info: 'ExactHistory.Replay.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.check_iff
