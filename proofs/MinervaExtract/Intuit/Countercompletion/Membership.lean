import Intuit.Countercompletion.Embedding

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def SearchOutcome (P : Prop) (initial cost : ℕ) :
    core.result.Result (Bool × error.Budget) error.Error → Prop
  | .Err e => e = workError ∧ initial < cost
  | .Ok (found, remaining) => remaining.remaining.val + cost = initial ∧ (found = true ↔ P)

def requireMatch (rejection : error.Rejection) :
    core.result.Result (Bool × error.Budget) error.Error → core.result.Result error.Budget error.Error
  | .Err e => .Err e
  | .Ok (found, remaining) => if found then .Ok remaining else .Err (.Rejected rejection)

theorem requireMatch_outcome (P : Prop) (initial cost : ℕ) (rejection : error.Rejection)
    (result : core.result.Result (Bool × error.Budget) error.Error)
    (outcome : SearchOutcome P initial cost result) :
    Validation.Outcome P initial cost id (requireMatch rejection result) := by
  cases result with
  | Err e => exact Or.inl outcome
  | Ok pair =>
    rcases pair with ⟨found, remaining⟩
    cases found with
    | false => exact Or.inr ⟨⟨_, rfl⟩, fun valid => Bool.false_ne_true (outcome.2.mpr valid)⟩
    | true => exact ⟨remaining, rfl, outcome.1, outcome.2.mp rfl⟩

private theorem search (first last : Std.Usize) (ordered : first.val ≤ last.val) (hit : ℕ → Bool)
    (body : error.Budget × Bool × Std.Usize → Result
      (ControlFlow (error.Budget × Bool × Std.Usize) (core.result.Result (Bool × error.Budget) error.Error)))
    (body_eq : ∀ budget found slot, first.val ≤ slot.val → slot.val ≤ last.val →
      body (budget, found, slot) = do
        if slot < last then do
          let result ← error.Budget.spend budget
          match result with
          | .Err e => ok (done (.Err (.Refused e)))
          | .Ok remaining => do
            let next ← slot + 1#usize
            ok (cont (remaining, found || hit slot.val, next))
        else ok (done (.Ok (found, budget))))
    (budget : error.Budget) :
    ∃ r, loop body (budget, false, first) = ok r ∧
      SearchOutcome (∃ slot, first.val ≤ slot ∧ slot < last.val ∧ hit slot = true)
        budget.remaining.val (last.val - first.val) r := by
  let inv := fun p : error.Budget × Bool × Std.Usize =>
    first.val ≤ p.2.2.val ∧ p.2.2.val ≤ last.val ∧
      p.1.remaining.val + p.2.2.val = budget.remaining.val + first.val ∧
      (p.2.1 = true ↔ ∃ slot, first.val ≤ slot ∧ slot < p.2.2.val ∧ hit slot = true)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => last.val - p.2.2.val)
  · rintro ⟨remaining, found, slot⟩ ⟨lower, upper, spent, meaning⟩
    dsimp at lower upper spent meaning ⊢
    rw [body_eq remaining found slot lower upper]
    by_cases inside : slot.val < last.val
    · have testBound : slot < last := inside
      simp only [testBound, ite_true]
      obtain ⟨result, returned, outcome⟩ := spend remaining
      rw [returned]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [spec_ok]
        exact ⟨by simpa [workError] using congrArg error.Error.Refused outcome.1, by omega⟩
      | Ok rest =>
        obtain ⟨next, advanced, position⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
        have position' : next.val = slot.val + 1 := by simpa using position
        rw [advanced]
        simp only [bind_tc_ok, spec_ok]
        dsimp only [inv]
        refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
        rw [Bool.or_eq_true, meaning]
        constructor
        · rintro (⟨i, begin, before, matched⟩ | matched)
          · exact ⟨i, begin, by omega, matched⟩
          · exact ⟨slot.val, lower, by omega, matched⟩
        · rintro ⟨i, begin, before, matched⟩
          by_cases earlier : i < slot.val
          · exact Or.inl ⟨i, begin, earlier, matched⟩
          · have atSlot : i = slot.val := by omega
            exact Or.inr (atSlot ▸ matched)
    · have testBound : ¬slot < last := inside
      have atEnd : slot.val = last.val := by omega
      simp only [testBound, ite_false, spec_ok]
      exact ⟨by omega, by simpa only [atEnd] using meaning⟩
  · refine ⟨le_rfl, ordered, rfl, ?_⟩
    dsimp
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    omega

private def stepHit (R : rows.Rows) (target : Std.Usize) (slot : ℕ) : Bool :=
  match R.entries.val.getD slot none with
  | none => false
  | some value => decide (value = target)

def StepMember (R : rows.Rows) (world : ℕ) (target : Std.Usize) : Prop :=
  ∃ slot, (Intuit.Rows.boundary R world).val ≤ slot ∧ slot < (Intuit.Rows.header R world).«end».val ∧
    R.entries.val.getD slot none = some target

private theorem stepHit_iff (R : rows.Rows) (target : Std.Usize) (slot : ℕ) :
    stepHit R target slot = true ↔ R.entries.val.getD slot none = some target := by
  cases entry : R.entries.val.getD slot none <;>
    simp only [stepHit, entry, Bool.false_eq_true, reduceCtorEq, decide_eq_true_eq, Option.some.injEq]

theorem contains_step (R : rows.Rows) (valid : Intuit.Rows.Valid R) (world target : Std.Usize)
    (inside : world.val < R.prefixes.val.length) (budget : error.Budget) :
    ∃ r, completion.contains_step R world target budget = ok r ∧
      SearchOutcome (StepMember R world.val target) budget.remaining.val (Intuit.Rows.length R world.val) r := by
  rw [completion.contains_step, Intuit.Rows.start R world (Nat.le_of_lt inside)]
  simp only [bind_tc_ok, completion.contains_step_loop]
  simpa only [StepMember, Intuit.Rows.length, stepHit_iff] using
    search (Intuit.Rows.boundary R world.val) (Intuit.Rows.header R world.val).«end»
      (valid.1 world.val inside).1 (stepHit R target) _
      (by
        intro remaining found slot _ _
        simp only [completion.contains_step_loop.body, rows.Rows.impl.prefixes, bind_tc_ok]
        rw [slice_index R.prefixes world ⟨0#usize, false⟩ inside]
        simp only [bind_tc_ok]
        split
        · rename_i within
          have bound : slot.val < R.entries.val.length :=
            Nat.lt_of_lt_of_le within (valid.1 world.val inside).2
          cases spent : error.Budget.spend remaining with
          | fail _ => simp
          | div => simp
          | ok result =>
            cases result with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                error.Error.Insts.CoreConvertFromRefusal.from]
            | Ok rest =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, rows.Rows.impl.entries]
              rw [slice_index R.entries slot none bound]
              cases entry : R.entries.val.getD slot.val none with
              | none => simp only [stepHit, entry, bind_tc_ok, Bool.or_false]
              | some value =>
                by_cases same : value = target <;>
                  simp only [stepHit, entry, same, ite_true, ite_false, bind_tc_ok,
                    decide_true, decide_false, Bool.or_true, Bool.or_false]
        · rfl)
      budget

private def mappedHit (C : completion.Completion) (target : Std.Usize) (slot : ℕ) : Bool :=
  match C.observation.reachability.rows.entries.val.getD slot none with
  | none => false
  | some known => decide (C.embedding.val.getD known.val 0#usize = target)

def MappedMember (C : completion.Completion) (world : ℕ) (target : Std.Usize) : Prop :=
  ∃ slot, (Intuit.Rows.boundary C.observation.reachability.rows world).val ≤ slot ∧
    slot < (Intuit.Rows.header C.observation.reachability.rows world).«end».val ∧
    ∃ known, C.observation.reachability.rows.entries.val.getD slot none = some known ∧
      C.embedding.val.getD known.val 0#usize = target

private theorem mappedHit_iff (C : completion.Completion) (target : Std.Usize) (slot : ℕ) :
    mappedHit C target slot = true ↔
      ∃ known, C.observation.reachability.rows.entries.val.getD slot none = some known ∧
        C.embedding.val.getD known.val 0#usize = target := by
  cases entry : C.observation.reachability.rows.entries.val.getD slot none <;>
    simp only [mappedHit, entry, Bool.false_eq_true, reduceCtorEq, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left', false_and, exists_false]

theorem contains_mapped (C : completion.Completion) (shape : Shape C) (world target : Std.Usize)
    (inside : world.val < C.embedding.val.length) (budget : error.Budget) :
    ∃ r, completion.Completion.contains_mapped C world target budget = ok r ∧
      SearchOutcome (MappedMember C world.val target) budget.remaining.val
        (Intuit.Rows.length C.observation.reachability.rows world.val) r := by
  let R := C.observation.reachability.rows
  have rowInside := shape.observed_row world inside
  have valid := shape.observation.rows
  simp only [completion.Completion.contains_mapped, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, bind_tc_ok]
  rw [Intuit.Rows.start _ world (Nat.le_of_lt rowInside)]
  simp only [bind_tc_ok, completion.Completion.contains_mapped_loop]
  simpa only [MappedMember, Intuit.Rows.length, mappedHit_iff] using
    search (Intuit.Rows.boundary R world.val) (Intuit.Rows.header R world.val).«end»
      (valid.1 world.val rowInside).1 (mappedHit C target)
      (fun (remaining, found, slot) => completion.Completion.contains_mapped_loop.body C.embedding
        world target R.prefixes R.entries remaining found slot)
      (by
        intro remaining found slot _ _
        simp only [completion.Completion.contains_mapped_loop.body, rows.Rows.impl.prefixes, bind_tc_ok]
        rw [slice_index R.prefixes world ⟨0#usize, false⟩ rowInside]
        simp only [bind_tc_ok]
        split
        · rename_i within
          have bound : slot.val < R.entries.val.length :=
            Nat.lt_of_lt_of_le within (valid.1 world.val rowInside).2
          cases spent : error.Budget.spend remaining with
          | fail _ => simp
          | div => simp
          | ok result =>
            cases result with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                error.Error.Insts.CoreConvertFromRefusal.from]
            | Ok rest =>
              simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, rows.Rows.impl.entries]
              rw [slice_index R.entries slot none bound]
              cases entry : R.entries.val.getD slot.val none with
              | none =>
                dsimp only [R] at entry
                simp only [mappedHit, entry, bind_tc_ok, Bool.or_false]
              | some known =>
                have knownInside : known.val < C.embedding.val.length := by
                  rw [shape.row_size]
                  exact valid.2.2 slot.val bound known entry
                simp only [bind_tc_ok]
                rw [slice_index C.embedding known 0#usize knownInside]
                dsimp only [R] at entry
                by_cases same : C.embedding.val.getD known.val 0#usize = target <;>
                  simp only [mappedHit, entry, same, ite_true, ite_false, bind_tc_ok,
                    decide_true, decide_false, Bool.or_true, Bool.or_false]
        · rfl)
      budget

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.SearchOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Countercompletion.SearchOutcome

/-- info: 'Intuit.Countercompletion.requireMatch' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Countercompletion.requireMatch

/-- info: 'Intuit.Countercompletion.requireMatch_outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Countercompletion.requireMatch_outcome

/-- info: 'Intuit.Countercompletion.StepMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.StepMember

/-- info: 'Intuit.Countercompletion.contains_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.contains_step

/-- info: 'Intuit.Countercompletion.MappedMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.MappedMember

/-- info: 'Intuit.Countercompletion.contains_mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.contains_mapped
