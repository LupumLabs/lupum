import Intuit.Countercompletion.Semantic

namespace Intuit.Countercompletion

open Aeneas Aeneas.Std Result intuit Validation

def WithinLimits (P : presentation.Presentation) (limits : error.Limits) : Prop :=
  P.reachability.frame.worlds.val ≤ limits.worlds.val ∧ P.atoms.val ≤ limits.atoms.val ∧
    P.reachability.frame.access.val.length ≤ limits.cells.val ∧
    P.values.val.length ≤ limits.cells.val ∧ P.reachability.rows.entries.val.length ≤ limits.cells.val

theorem check_limits (P : presentation.Presentation) (limits : error.Limits) :
    ∃ r, completion.check_limits P limits = ok r ∧ (r = .Ok () ↔ WithinLimits P limits) := by
  simp only [completion.check_limits, presentation.Presentation.model, reachability.Reachability.impl.frame,
    model.Model.impl.frame, frame.Frame.impl.worlds, model.Model.impl.atoms, frame.Frame.accessibility,
    model.Model.valuation, presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
    rows.Rows.impl.entries, error.bound, bind_tc_ok]
  by_cases worlds : P.reachability.frame.worlds > limits.worlds
  · simp only [worlds, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      error.Error.Insts.CoreConvertFromRefusal.from]
    exact ⟨_, rfl, iff_of_false (by intro h; cases h) (fun bounded => (Nat.not_le_of_gt worlds) bounded.1)⟩
  · simp only [worlds, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    by_cases atoms : P.atoms > limits.atoms
    · simp only [atoms, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        error.Error.Insts.CoreConvertFromRefusal.from]
      exact ⟨_, rfl, iff_of_false (by intro h; cases h) (fun bounded => (Nat.not_le_of_gt atoms) bounded.2.1)⟩
    · simp only [atoms, ite_false, bind_tc_ok]
      by_cases access : Slice.len P.reachability.frame.access > limits.cells
      · simp only [access, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          error.Error.Insts.CoreConvertFromRefusal.from]
        exact ⟨_, rfl, iff_of_false (by intro h; cases h) (fun bounded => (Nat.not_le_of_gt access) bounded.2.2.1)⟩
      · simp only [access, ite_false, bind_tc_ok]
        by_cases values : Slice.len P.values > limits.cells
        · simp only [values, ite_true, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            error.Error.Insts.CoreConvertFromRefusal.from]
          exact ⟨_, rfl, iff_of_false (by intro h; cases h) (fun bounded => (Nat.not_le_of_gt values) bounded.2.2.2.1)⟩
        · simp only [values, ite_false, bind_tc_ok]
          by_cases entries : Slice.len P.reachability.rows.entries > limits.cells
          · simp only [entries, ite_true, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              error.Error.Insts.CoreConvertFromRefusal.from]
            exact ⟨_, rfl, iff_of_false (by intro h; cases h) (fun bounded => (Nat.not_le_of_gt entries) bounded.2.2.2.2)⟩
          · simp only [entries, ite_false, bind_tc_ok]
            exact ⟨_, rfl, ⟨fun _ => ⟨Nat.le_of_not_gt worlds, Nat.le_of_not_gt atoms,
              Nat.le_of_not_gt access, Nat.le_of_not_gt values, Nat.le_of_not_gt entries⟩, fun _ => rfl⟩⟩

def work (C : completion.Completion) : ℕ := embeddingWork C.embedding.val.length + worldsWork C

def Ready (C : completion.Completion) (limits : error.Limits) : Prop :=
  WithinLimits C.observation limits ∧ WithinLimits C.candidate limits ∧
    Valid C ∧ work C ≤ limits.work.val

private def checks (C : completion.Completion) :=
  andThen (completion.Completion.check_embedding C) (completion.Completion.check_worlds C)

private theorem checked (C : completion.Completion)
    (observation : Presentation.Valid C.observation) (candidate : Presentation.Valid C.candidate)
    (vocabulary : C.observation.atoms = C.candidate.atoms)
    (size : C.embedding.val.length = C.observation.reachability.frame.worlds.val) (budget : error.Budget) :
    ∃ r, checks C budget = ok r ∧ Outcome (Valid C) budget.remaining.val (work C) id r := by
  simpa only [checks, work, ← valid_iff_checks C observation candidate vocabulary size] using
    and_then _ _ _ _ _ _ (check_embedding C)
      (fun remaining embedding => check_worlds C
        (shape_of_embedding C observation candidate vocabulary size embedding) remaining) budget

theorem construct (observation candidate : presentation.Presentation) (embedding : Slice Std.Usize)
    (observed : Presentation.Valid observation) (proposed : Presentation.Valid candidate)
    (limits : error.Limits) :
    ∃ r, completion.Completion.new observation candidate embedding limits = ok r ∧
      match r with
      | .Err _ => ¬Ready ⟨observation, candidate, embedding⟩ limits
      | .Ok C => C = ⟨observation, candidate, embedding⟩ ∧ Ready C limits := by
  let C : completion.Completion := ⟨observation, candidate, embedding⟩
  obtain ⟨observedResult, observedRun, observedOutcome⟩ := check_limits observation limits
  rw [completion.Completion.new, observedRun]
  simp only [bind_tc_ok]
  cases observedResult with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    refine ⟨_, rfl, fun ready => ?_⟩
    have impossible := observedOutcome.mpr ready.1
    cases impossible
  | Ok value =>
    cases value
    have observedLimits := observedOutcome.mp rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨candidateResult, candidateRun, candidateOutcome⟩ := check_limits candidate limits
    rw [candidateRun]
    simp only [bind_tc_ok]
    cases candidateResult with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      refine ⟨_, rfl, fun ready => ?_⟩
      have impossible := candidateOutcome.mpr ready.2.1
      cases impossible
    | Ok value =>
      cases value
      have candidateLimits := candidateOutcome.mp rfl
      simp only [bind_tc_ok, presentation.Presentation.model, reachability.Reachability.impl.frame,
        model.Model.impl.frame, model.Model.impl.atoms, frame.Frame.impl.worlds]
      by_cases vocabulary : observation.atoms = candidate.atoms
      · simp only [vocabulary, bne_self_eq_false, Bool.false_eq_true, ite_false]
        by_cases size : Slice.len embedding = observation.reachability.frame.worlds
        · simp only [size, bne_self_eq_false, Bool.false_eq_true, ite_false]
          have shapeSize : embedding.val.length = observation.reachability.frame.worlds.val :=
            congrArg UScalar.val size
          obtain ⟨result, returned, outcome⟩ := checked C observed proposed vocabulary shapeSize ⟨limits.work⟩
          have finishEq :
              (do
                let first ← completion.Completion.check_embedding C ⟨limits.work⟩
                match first with
                | .Err e => ok (.Err e)
                | .Ok remaining => do
                  let second ← completion.Completion.check_worlds C remaining
                  match second with
                  | .Err e => ok (.Err e)
                  | .Ok _ => ok (.Ok C) : Result (core.result.Result completion.Completion error.Error)) =
              (do
                let result ← checks C ⟨limits.work⟩
                ok (match result with | .Err e => .Err e | .Ok _ => .Ok C)) := by
            simp only [checks, andThen, bind_assoc]
            congr 1
            funext result
            cases result <;> simp only [bind_tc_ok]
            congr 1
            funext second
            cases second <;> rfl
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          refine ⟨match result with | .Err e => .Err e | .Ok _ => .Ok C, ?_, ?_⟩
          · calc
              _ = (do
                let first ← completion.Completion.check_embedding C ⟨limits.work⟩
                match first with
                | .Err e => ok (.Err e)
                | .Ok remaining => do
                  let second ← completion.Completion.check_worlds C remaining
                  match second with
                  | .Err e => ok (.Err e)
                  | .Ok _ => ok (.Ok C) : Result (core.result.Result completion.Completion error.Error)) := by
                    congr 1
                    funext first
                    cases first <;> simp only [bind_tc_ok]
                    congr 1
                    funext second
                    cases second <;> rfl
              _ = _ := by
                rw [finishEq]
                simp only [returned, bind_tc_ok]
                cases result <;> rfl
          · cases result with
            | Err e =>
              intro ready
              rcases outcome with ⟨_, short⟩ | ⟨_, invalid⟩
              · exact Nat.not_le_of_gt short ready.2.2.2
              · exact invalid ready.2.2.1
            | Ok remaining =>
              obtain ⟨rest, same, used, valid⟩ := outcome
              change rest.remaining.val + work C = limits.work.val at used
              exact ⟨rfl, observedLimits, candidateLimits, valid, by omega⟩
        · have different : (Slice.len embedding != observation.reachability.frame.worlds) = true := by
            simpa only [bne_iff_ne] using size
          simp only [different, ite_true, core.convert.IntoFrom.into,
            error.Error.Insts.CoreConvertFromRejection.from, bind_tc_ok]
          refine ⟨_, rfl, fun ready => ?_⟩
          exact size (UScalar.eq_of_val_eq ready.2.2.1.size)
      · have different : (observation.atoms != candidate.atoms) = true := by
          simpa only [bne_iff_ne] using vocabulary
        simp only [different, ite_true, core.convert.IntoFrom.into,
          error.Error.Insts.CoreConvertFromRejection.from, bind_tc_ok]
        exact ⟨_, rfl, fun ready => vocabulary ready.2.2.1.vocabulary⟩

theorem new_eq_ok_iff (observation candidate : presentation.Presentation) (embedding : Slice Std.Usize)
    (observed : Presentation.Valid observation) (proposed : Presentation.Valid candidate)
    (limits : error.Limits) (C : completion.Completion) :
    completion.Completion.new observation candidate embedding limits = ok (.Ok C) ↔
      C = ⟨observation, candidate, embedding⟩ ∧ Ready C limits := by
  obtain ⟨result, returned, outcome⟩ := construct observation candidate embedding observed proposed limits
  rw [returned]
  cases result with
  | Err e =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨rfl, ready⟩
      exact False.elim (outcome ready)
  | Ok current =>
    constructor
    · intro equal
      have same := core.result.Result.Ok.inj (Result.ok.inj equal)
      exact same ▸ outcome
    · rintro ⟨same, _⟩
      rw [outcome.1, same]

theorem valid_of_new (observation candidate : presentation.Presentation) (embedding : Slice Std.Usize)
    (observed : Presentation.Valid observation) (proposed : Presentation.Valid candidate)
    (limits : error.Limits) (C : completion.Completion)
    (constructed : completion.Completion.new observation candidate embedding limits = ok (.Ok C)) :
    Valid C :=
  ((new_eq_ok_iff observation candidate embedding observed proposed limits C).mp constructed).2.2.2.1

end Intuit.Countercompletion

/-- info: 'Intuit.Countercompletion.WithinLimits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.WithinLimits

/-- info: 'Intuit.Countercompletion.check_limits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.check_limits

/-- info: 'Intuit.Countercompletion.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.work

/-- info: 'Intuit.Countercompletion.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.Ready

/-- info: 'Intuit.Countercompletion.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.construct

/-- info: 'Intuit.Countercompletion.new_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.new_eq_ok_iff

/-- info: 'Intuit.Countercompletion.valid_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Countercompletion.valid_of_new
