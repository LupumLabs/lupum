import Intuit.Rup.Evidence
import Intuit.Rup.Scan
import Intuit.Rup.Assign

/-! Ordered unit propagation excludes models without publishing an unchecked clause. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit MinervaOrder.Intuitionistic.Finite

def ReplayFailure : rup.RupError → Prop
  | .Rejected _ => True
  | .Refused refusal => refusal = workRefusal
  | .Storage .. => False

def PropagationOutcome (proof : rup.RupProof) (step start : ℕ) (base : CNF.Rup.Partial)
    (before : Assignments) (work : ℕ) (after : Assignments) (trail : Slice Std.Usize) :
    core.result.Result rup.replay.State rup.RupError → Prop
  | .Err error => ReplayFailure error ∧
      match error with
      | .Rejected _ => CNF.Rup.propagate (database proof step) (assignment proof.encoding.«variables».val before)
          (hintSegment proof start (header proof step).hint_end.val) = false
      | .Refused _ => work < propagationWork proof start (header proof step).hint_end.val
      | .Storage .. => False
  | .Ok state => state.budget.remaining.val ≤ work ∧
      Trail proof.encoding.«variables».val base state.used.val after trail ∧
      (¬∃ values, CNF.Rup.Compatible (assignment proof.encoding.«variables».val before) values ∧
        ModelsThrough proof step values) ∧
      CNF.Rup.propagate (database proof step) (assignment proof.encoding.«variables».val before)
        (hintSegment proof start (header proof step).hint_end.val) = true ∧
      work ≤ state.budget.remaining.val + propagationWork proof start (header proof step).hint_end.val

abbrev propagationBody (proof : rup.RupProof) (step : Std.Usize) (stop : Std.Usize) :=
  rup.replay.addition_loop.body proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints proof.admission_work step stop

abbrev propagation (proof : rup.RupProof) (step : Std.Usize) (storage : Assignments)
    (trail : Slice Std.Usize) (stop : Std.Usize) (state : rup.replay.State) (start : Std.Usize) :=
  rup.replay.addition_loop proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints proof.admission_work step storage trail stop state start

theorem propagation_run (proof : rup.RupProof) (step start : Std.Usize) (base : CNF.Rup.Partial)
    (initial : rup.replay.State) (storage : Assignments) (trail : Slice Std.Usize)
    (shape : ReplayShape proof) (stepBound : step.val < proof.steps.val.length)
    (lower : (hintStart proof step.val).val ≤ start.val)
    (upper : start.val ≤ (header proof step.val).hint_end.val)
    (valid : Trail proof.encoding.«variables».val base initial.used.val storage trail) :
    ∃ result afterStorage afterTrail,
      propagation proof step storage trail (header proof step.val).hint_end initial start =
        ok (result, afterStorage, afterTrail) ∧
      Frame none storage afterStorage proof.encoding.«variables».val ∧
      Frame 0#usize trail afterTrail proof.encoding.«variables».val ∧
      PropagationOutcome proof step.val start.val base storage initial.budget.remaining.val afterStorage afterTrail result := by
  unfold propagation rup.replay.addition_loop
  let inv := fun state : Assignments × Slice Std.Usize × rup.replay.State × Std.Usize =>
    (hintStart proof step.val).val ≤ state.2.2.2.val ∧
    state.2.2.2.val ≤ (header proof step.val).hint_end.val ∧
    state.2.2.1.budget.remaining.val ≤ initial.budget.remaining.val ∧
    initial.budget.remaining.val + propagationWork proof state.2.2.2.val (header proof step.val).hint_end.val ≤
      state.2.2.1.budget.remaining.val + propagationWork proof start.val (header proof step.val).hint_end.val ∧
    Trail proof.encoding.«variables».val base state.2.2.1.used.val state.1 state.2.1 ∧
    Frame none storage state.1 proof.encoding.«variables».val ∧
    Frame 0#usize trail state.2.1 proof.encoding.«variables».val ∧
    (∀ values, CNF.Rup.Compatible (assignment proof.encoding.«variables».val storage) values →
      ModelsThrough proof step.val values →
      CNF.Rup.Compatible (assignment proof.encoding.«variables».val state.1) values) ∧
    CNF.Rup.propagate (database proof step.val) (assignment proof.encoding.«variables».val storage)
      (hintSegment proof start.val (header proof step.val).hint_end.val) =
        CNF.Rup.propagate (database proof step.val) (assignment proof.encoding.«variables».val state.1)
          (hintSegment proof state.2.2.2.val (header proof step.val).hint_end.val)
  suffices run : ∃ output,
      loop (fun (storage, trail, state, hint) =>
        propagationBody proof step (header proof step.val).hint_end storage trail state hint)
        (storage, trail, initial, start) = ok output ∧
      Frame none storage output.2.1 proof.encoding.«variables».val ∧
      Frame 0#usize trail output.2.2 proof.encoding.«variables».val ∧
      PropagationOutcome proof step.val start.val base storage initial.budget.remaining.val output.2.1 output.2.2 output.1 by
    obtain ⟨⟨result, afterStorage, afterTrail⟩, run, outcome⟩ := run
    exact ⟨result, afterStorage, afterTrail, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => (header proof step.val).hint_end.val - state.2.2.2.val)
  · rintro ⟨current, currentTrail, state, hint⟩ ⟨lower, upper, bounded, credit, live, framed, trailFrame, models, trace⟩
    dsimp at lower upper bounded credit live framed trailFrame models trace ⊢
    rw [propagationBody, rup.replay.addition_loop.body]
    simp only [core.convert.IntoFrom.into, rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok]
    by_cases finished : hint = (header proof step.val).hint_end
    · simp only [if_pos finished, spec_ok]
      exact ⟨framed, trailFrame, trivial, by simpa only [finished, hint_segment_empty, CNF.Rup.propagate] using trace⟩
    · have inside : hint.val < (header proof step.val).hint_end.val := by scalar_tac
      have hintCapacity := (shape.hints step.val stepBound).2
      have hintBound : hint.val < proof.hints.val.length := by omega
      let id := proof.hints.val.getD hint.val 0#usize
      have admitted := shape.earlier step.val stepBound hint.val lower inside
      have idPositive : 0 < id.val := admitted.1
      have idAvailable : id.val ≤ proof.encoding.ends.val.length + step.val := admitted.2
      have spanBounds := clause_bounds shape id.val step.val admitted.1 admitted.2 (by omega)
      have width := segment_length (selected proof (clauseSpan proof id.val).source)
        (clauseSpan proof id.val).start.val (clauseSpan proof id.val).«end».val spanBounds.2
      change (spanClause proof (clauseSpan proof id.val)).length =
        (clauseSpan proof id.val).«end».val - (clauseSpan proof id.val).start.val at width
      have chargeStep := propagation_work_step proof hint.val (header proof step.val).hint_end.val inside hintCapacity
      change propagationWork proof hint.val (header proof step.val).hint_end.val =
        2 + (spanClause proof (clauseSpan proof id.val)).length +
          propagationWork proof (hint.val + 1) (header proof step.val).hint_end.val at chargeStep
      rw [hint_segment_cons proof hint.val (header proof step.val).hint_end.val inside hintCapacity,
        CNF.Rup.propagate, database_lookup proof step.val id.val idPositive idAvailable] at trace
      dsimp only at trace
      obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := hint) (y := 1#usize) (by scalar_tac))
      have nextPosition : next.val = hint.val + 1 := by simpa using nextSpec
      simp only [if_neg finished]
      obtain ⟨result, charged, cost⟩ := spend state.budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRefusal.from,
          bind_tc_ok, spec_ok]
        exact ⟨framed, trailFrame, cost.1, by omega⟩
      | Ok rest =>
        rw [slice_index proof.hints hint 0#usize hintBound]
        simp only [bind_tc_ok]
        rw [clause_run proof id idPositive (by omega)]
        simp only [bind_tc_ok]
        obtain ⟨result, scanned, scanOutcome⟩ := scan_run proof.encoding.«variables».val proof
          (clauseSpan proof id.val) current rest spanBounds.1 spanBounds.2 live.assignments
          (selected_variables shape _)
        rw [scanned]
        simp only [bind_tc_ok]
        cases result with
        | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            rup.RupError.Insts.CoreConvertFromRefusal.from,
            bind_tc_ok, spec_ok]
          exact ⟨framed, trailFrame, scanOutcome.1, by have := scanOutcome.2; omega⟩
        | Ok result =>
          obtain ⟨budget, result⟩ := result
          simp only [bind_tc_ok]
          have scannedBound : budget.remaining.val ≤ rest.remaining.val := scanOutcome.1
          have scannedCost : rest.remaining.val ≤ budget.remaining.val +
              (spanClause proof (clauseSpan proof id.val)).length := by have := scanOutcome.2.1; omega
          have classified := scanOutcome.2.2.1
          have classification := scanOutcome.2.2.2.2
          change residual result = CNF.Rup.scan (assignment proof.encoding.«variables».val current)
            (spanClause proof (clauseSpan proof id.val)) at classification
          rw [←classification] at trace
          cases result with
          | Conflict =>
            change CNF.Rup.propagate (database proof step.val)
              (assignment proof.encoding.«variables».val storage)
              (hintSegment proof start.val (header proof step.val).hint_end.val) =
                (hintSegment proof (hint.val + 1) (header proof step.val).hint_end.val).isEmpty at trace
            rw [hint_segment_isEmpty proof (hint.val + 1) _ (by omega) hintCapacity] at trace
            change (do
              let next ← hint + 1#usize
              if next != (header proof step.val).hint_end then
                ok (done (core.result.Result.Err (rup.RupError.Rejected (.HintSuffix step next)), current, currentTrail))
              else ok (done (core.result.Result.Ok { state with budget }, current, currentTrail))) ⦃ _ ⦄
            rw [advanced]
            simp only [bind_tc_ok]
            by_cases suffix : next != (header proof step.val).hint_end
            · simp only [suffix, ite_true, spec_ok]
              refine ⟨framed, trailFrame, trivial, ?_⟩
              have different : next.val ≠ (header proof step.val).hint_end.val := by scalar_tac
              simpa only [←nextPosition, different, decide_false] using trace
            · simp only [Bool.not_eq_true] at suffix
              simp only [suffix, Bool.false_eq_true, ite_false, spec_ok]
              dsimp only [PropagationOutcome]
              refine ⟨framed, trailFrame, ?_, live, ?_, ?_, ?_⟩
              · omega
              · rintro ⟨values, agrees, database⟩
                exact residual_conflict _ values _ classified (models values agrees database)
                  (clause_models database admitted.1 admitted.2)
              · have same : next = (header proof step.val).hint_end := by simpa using suffix
                simpa only [←nextPosition, same, decide_true] using trace
              · omega
          | Multiple =>
            change (ok (done (core.result.Result.Err (rup.RupError.Rejected (.NonUnitHint step hint)),
              current, currentTrail))) ⦃ _ ⦄
            simp only [spec_ok]
            exact ⟨framed, trailFrame, trivial, trace⟩
          | Satisfied =>
            change (ok (done (core.result.Result.Err (rup.RupError.Rejected (.SatisfiedHint step hint)),
              current, currentTrail))) ⦃ _ ⦄
            simp only [spec_ok]
            exact ⟨framed, trailFrame, trivial, trace⟩
          | Unit literal =>
            change (do
              let (result, nextStorage, nextTrail) ← rup.replay.assign_unset { state with budget } literal current currentTrail
              let branch ← core.result.Result.Insts.CoreOpsTry.branch result
              match branch with
              | core.ops.control_flow.ControlFlow.Continue nextState => do
                let next ← hint + 1#usize
                ok (cont (nextStorage, nextTrail, nextState, next))
              | core.ops.control_flow.ControlFlow.Break refusal => do
                let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  rup.replay.State rup.RupError.Insts.CoreConvertFromRefusal refusal
                ok (done (error, nextStorage, nextTrail))) ⦃ _ ⦄
            have member : literal ∈ (selected proof (clauseSpan proof id.val).source).val :=
              segment_decoded_member classified.2.1
            have active := selected_variables shape _ literal member
            have interpreted := literal_partial proof.encoding.«variables».val current literal active
            have unset : current.val.getD (indexOf literal).val none = none := by
              rw [classified.1] at interpreted
              cases stored : current.val.getD (indexOf literal).val none with
              | none => rfl
              | some value => simp only [stored, Option.map_some, reduceCtorEq] at interpreted
            obtain ⟨result, nextStorage, nextTrail, assigned, storageFrame, entriesFrame, outcome⟩ :=
              assign_trail { state with budget } literal current currentTrail live active unset
            rw [assigned]
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            cases result with
            | Err refusal =>
              change (ok (done (core.result.Result.Err (rup.RupError.Refused refusal), nextStorage, nextTrail))) ⦃ _ ⦄
              simp only [spec_ok]
              exact ⟨frame_trans framed storageFrame, frame_trans trailFrame entriesFrame, outcome.1, by
                have empty : budget.remaining.val = 0 := outcome.2
                omega⟩
            | Ok nextState =>
              change (do let next ← hint + 1#usize; ok (cont (nextStorage, nextTrail, nextState, next))) ⦃ _ ⦄
              rw [advanced]
              simp only [bind_tc_ok, spec_ok]
              dsimp only [inv, Prod.fst, Prod.snd]
              have nextCost : nextState.budget.remaining.val + 1 = budget.remaining.val := outcome.1
              refine ⟨⟨by omega, by omega, by omega, ?_, outcome.2.1,
                frame_trans framed storageFrame, frame_trans trailFrame entriesFrame, ?_, ?_⟩, by omega⟩
              · rw [nextPosition]
                omega
              · intro values agrees database
                rw [outcome.2.2]
                exact CNF.Rup.force_compatible _ values _ (models values agrees database)
                  (residual_unit _ values _ _ classified (models values agrees database)
                    (clause_models database admitted.1 admitted.2)).2
              · rw [nextPosition, outcome.2.2]
                exact trace
  · dsimp only [inv, Prod.fst, Prod.snd]
    exact ⟨lower, upper, le_rfl, le_rfl, valid, frame_refl .., frame_refl .., fun _ agrees _ => agrees, rfl⟩

theorem propagation_sufficient {proof : rup.RupProof} {step start work : ℕ} {base : CNF.Rup.Partial}
    {before after : Assignments} {trail : Slice Std.Usize}
    {result : core.result.Result rup.replay.State rup.RupError}
    (outcome : PropagationOutcome proof step start base before work after trail result)
    (sufficient : propagationWork proof start (header proof step).hint_end.val ≤ work)
    (accepted : CNF.Rup.propagate (database proof step) (assignment proof.encoding.«variables».val before)
      (hintSegment proof start (header proof step).hint_end.val) = true) :
    ∃ state, result = .Ok state := by
  cases result with
  | Ok state => exact ⟨state, rfl⟩
  | Err error =>
    cases error with
    | Rejected _ => exact False.elim (Bool.noConfusion (accepted.symm.trans outcome.2))
    | Refused _ => exact False.elim (not_lt_of_ge sufficient outcome.2)
    | Storage _ _ _ => exact False.elim outcome.2

end Intuit.Rup

/-- info: 'Intuit.Rup.propagation_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.propagation_run

/-- info: 'Intuit.Rup.propagation_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.propagation_sufficient
