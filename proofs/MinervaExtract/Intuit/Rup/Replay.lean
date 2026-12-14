import Intuit.Rup.Addition
import Intuit.Rup.Initialization
import Intuit.Rup.Rollback

/-! Replay publishes consequences only after restoring the fixed positive baseline. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit MinervaOrder.Intuitionistic.Finite

def FinalEmpty (proof : rup.RupProof) : Prop :=
  0 < proof.steps.val.length ∧
    literalStart proof (proof.steps.val.length - 1) = (header proof (proof.steps.val.length - 1)).literal_end

def Refuted (proof : rup.RupProof) (assumptions : Slice Bool) : Prop :=
  ¬∃ values, CNF.Rup.Compatible (baseline assumptions) values ∧ ModelsThrough proof 0 values

def checkWork (proof : rup.RupProof) (assumptions : Slice Bool) : ℕ :=
  proof.encoding.«variables».val + seedCost assumptions assumptions.val.length + replayWork proof proof.steps.val.length

def ReplayOutcome (proof : rup.RupProof) (assumptions : Slice Bool) (work bound : ℕ)
    (storage : Assignments) (trail : Slice Std.Usize) :
    core.result.Result error.Budget rup.RupError → Prop
  | .Err error => ReplayFailure error ∧
      match error with
      | .Rejected _ => ¬AdditionsAccepted proof (baseline assumptions)
      | .Refused _ => work < bound
      | .Storage .. => False
  | .Ok budget => budget.remaining.val ≤ work ∧
      Trail proof.encoding.«variables».val (baseline assumptions) 0 storage trail ∧ Refuted proof assumptions ∧
      AdditionsAccepted proof (baseline assumptions) ∧ work ≤ budget.remaining.val + bound

theorem models_publish {proof : rup.RupProof} {committed : ℕ} {values : ℕ → Bool}
    (models : ModelsThrough proof committed values)
    (consequence : ∃ literal ∈ spanClause proof (learnedSpan proof committed), literal.value values = true) :
    ModelsThrough proof (committed + 1) values := by
  refine ⟨models.1, ?_⟩
  intro index inside
  by_cases previous : index < committed
  · exact models.2 index previous
  · have same : index = committed := by omega
    simpa only [same] using consequence

theorem models_final {proof : rup.RupProof} (terminal : FinalEmpty proof) (values : ℕ → Bool) :
    ¬ModelsThrough proof proof.steps.val.length values := by
  intro models
  obtain ⟨literal, member, _⟩ := models.2 (proof.steps.val.length - 1) (by have := terminal.1; omega)
  simp only [spanClause, learnedSpan, selected, terminal.2, segment_empty, List.not_mem_nil] at member

theorem trail_baseline {count : ℕ} {assumptions : Slice Bool} {storage : Assignments} {trail : Slice Std.Usize}
    (valid : Trail count (baseline assumptions) 0 storage trail) (vocabulary : assumptions.val.length ≤ count) :
    assignment count storage = baseline assumptions :=
  initialized_assignment count assumptions storage vocabulary
    (fun index inside => valid.outside index inside (fun _ impossible => by omega))

abbrev replayBody (proof : rup.RupProof) :=
  rup.replay.check_loop.body proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints proof.admission_work

abbrev replayLoop (proof : rup.RupProof) (storage : Assignments) (trail : Slice Std.Usize)
    (state : rup.replay.State) (committed : Std.Usize) :=
  rup.replay.check_loop proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints proof.admission_work storage trail state committed

theorem replay_loop (proof : rup.RupProof) (assumptions : Slice Bool) (initial : rup.replay.State)
    (storage : Assignments) (trail : Slice Std.Usize)
    (shape : ReplayShape proof) (terminal : FinalEmpty proof)
    (vocabulary : assumptions.val.length ≤ proof.encoding.«variables».val)
    (empty : initial.used.val = 0)
    (valid : Trail proof.encoding.«variables».val (baseline assumptions) 0 storage trail) :
    ∃ result afterStorage afterTrail,
      replayLoop proof storage trail initial 0#usize = ok (result, afterStorage, afterTrail) ∧
      Frame none storage afterStorage proof.encoding.«variables».val ∧
      Frame 0#usize trail afterTrail proof.encoding.«variables».val ∧
      ReplayOutcome proof assumptions initial.budget.remaining.val (replayWork proof proof.steps.val.length)
        afterStorage afterTrail result := by
  unfold replayLoop rup.replay.check_loop
  let inv := fun state : Assignments × Slice Std.Usize × rup.replay.State × Std.Usize =>
    state.2.2.2.val ≤ proof.steps.val.length ∧
    state.2.2.1.budget.remaining.val ≤ initial.budget.remaining.val ∧
    initial.budget.remaining.val ≤ state.2.2.1.budget.remaining.val + replayWork proof state.2.2.2.val ∧
    state.2.2.1.used.val = 0 ∧
    Trail proof.encoding.«variables».val (baseline assumptions) 0 state.1 state.2.1 ∧
    Frame none storage state.1 proof.encoding.«variables».val ∧
    Frame 0#usize trail state.2.1 proof.encoding.«variables».val ∧
    (∀ values, CNF.Rup.Compatible (baseline assumptions) values → ModelsThrough proof 0 values →
      ModelsThrough proof state.2.2.2.val values) ∧
    ∀ index, index < state.2.2.2.val → acceptsAddition proof index (baseline assumptions) = true
  suffices run : ∃ output,
      loop (fun (storage, trail, state, committed) => replayBody proof storage trail state committed)
        (storage, trail, initial, 0#usize) = ok output ∧
      Frame none storage output.2.1 proof.encoding.«variables».val ∧
      Frame 0#usize trail output.2.2 proof.encoding.«variables».val ∧
      ReplayOutcome proof assumptions initial.budget.remaining.val (replayWork proof proof.steps.val.length)
        output.2.1 output.2.2 output.1 by
    obtain ⟨⟨result, afterStorage, afterTrail⟩, run, outcome⟩ := run
    exact ⟨result, afterStorage, afterTrail, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => proof.steps.val.length - state.2.2.2.val)
  · rintro ⟨current, currentTrail, state, committed⟩ ⟨upper, bounded, credit, empty, live, framed, trailFrame, models, accepted⟩
    dsimp at upper bounded credit empty live framed trailFrame models accepted ⊢
    rw [replayBody, rup.replay.check_loop.body]
    by_cases finished : committed = Slice.len proof.steps
    · simp only [if_pos finished, spec_ok]
      have last : committed.val = proof.steps.val.length := congrArg UScalar.val finished
      refine ⟨framed, trailFrame, bounded, live, ?_, ?_, ?_⟩
      · rintro ⟨values, agrees, database⟩
        have complete := models values agrees database
        rw [last] at complete
        exact models_final terminal values complete
      · simpa only [AdditionsAccepted, last] using accepted
      · simpa only [last] using credit
    · have inside : committed.val < proof.steps.val.length := by scalar_tac
      have total := replay_work_mono proof (show committed.val + 1 ≤ proof.steps.val.length by omega)
      have stepCost : replayWork proof (committed.val + 1) = replayWork proof committed.val +
          1 + additionWork proof committed.val + proof.encoding.«variables».val := rfl
      simp only [if_neg finished]
      obtain ⟨result, charged, cost⟩ := spend state.budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
        exact ⟨framed, trailFrame, cost.1, by have := cost.2; omega⟩
      | Ok rest =>
        simp only [bind_tc_ok]
        obtain ⟨result, addedStorage, addedTrail, added, storageFrame, entriesFrame, additionOutcome⟩ :=
          addition_run proof committed (baseline assumptions) { state with budget := rest } current currentTrail
            shape inside (empty ▸ live)
        rw [added]
        simp only [bind_tc_ok]
        cases result with
        | Err error =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          refine ⟨frame_trans framed storageFrame, frame_trans trailFrame entriesFrame, additionOutcome.1, ?_⟩
          cases error with
          | Rejected _ =>
            intro validProof
            have rejected := additionOutcome.2
            rw [trail_baseline live vocabulary, validProof committed.val inside] at rejected
            contradiction
          | Refused _ =>
            have insufficient := additionOutcome.2
            change rest.remaining.val < additionWork proof committed.val at insufficient
            omega
          | Storage _ _ _ => exact additionOutcome.2
        | Ok addedState =>
          change (do
            let (result, afterStorage) ← rup.replay.rollback addedState addedStorage addedTrail
            let branch ← core.result.Result.Insts.CoreOpsTry.branch result
            match branch with
            | core.ops.control_flow.ControlFlow.Continue nextState => do
              let next ← committed + 1#usize
              ok (cont (afterStorage, addedTrail, nextState, next))
            | core.ops.control_flow.ControlFlow.Break refusal => do
              let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                error.Budget rup.RupError.Insts.CoreConvertFromRefusal refusal
              ok (done (error, afterStorage, addedTrail))) ⦃ _ ⦄
          obtain ⟨result, afterStorage, rolled, rollbackFrame, rollbackOutcome⟩ :=
            rollback proof.encoding.«variables».val (baseline assumptions) addedState addedStorage addedTrail additionOutcome.2.1
          rw [rolled]
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases result with
          | Err refusal =>
            change (ok (done (core.result.Result.Err (rup.RupError.Refused refusal), afterStorage, addedTrail))) ⦃ _ ⦄
            simp only [spec_ok]
            refine ⟨frame_trans (frame_trans framed storageFrame) rollbackFrame,
              frame_trans trailFrame entriesFrame, rollbackOutcome.1, ?_⟩
            have insufficient := rollbackOutcome.2
            have trailBound := additionOutcome.2.1.bounded
            have addedCost := additionOutcome.2.2.2.2
            change rest.remaining.val ≤ addedState.budget.remaining.val + additionWork proof committed.val at addedCost
            omega
          | Ok nextState =>
            change (do let next ← committed + 1#usize; ok (cont (afterStorage, addedTrail, nextState, next))) ⦃ _ ⦄
            obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := committed) (y := 1#usize) (by scalar_tac))
            have nextPosition : next.val = committed.val + 1 := by simpa using nextSpec
            have additionCost : addedState.budget.remaining.val ≤ rest.remaining.val := additionOutcome.1
            rw [advanced]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, by omega, ?_, rollbackOutcome.1, rollbackOutcome.2.2,
              frame_trans (frame_trans framed storageFrame) rollbackFrame, frame_trans trailFrame entriesFrame, ?_, ?_⟩, by omega⟩
            · have addedCost := additionOutcome.2.2.2.2
              change rest.remaining.val ≤ addedState.budget.remaining.val + additionWork proof committed.val at addedCost
              have trailBound := additionOutcome.2.1.bounded
              rw [nextPosition, stepCost]
              omega
            · intro values agrees database
              rw [nextPosition]
              apply models_publish (models values agrees database)
              apply additionOutcome.2.2.1 values _ (models values agrees database)
              rw [trail_baseline live vocabulary]
              exact agrees
            · intro index bound
              by_cases prior : index < committed.val
              · exact accepted index prior
              · have same : index = committed.val := by omega
                rw [same]
                have checked := additionOutcome.2.2.2.1
                rwa [trail_baseline live vocabulary] at checked
  · dsimp only [inv, Prod.fst, Prod.snd]
    exact ⟨Nat.zero_le _, le_rfl, Nat.le_refl _, empty, valid, frame_refl .., frame_refl ..,
      fun _ _ models => models, fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)⟩

theorem replay_run (proof : rup.RupProof) (assumptions : Slice Bool) (storage : Assignments)
    (trail : Slice Std.Usize) (work : Std.Usize)
    (shape : ReplayShape proof) (terminal : FinalEmpty proof)
    (vocabulary : assumptions.val.length ≤ proof.encoding.«variables».val)
    (assignments : proof.encoding.«variables».val ≤ storage.val.length)
    (capacity : proof.encoding.«variables».val ≤ trail.val.length) :
    ∃ result afterStorage afterTrail,
      rup.replay.check proof assumptions storage trail work = ok (result, afterStorage, afterTrail) ∧
      Frame none storage afterStorage proof.encoding.«variables».val ∧
      Frame 0#usize trail afterTrail proof.encoding.«variables».val ∧
      ReplayOutcome proof assumptions work.val (checkWork proof assumptions) afterStorage afterTrail result := by
  rw [rup.replay.check]
  simp only [cnf.Cnf.impl.variables, bind_tc_ok]
  obtain ⟨result, initializedStorage, initialized, framed, outcome⟩ :=
    initialize_run proof.encoding.«variables» assumptions storage { remaining := work } assignments vocabulary
  rw [initialized]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    refine ⟨_, _, _, rfl, framed, frame_refl .., outcome.1, ?_⟩
    have insufficient := outcome.2
    change work.val < proof.encoding.«variables».val + seedCost assumptions assumptions.val.length at insufficient
    change work.val < checkWork proof assumptions
    unfold checkWork
    omega
  | Ok state =>
    have live := trail_empty proof.encoding.«variables».val (baseline assumptions) initializedStorage trail
      (by rw [framed.1]; exact assignments) capacity outcome.2.2
    obtain ⟨result, afterStorage, afterTrail, replayed, storageFrame, entriesFrame, replayOutcome⟩ :=
      replay_loop proof assumptions state initializedStorage trail shape terminal vocabulary outcome.1 live
    refine ⟨result, afterStorage, afterTrail, replayed, frame_trans framed storageFrame, entriesFrame, ?_⟩
    cases result with
    | Err error =>
      refine ⟨replayOutcome.1, ?_⟩
      cases error with
      | Rejected _ => exact replayOutcome.2
      | Refused _ =>
        have insufficient := replayOutcome.2
        have initializedCost : state.budget.remaining.val + proof.encoding.«variables».val +
            seedCost assumptions assumptions.val.length = work.val := outcome.2.1
        change work.val < checkWork proof assumptions
        unfold checkWork
        omega
      | Storage _ _ _ => exact replayOutcome.2
    | Ok budget =>
      refine ⟨?_, replayOutcome.2.1, replayOutcome.2.2.1, replayOutcome.2.2.2.1, ?_⟩
      · have initializedCost : state.budget.remaining.val + proof.encoding.«variables».val +
            seedCost assumptions assumptions.val.length = work.val := outcome.2.1
        have replayCost : budget.remaining.val ≤ state.budget.remaining.val := replayOutcome.1
        omega
      · have initializedCost : state.budget.remaining.val + proof.encoding.«variables».val +
            seedCost assumptions assumptions.val.length = work.val := outcome.2.1
        have replayCost := replayOutcome.2.2.2.2
        change work.val ≤ budget.remaining.val + checkWork proof assumptions
        unfold checkWork
        omega

theorem replay_sufficient {proof : rup.RupProof} {assumptions : Slice Bool} {work bound : ℕ}
    {storage : Assignments} {trail : Slice Std.Usize} {result : core.result.Result error.Budget rup.RupError}
    (outcome : ReplayOutcome proof assumptions work bound storage trail result)
    (sufficient : bound ≤ work) (accepted : AdditionsAccepted proof (baseline assumptions)) :
    ∃ budget, result = .Ok budget := by
  cases result with
  | Ok budget => exact ⟨budget, rfl⟩
  | Err error =>
    cases error with
    | Rejected _ => exact False.elim (outcome.2 accepted)
    | Refused _ => exact False.elim (not_lt_of_ge sufficient outcome.2)
    | Storage _ _ _ => exact False.elim outcome.2

end Intuit.Rup

/-- info: 'Intuit.Rup.models_publish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.models_publish

/-- info: 'Intuit.Rup.models_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.models_final

/-- info: 'Intuit.Rup.trail_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.trail_baseline

/-- info: 'Intuit.Rup.replay_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.replay_loop

/-- info: 'Intuit.Rup.replay_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.replay_run

/-- info: 'Intuit.Rup.replay_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.replay_sufficient
