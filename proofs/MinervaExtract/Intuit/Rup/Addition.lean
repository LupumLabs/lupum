import Intuit.Rup.Negation
import Intuit.Rup.Propagation

/-! A successful addition is a consequence of the exact starting assignment and visible clauses. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def AdditionOutcome (proof : rup.RupProof) (step : ℕ) (base : CNF.Rup.Partial)
    (before : Assignments) (work : ℕ) (after : Assignments) (trail : Slice Std.Usize) :
    core.result.Result rup.replay.State rup.RupError → Prop
  | .Err error => ReplayFailure error ∧
      match error with
      | .Rejected _ => acceptsAddition proof step (assignment proof.encoding.«variables».val before) = false
      | .Refused _ => work < additionWork proof step
      | .Storage .. => False
  | .Ok state => state.budget.remaining.val ≤ work ∧
      Trail proof.encoding.«variables».val base state.used.val after trail ∧
      (∀ values, CNF.Rup.Compatible (assignment proof.encoding.«variables».val before) values →
        ModelsThrough proof step values →
        ∃ literal ∈ spanClause proof (learnedSpan proof step), literal.value values = true) ∧
      acceptsAddition proof step (assignment proof.encoding.«variables».val before) = true ∧
      work ≤ state.budget.remaining.val + additionWork proof step

theorem falsifies_of_not_satisfied (clause : List CNF.Rup.Lit) (values : ℕ → Bool)
    (absent : ¬∃ literal ∈ clause, literal.value values = true) : Falsifies clause values := by
  intro literal member
  exact Bool.eq_false_iff.mpr (fun truth => absent ⟨literal, member, truth⟩)

theorem addition_run (proof : rup.RupProof) (step : Std.Usize) (base : CNF.Rup.Partial)
    (initial : rup.replay.State) (storage : Assignments) (trail : Slice Std.Usize)
    (shape : ReplayShape proof) (stepBound : step.val < proof.steps.val.length)
    (valid : Trail proof.encoding.«variables».val base initial.used.val storage trail) :
    ∃ result afterStorage afterTrail,
      rup.replay.addition proof step initial storage trail = ok (result, afterStorage, afterTrail) ∧
      Frame none storage afterStorage proof.encoding.«variables».val ∧
      Frame 0#usize trail afterTrail proof.encoding.«variables».val ∧
      AdditionOutcome proof step.val base storage initial.budget.remaining.val afterStorage afterTrail result := by
  rw [rup.replay.addition, header_read proof step stepBound]
  simp only [bind_tc_ok]
  rw [header_start proof step (fun row => row.hint_end) stepBound]
  simp only [bind_tc_ok]
  rw [header_start proof step (fun row => row.literal_end) stepBound]
  simp only [bind_tc_ok]
  change ∃ result afterStorage afterTrail,
    (do
      let (result, nextStorage, nextTrail) ← rup.replay.negate proof.literals (literalStart proof step.val)
        (header proof step.val).literal_end initial storage trail
      let branch ← core.result.Result.Insts.CoreOpsTry.branch result
      match branch with
      | core.ops.control_flow.ControlFlow.Continue result =>
        match result with
        | .Conflict state =>
          if hintStart proof step.val != (header proof step.val).hint_end then do
            let error ← core.convert.IntoFrom.into rup.RupError.Insts.CoreConvertFromRupRejection
              (.HintSuffix step (hintStart proof step.val))
            ok (core.result.Result.Err error, nextStorage, nextTrail)
          else ok (core.result.Result.Ok state, nextStorage, nextTrail)
        | .Consistent state =>
          propagation proof step nextStorage nextTrail (header proof step.val).hint_end state (hintStart proof step.val)
      | core.ops.control_flow.ControlFlow.Break refusal => do
        let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rup.replay.State rup.RupError.Insts.CoreConvertFromRefusal refusal
        ok (error, nextStorage, nextTrail)) = ok (result, afterStorage, afterTrail) ∧ _
  obtain ⟨result, negatedStorage, negatedTrail, negated, framed, trailFrame, outcome⟩ :=
    negate_run proof.encoding.«variables».val base proof.literals (literalStart proof step.val)
      (header proof step.val).literal_end initial storage trail
      (shape.learned step.val stepBound).1 (shape.learned step.val stepBound).2 shape.learnedVariables valid
  rw [negated]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    refine ⟨_, _, _, rfl, framed, trailFrame, outcome.1, ?_⟩
    have insufficient := outcome.2
    change initial.budget.remaining.val < additionWork proof step.val
    unfold additionWork
    exact lt_of_lt_of_le insufficient (Nat.le_add_right ..)
  | Ok result =>
    cases result with
    | Conflict state =>
      change ∃ result afterStorage afterTrail,
        (if hintStart proof step.val != (header proof step.val).hint_end then do
          let error ← core.convert.IntoFrom.into rup.RupError.Insts.CoreConvertFromRupRejection
            (.HintSuffix step (hintStart proof step.val))
          ok (core.result.Result.Err error, negatedStorage, negatedTrail)
        else ok (core.result.Result.Ok state, negatedStorage, negatedTrail)) =
          ok (result, afterStorage, afterTrail) ∧ _
      by_cases suffix : hintStart proof step.val != (header proof step.val).hint_end
      · simp only [suffix, ite_true, core.convert.IntoFrom.into,
          rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok]
        refine ⟨_, _, _, rfl, framed, trailFrame, trivial, ?_⟩
        have negation := outcome.2.2.2.2
        change CNF.Rup.negate (assignment proof.encoding.«variables».val storage)
          (spanClause proof (learnedSpan proof step.val)) = none at negation
        have different : (hintStart proof step.val).val ≠ (header proof step.val).hint_end.val := by scalar_tac
        simp only [acceptsAddition, CNF.Rup.checkAddition, negation,
          hint_segment_isEmpty proof _ _ (shape.hints step.val stepBound).1 (shape.hints step.val stepBound).2,
          different, decide_false]
      · simp only [Bool.not_eq_true] at suffix
        simp only [suffix, Bool.false_eq_true, ite_false]
        refine ⟨_, _, _, rfl, framed, trailFrame, outcome.1, outcome.2.1, ?_, ?_, ?_⟩
        · intro values agrees _
          by_contra absent
          exact outcome.2.2.2.1 ⟨values, agrees, falsifies_of_not_satisfied _ values absent⟩
        · have negation := outcome.2.2.2.2
          change CNF.Rup.negate (assignment proof.encoding.«variables».val storage)
            (spanClause proof (learnedSpan proof step.val)) = none at negation
          have same : hintStart proof step.val = (header proof step.val).hint_end := by simpa using suffix
          simp only [acceptsAddition, CNF.Rup.checkAddition, negation, same, hint_segment_empty, List.isEmpty_nil]
        · have cost := outcome.2.2.1
          change initial.budget.remaining.val ≤ state.budget.remaining.val + additionWork proof step.val
          unfold additionWork
          exact le_trans cost (Nat.add_le_add_left (Nat.le_add_right ..) _)
    | Consistent state =>
      change ∃ result afterStorage afterTrail,
        propagation proof step negatedStorage negatedTrail (header proof step.val).hint_end state
          (hintStart proof step.val) = ok (result, afterStorage, afterTrail) ∧ _
      obtain ⟨result, afterStorage, afterTrail, propagated, storageFrame, entriesFrame, propagationOutcome⟩ :=
        propagation_run proof step (hintStart proof step.val) base state negatedStorage negatedTrail
          shape stepBound le_rfl (shape.hints step.val stepBound).1 outcome.2.1
      refine ⟨result, afterStorage, afterTrail, propagated, frame_trans framed storageFrame,
        frame_trans trailFrame entriesFrame, ?_⟩
      cases result with
      | Err error =>
        refine ⟨propagationOutcome.1, ?_⟩
        cases error with
        | Rejected _ =>
          have negation := outcome.2.2.2.2
          change CNF.Rup.negate (assignment proof.encoding.«variables».val storage)
            (spanClause proof (learnedSpan proof step.val)) = some (assignment proof.encoding.«variables».val negatedStorage) at negation
          simpa only [acceptsAddition, CNF.Rup.checkAddition, negation] using propagationOutcome.2
        | Refused _ =>
          have cost := outcome.2.2.1
          change initial.budget.remaining.val ≤ state.budget.remaining.val +
            2 * (spanClause proof (learnedSpan proof step.val)).length at cost
          have insufficient := propagationOutcome.2
          change initial.budget.remaining.val < additionWork proof step.val
          unfold additionWork
          omega
        | Storage _ _ _ => exact propagationOutcome.2
      | Ok next =>
        refine ⟨le_trans propagationOutcome.1 outcome.1, propagationOutcome.2.1, ?_, ?_, ?_⟩
        · intro values agrees database
          by_contra absent
          exact propagationOutcome.2.2.1 ⟨values,
            outcome.2.2.2.1 values agrees (falsifies_of_not_satisfied _ values absent), database⟩
        · have negation := outcome.2.2.2.2
          change CNF.Rup.negate (assignment proof.encoding.«variables».val storage)
            (spanClause proof (learnedSpan proof step.val)) = some (assignment proof.encoding.«variables».val negatedStorage) at negation
          simpa only [acceptsAddition, CNF.Rup.checkAddition, negation] using propagationOutcome.2.2.2.1
        · have cost := outcome.2.2.1
          change initial.budget.remaining.val ≤ state.budget.remaining.val +
            2 * (spanClause proof (learnedSpan proof step.val)).length at cost
          have propagationCost := propagationOutcome.2.2.2.2
          change initial.budget.remaining.val ≤ next.budget.remaining.val + additionWork proof step.val
          unfold additionWork
          omega

theorem addition_sufficient {proof : rup.RupProof} {step work : ℕ} {base : CNF.Rup.Partial}
    {before after : Assignments} {trail : Slice Std.Usize}
    {result : core.result.Result rup.replay.State rup.RupError}
    (outcome : AdditionOutcome proof step base before work after trail result)
    (sufficient : additionWork proof step ≤ work)
    (accepted : acceptsAddition proof step (assignment proof.encoding.«variables».val before) = true) :
    ∃ state, result = .Ok state := by
  cases result with
  | Ok state => exact ⟨state, rfl⟩
  | Err error =>
    cases error with
    | Rejected _ => exact False.elim (Bool.noConfusion (accepted.symm.trans outcome.2))
    | Refused _ => exact False.elim (not_lt_of_ge sufficient outcome.2)
    | Storage _ _ _ => exact False.elim outcome.2

end Intuit.Rup

/-- info: 'Intuit.Rup.falsifies_of_not_satisfied' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.falsifies_of_not_satisfied

/-- info: 'Intuit.Rup.addition_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.addition_run

/-- info: 'Intuit.Rup.addition_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.addition_sufficient
