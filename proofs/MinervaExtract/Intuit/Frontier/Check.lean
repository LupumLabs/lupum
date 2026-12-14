import Intuit.Frontier.Profile

/-! The public checker composes subject admission, profiles, and singleton evaluation. -/

namespace Intuit.Frontier.Check

open Aeneas Aeneas.Std Result WP intuit

def Candidate (Q : frontier.FrontierQuery) (source : Std.Usize) (values : Slice Bool) : Prop :=
  ∃ input : Classical.Input Q.query.formula values,
    source.val < Q.query.model.frame.worlds.val ∧ CheckedProfile.At Q source values ∧
      Classical.value Q.query.formula values input = true

def Ready (Q : frontier.FrontierQuery) (source : Std.Usize) (values scratch : Slice Bool)
    (limits : error.Limits) : Prop :=
  Capacity Q scratch limits ∧ ∃ input : Classical.Input Q.query.formula values,
    source.val < Q.query.model.frame.worlds.val ∧ CheckedProfile.At Q source values ∧
      Classical.value Q.query.formula values input = true ∧
      CheckedProfile.work Q source + Classical.work Q.query.formula values input ≤ limits.work.val

def Returned (Q : frontier.FrontierQuery) (source : Std.Usize) (values : Slice Bool)
    (limits : error.Limits) (witness : frontier.FrontierWitness) : Prop :=
  witness.subject = Q ∧ witness.source = source ∧ witness.values = values ∧
    ∃ input : Classical.Input Q.query.formula values,
      witness.work.val = CheckedProfile.work Q source + Classical.work Q.query.formula values input ∧
      witness.work.val ≤ limits.work.val

def Outcome (Q : frontier.FrontierQuery) (source : Std.Usize) (values scratch : Slice Bool)
    (limits : error.Limits)
    (pair : core.result.Result (Option frontier.FrontierWitness) error.Error × Slice Bool) : Prop :=
  Preserves scratch pair.2 0 Q.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err _ => ¬Ready Q source values scratch limits
    | .Ok none => ¬Candidate Q source values
    | .Ok (some witness) => Ready Q source values scratch limits ∧ Returned Q source values limits witness

private theorem subtract (x y : Std.Usize) (bound : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, run, value⟩ := spec_imp_exists (Std.Usize.sub_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, run, by simpa using value.1⟩

theorem run (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (source : Std.Usize)
    (values scratch : Slice Bool) (limits : error.Limits) :
    ∃ pair, frontier.FrontierQuery.check Q source values scratch limits = ok pair ∧
      Outcome Q source values scratch limits pair := by
  have vocabulary := congrArg (fun u : Std.Usize => u.val) valid.query.subject.vocabulary
  rw [frontier.FrontierQuery.check]
  by_cases outside : source ≥ Q.query.model.frame.worlds
  · simp only [outside, ite_true, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromRejection.from, bind_tc_ok]
    refine ⟨_, rfl, preserves_refl _ _ _, ?_⟩
    rintro ⟨_, input, inside, _⟩
    have : Q.query.model.frame.worlds.val ≤ source.val := outside
    omega
  · have inside : source.val < Q.query.model.frame.worlds.val := by
      have : ¬Q.query.model.frame.worlds.val ≤ source.val := outside
      omega
    simp only [outside, ite_false, error.shape]
    by_cases length : values.val.length = Q.query.model.atoms.val
    case neg =>
      have mismatch : (Slice.len values != Q.query.model.atoms) = true := by scalar_tac
      simp only [mismatch, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        error.Error.Insts.CoreConvertFromRejection.from]
      refine ⟨_, rfl, preserves_refl _ _ _, ?_⟩
      rintro ⟨_, input, _⟩
      exact length (input.length.trans vocabulary)
    have same : Q.query.model.atoms = Slice.len values := by scalar_tac
    simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨preflight, preflightRun, preflightChecked⟩ := Frontier.preflight Q scratch limits
    rw [preflightRun]
    simp only [bind_tc_ok]
    cases preflight with
    | Err e =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        error.Error.Insts.CoreConvertFromRefusal.from]
      exact ⟨_, rfl, preserves_refl _ _ _, fun h => by cases preflightChecked.mpr h.1⟩
    | Ok u =>
      cases u
      have capacity : Capacity Q scratch limits := preflightChecked.mp rfl
      have input : Classical.Input Q.query.formula values :=
        ⟨by simpa only [valid.query.subject.vocabulary] using valid.query.subject.nodes,
          valid.query.subject.nonempty, length.trans vocabulary.symm⟩
      simp only [bind_tc_ok]
      obtain ⟨profile, profileRun, profileChecked⟩ := CheckedProfile.run Q valid source inside values length ⟨limits.work⟩
      rw [profileRun]
      simp only [bind_tc_ok]
      cases profile with
      | Err e =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          error.Error.Insts.CoreConvertFromRefusal.from]
        refine ⟨_, rfl, preserves_refl _ _ _, ?_⟩
        rintro ⟨_, other, _, admissible, _, sufficient⟩
        apply profileChecked.2
        exact ⟨admissible, by change CheckedProfile.work Q source ≤ limits.work.val; omega⟩
      | Ok profile =>
        cases profile with
        | none =>
          exact ⟨_, rfl, preserves_refl _ _ _, fun ⟨_, _, admissible, _⟩ => profileChecked admissible⟩
        | some budget =>
          obtain ⟨admissible, profileCost⟩ := profileChecked
          change budget.remaining.val + CheckedProfile.work Q source = limits.work.val at profileCost
          have evalCapacity : Evaluation.Capacity (Classical.query Q.query.formula values) scratch
              { limits with work := budget.remaining } := by
            obtain ⟨w, a, n, access, v, c, s⟩ := capacity.classical valid values input.length
            exact ⟨w, a, n, access, v, c, s⟩
          simp only [bind_tc_ok]
          obtain ⟨⟨result, updated⟩, evalRun, kept, evaluated⟩ :=
            Classical.run Q.query.formula values input scratch { limits with work := budget.remaining }
          rw [evalRun]
          simp only [bind_tc_ok]
          cases result with
          | Err e =>
            refine ⟨(.Err (.Refused e), updated), rfl, kept, ?_⟩
            rintro ⟨_, other, _, _, _, sufficient⟩
            apply evaluated
            refine ⟨evalCapacity, ?_⟩
            change Classical.work Q.query.formula values input ≤ budget.remaining.val
            have sameInput : other = input := Subsingleton.elim _ _
            rw [sameInput] at sufficient
            omega
          | Ok found =>
            cases found with
            | none =>
              refine ⟨(.Ok none, updated), rfl, kept, ?_⟩
              rintro ⟨other, _, _, positive⟩
              exact Bool.false_ne_true (evaluated.2.symm.trans positive)
            | some used =>
              obtain ⟨ready, positive, evalCost⟩ := evaluated
              have usedBound : used.val ≤ budget.remaining.val := by
                have evaluationWork : Classical.work Q.query.formula values input ≤ budget.remaining.val := ready.2
                omega
              have budgetBound : budget.remaining.val ≤ limits.work.val := by omega
              obtain ⟨remaining, remainingRun, remainingEq⟩ := subtract budget.remaining used usedBound
              obtain ⟨total, totalRun, totalEq⟩ := subtract limits.work remaining (by omega)
              have cost : total.val = CheckedProfile.work Q source + Classical.work Q.query.formula values input := by omega
              have bound : total.val ≤ limits.work.val := by omega
              refine ⟨(.Ok (some ⟨Q, source, values, total⟩), updated), ?_, kept,
                ⟨capacity, input, inside, admissible, positive, by omega⟩,
                rfl, rfl, rfl, input, cost, bound⟩
              change (do
                let remaining ← budget.remaining - used
                let total ← limits.work - remaining
                ok (core.result.Result.Ok (some (⟨Q, source, values, total⟩ : frontier.FrontierWitness)), updated)) = _
              rw [remainingRun]
              simp only [bind_tc_ok, totalRun]

theorem accepts_iff (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (source : Std.Usize)
    (values scratch : Slice Bool) (limits : error.Limits) :
    (∃ witness updated, frontier.FrontierQuery.check Q source values scratch limits =
      ok (.Ok (some witness), updated)) ↔ Ready Q source values scratch limits := by
  obtain ⟨⟨result, updated⟩, execution, _, checked⟩ := run Q valid source values scratch limits
  rw [execution]
  cases result with
  | Err e =>
    constructor
    · rintro ⟨_, _, h⟩; cases h
    · intro ready; exact False.elim (checked ready)
  | Ok found =>
    cases found with
    | none =>
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨_, input, inside, admissible, positive, _⟩
        exact False.elim (checked ⟨input, inside, admissible, positive⟩)
    | some witness => exact ⟨fun _ => checked.1, fun _ => ⟨witness, updated, rfl⟩⟩

theorem returned (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (source : Std.Usize)
    (values scratch : Slice Bool) (limits : error.Limits) (witness : frontier.FrontierWitness)
    (updated : Slice Bool)
    (success : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    Preserves scratch updated 0 Q.query.formula.nodes.val.length ∧
      Ready Q source values scratch limits ∧ Returned Q source values limits witness := by
  obtain ⟨pair, execution, kept, checked⟩ := run Q valid source values scratch limits
  have same : pair = (.Ok (some witness), updated) := Result.ok.inj (execution.symm.trans success)
  subst pair
  exact ⟨kept, checked⟩

theorem accepts_same_length (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (values before after : Slice Bool) (limits : error.Limits)
    (length : before.val.length = after.val.length) :
    (∃ witness updated, frontier.FrontierQuery.check Q source values before limits =
      ok (.Ok (some witness), updated)) ↔
    (∃ witness updated, frontier.FrontierQuery.check Q source values after limits =
      ok (.Ok (some witness), updated)) := by
  rw [accepts_iff Q valid, accepts_iff Q valid]
  have capacity : Capacity Q before limits ↔ Capacity Q after limits := by
    constructor
    · intro c
      exact ⟨c.worlds, c.atoms, c.nodes, c.access, c.values, c.slots, c.cells,
        by simpa only [← length] using c.storage⟩
    · intro c
      exact ⟨c.worlds, c.atoms, c.nodes, c.access, c.values, c.slots, c.cells,
        by simpa only [length] using c.storage⟩
  exact and_congr_left fun _ => capacity

end Intuit.Frontier.Check

/-- info: 'Intuit.Frontier.Check.Candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.Candidate

/-- info: 'Intuit.Frontier.Check.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.Ready

/-- info: 'Intuit.Frontier.Check.Returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.Returned

/-- info: 'Intuit.Frontier.Check.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.Outcome

/-- info: 'Intuit.Frontier.Check.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.run

/-- info: 'Intuit.Frontier.Check.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.accepts_iff

/-- info: 'Intuit.Frontier.Check.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.returned

/-- info: 'Intuit.Frontier.Check.accepts_same_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Check.accepts_same_length
