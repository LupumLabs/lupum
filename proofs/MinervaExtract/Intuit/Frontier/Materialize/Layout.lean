import Intuit.Frontier.Query

/-! Exact machine representability of candidate dimensions and copy work. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result intuit

def work (known slots atoms : ℕ) (pending : Bool) : ℕ :=
  let extra := if pending then 1 else 0
  (known + extra) + (slots + extra) + (known + extra) * atoms + known

structure LayoutMatches (known slots atoms : Std.Usize) (pending : Bool)
    (layout : frontier.materialize.FrontierLayout) : Prop where
  worlds : layout.worlds.val = known.val + if pending then 1 else 0
  entries : layout.entries.val = slots.val + if pending then 1 else 0
  valuation : layout.valuation.val = (known.val + if pending then 1 else 0) * atoms.val
  embedding : layout.embedding = known
  work : layout.work.val = Materialize.work known.val slots.val atoms.val pending

theorem add (left right : Std.Usize) :
    ∃ r, frontier.materialize.add left right = ok r ∧
      match r with
      | .Err _ => Usize.max < left.val + right.val
      | .Ok sum => sum.val = left.val + right.val := by
  have checked := Std.Usize.checked_add_bv_spec left right
  rw [frontier.materialize.add]
  cases result : Std.Usize.checked_add left right with
  | none =>
    simp only [result] at checked
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, by scalar_tac⟩
  | some sum =>
    simp only [result] at checked
    simp only [lift, bind_tc_ok]
    exact ⟨_, rfl, checked.2.1⟩

theorem dimensions (known slots atoms : Std.Usize) (pending : Bool) :
    ∃ r, frontier.materialize.dimensions known slots atoms pending = ok r ∧
      match r with
      | .Err _ => Usize.max < work known.val slots.val atoms.val pending
      | .Ok layout => LayoutMatches known slots atoms pending layout := by
  let extra := core.convert.num.FromUsizeBool.from pending
  have extraValue : extra.val = if pending then 1 else 0 := by cases pending <;> rfl
  obtain ⟨worldResult, worldRun, worldOutcome⟩ := add known extra
  rw [frontier.materialize.dimensions]
  simp only [lift, bind_tc_ok]
  rw [worldRun]
  cases worldResult with
  | Err e =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, by dsimp [work]; rw [← extraValue]; omega⟩
  | Ok worlds =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨entryResult, entryRun, entryOutcome⟩ := add slots extra
    rw [entryRun]
    cases entryResult with
    | Err e =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      exact ⟨_, rfl, by dsimp [work]; rw [← extraValue]; omega⟩
    | Ok entries =>
      simp only [bind_tc_ok]
      obtain ⟨valueResult, valueRun, valueOutcome⟩ := Intuit.product worlds atoms core.num.Usize.MAX
      rw [valueRun]
      cases valueResult with
      | Err e =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        refine ⟨_, rfl, ?_⟩
        change Usize.max < worlds.val * atoms.val at valueOutcome
        dsimp [work]
        rw [← extraValue, ← worldOutcome]
        omega
      | Ok valuation =>
        simp only [bind_tc_ok]
        obtain ⟨firstResult, firstRun, firstOutcome⟩ := add worlds entries
        rw [firstRun]
        cases firstResult with
        | Err e =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨_, rfl, by dsimp [work]; rw [← extraValue, ← worldOutcome, ← entryOutcome]; omega⟩
        | Ok first =>
          simp only [bind_tc_ok]
          obtain ⟨secondResult, secondRun, secondOutcome⟩ := add first valuation
          rw [secondRun]
          cases secondResult with
          | Err e =>
            simp only [bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
            refine ⟨_, rfl, ?_⟩
            dsimp [work]
            rw [← extraValue, ← worldOutcome, ← entryOutcome, ← valueOutcome.1]
            omega
          | Ok second =>
            simp only [bind_tc_ok]
            obtain ⟨totalResult, totalRun, totalOutcome⟩ := add second known
            rw [totalRun]
            cases totalResult with
            | Err e =>
              simp only [bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from]
              refine ⟨_, rfl, ?_⟩
              dsimp [work]
              rw [← extraValue, ← worldOutcome, ← entryOutcome, ← valueOutcome.1]
              omega
            | Ok total =>
              simp only [bind_tc_ok]
              refine ⟨_, rfl, ?_, ?_, ?_, rfl, ?_⟩
              · exact worldOutcome.trans (congrArg (known.val + ·) extraValue)
              · exact entryOutcome.trans (congrArg (slots.val + ·) extraValue)
              · dsimp only
                rw [valueOutcome.1, worldOutcome, extraValue]
              · dsimp [work]
                rw [← extraValue, ← worldOutcome, ← entryOutcome, ← valueOutcome.1]
                omega

theorem dimensions_accept_iff (known slots atoms : Std.Usize) (pending : Bool) :
    (∃ layout, frontier.materialize.dimensions known slots atoms pending = ok (.Ok layout)) ↔
      work known.val slots.val atoms.val pending ≤ Usize.max := by
  obtain ⟨result, run, outcome⟩ := dimensions known slots atoms pending
  rw [run]
  cases result with
  | Err e => exact iff_of_false (by rintro ⟨_, h⟩; cases h) (Nat.not_le_of_gt outcome)
  | Ok layout =>
    have bound : layout.work.val ≤ Usize.max := by scalar_tac
    exact ⟨fun _ => outcome.work ▸ bound, fun _ => ⟨layout, rfl⟩⟩

theorem layout (witness : frontier.FrontierWitness)
    (source : witness.source.val < witness.subject.observation.reachability.rows.prefixes.val.length) :
    frontier.materialize.FrontierWitness.layout witness =
      frontier.materialize.dimensions
        (Slice.len witness.subject.observation.reachability.rows.prefixes)
        (Slice.len witness.subject.observation.reachability.rows.entries)
        witness.subject.observation.atoms
        (decide (¬(Intuit.Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted = true)) := by
  simp only [frontier.materialize.FrontierWitness.layout,
    presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
    rows.Rows.worlds, rows.Rows.impl.entries, presentation.Presentation.model,
    reachability.Reachability.impl.frame, model.Model.impl.atoms, rows.Rows.impl.prefixes,
    bind_tc_ok, slice_index _ witness.source ⟨0#usize, false⟩ source]

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.work' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.work

/-- info: 'Intuit.Frontier.Materialize.LayoutMatches' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.LayoutMatches

/-- info: 'Intuit.Frontier.Materialize.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.add

/-- info: 'Intuit.Frontier.Materialize.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.dimensions

/-- info: 'Intuit.Frontier.Materialize.dimensions_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.dimensions_accept_iff

/-- info: 'Intuit.Frontier.Materialize.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.layout
