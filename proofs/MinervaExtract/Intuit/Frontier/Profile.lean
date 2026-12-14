import Intuit.Frontier.Capacity

/-! Successful profile checking identifies the proposed source, without searching for one. -/

namespace Intuit.Frontier.CheckedProfile

open Aeneas Aeneas.Std Result intuit

abbrev pending (Q : frontier.FrontierQuery) (source : Std.Usize) : Bool :=
  decide (¬(Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true)

def At (Q : frontier.FrontierQuery) (source : Std.Usize) (values : Slice Bool) : Prop :=
  Intuit.Frame.access Q.query.model.frame Q.query.world.val source.val = true ∧
    Scan.Atoms Q.query.model source.val values (pending Q source) ∧
    (pending Q source = false → Scan.Sealed Q.observation source.val)

def work (Q : frontier.FrontierQuery) (source : Std.Usize) : ℕ :=
  Q.query.model.atoms.val + if pending Q source then 0 else Q.observation.reachability.frame.worlds.val

def Outcome (Q : frontier.FrontierQuery) (source : Std.Usize) (values : Slice Bool)
    (budget : error.Budget) : core.result.Result (Option error.Budget) error.Refusal → Prop
  | .Err e => e = workRefusal ∧ ¬(At Q source values ∧ work Q source ≤ budget.remaining.val)
  | .Ok none => ¬At Q source values
  | .Ok (some rest) => At Q source values ∧ rest.remaining.val + work Q source = budget.remaining.val

theorem run (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (inside : source.val < Q.query.model.frame.worlds.val)
    (values : Slice Bool) (length : values.val.length = Q.query.model.atoms.val)
    (budget : error.Budget) :
    ∃ r, frontier.FrontierQuery.profile Q source values budget = ok r ∧ Outcome Q source values budget r := by
  have model : Intuit.Model.Valid Q.query.model := by rw [valid.model]; exact valid.observation.model
  have carrier : Q.query.model.frame.worlds = Q.observation.reachability.frame.worlds :=
    congrArg (fun M : intuit.model.Model => M.frame.worlds) valid.model
  have shape : Reachability.Shape Q.observation.reachability :=
    ⟨by have := congrArg (fun u : Std.Usize => u.val) valid.observation.built.worlds; simpa using this.symm,
      valid.observation.model.1.1⟩
  rw [frontier.FrontierQuery.profile,
    relates Q.query.model.frame Q.query.world source model.1.1 valid.query.subject.world inside]
  simp only [bind_tc_ok]
  cases reachable : Intuit.Frame.access Q.query.model.frame Q.query.world.val source.val with
  | false =>
    simp only [Intuit.Frame.access] at reachable
    simp only [reachable, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, fun h => Bool.false_ne_true (reachable.symm.trans h.1)⟩
  | true =>
    simp only [Intuit.Frame.access] at reachable
    simp only [reachable, ite_true, presentation.Presentation.impl.reachability,
      reachability.Reachability.impl.rows, rows.Rows.impl.prefixes, bind_tc_ok]
    have slot : source.val < Q.observation.reachability.rows.prefixes.val.length := by
      rw [shape.1, ← carrier]
      exact inside
    rw [slice_index Q.observation.reachability.rows.prefixes source ⟨0#usize, false⟩ slot]
    simp only [bind_tc_ok]
    obtain ⟨result, atomsRun, atomsChecked⟩ := Scan.atoms Q.query.model model.2.1 source inside values length
      (pending Q source) budget
    rw [atomsRun]
    simp only [bind_tc_ok]
    cases result with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
      refine ⟨_, rfl, atomsChecked.1, ?_⟩
      rintro ⟨_, sufficient⟩
      have := atomsChecked.2
      have : Q.query.model.atoms.val ≤ work Q source := Nat.le_add_right _ _
      omega
    | Ok pair =>
      rcases pair with ⟨compatible, rest⟩
      cases compatible with
      | false =>
        exact ⟨_, rfl, fun h => Bool.false_ne_true (atomsChecked.2.mpr h.2.1)⟩
      | true =>
        have atoms : Scan.Atoms Q.query.model source.val values (pending Q source) := atomsChecked.2.mp rfl
        have cost : rest.remaining.val + Q.query.model.atoms.val = budget.remaining.val := atomsChecked.1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        by_cases hp : pending Q source = true
        · have raw : ¬(Q.observation.reachability.rows.prefixes.val.getD source.val ⟨0#usize, false⟩).exhausted = true := of_decide_eq_true hp
          simp only [raw]
          exact ⟨_, rfl, ⟨reachable, atoms, by simp [hp]⟩, by simpa [work, hp] using cost⟩
        · have hp : pending Q source = false := Bool.eq_false_iff.mpr hp
          have raw : ¬¬(Q.observation.reachability.rows.prefixes.val.getD source.val ⟨0#usize, false⟩).exhausted = true := of_decide_eq_false hp
          simp only [raw, ite_false]
          obtain ⟨result, sealedRun, sealedChecked⟩ := Scan.sealed Q.observation shape source
            (by rw [← carrier]; exact inside) rest
          change ∃ r, (do
            let result ← frontier.sealed Q.observation source rest
            let branch ← core.result.Result.Insts.CoreOpsTry.branch result
            match branch with
            | .Continue pair =>
              if pair.1 then ok (core.result.Result.Ok (some pair.2)) else ok (core.result.Result.Ok none)
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Option error.Budget) (core.convert.FromSame error.Refusal) residual) = ok r ∧ _
          rw [sealedRun]
          simp only [bind_tc_ok]
          cases result with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
            refine ⟨_, rfl, sealedChecked.1, ?_⟩
            rintro ⟨_, sufficient⟩
            have := sealedChecked.2
            simp only [work, hp, Bool.false_eq_true, ite_false] at sufficient
            omega
          | Ok pair =>
            rcases pair with ⟨sealed, after⟩
            cases sealed with
            | false => exact ⟨_, rfl, fun h => Bool.false_ne_true (sealedChecked.2.mpr (h.2.2 hp))⟩
            | true =>
              refine ⟨_, rfl, ⟨reachable, atoms, fun _ => sealedChecked.2.mp rfl⟩, ?_⟩
              have := sealedChecked.1
              simp only [work, hp, Bool.false_eq_true, ite_false]
              omega

end Intuit.Frontier.CheckedProfile

/-- info: 'Intuit.Frontier.CheckedProfile.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CheckedProfile.pending

/-- info: 'Intuit.Frontier.CheckedProfile.At' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CheckedProfile.At

/-- info: 'Intuit.Frontier.CheckedProfile.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CheckedProfile.work

/-- info: 'Intuit.Frontier.CheckedProfile.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CheckedProfile.Outcome

/-- info: 'Intuit.Frontier.CheckedProfile.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CheckedProfile.run
