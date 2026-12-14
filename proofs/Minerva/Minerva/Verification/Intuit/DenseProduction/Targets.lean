import Minerva.Verification.Intuit.DenseProduction.Plan

/-! The physical recorded-slot scan includes disabled and duplicate entries. -/

namespace Minerva.Verification.Intuit.DenseProduction

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open _root_.Intuit _root_.Intuit.Dense
open MinervaOrder.Intuitionistic.Finite

noncomputable def targetEntry (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (slots : Slice (Option Std.Usize)) (position : ℕ) : ℕ × Option Std.Usize := by
  classical
  exact match slots.val.getD position none with
  | none => (1, none)
  | some target =>
      if target.val < (Profile.worlds rows).val then
        (1 + Profile.work rows,
          if Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
            (Profile.rowProfile rows checked source) (Profile.rowProfile rows checked target)
          then none else some target)
      else (1, none)

noncomputable def targetPlan (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (slots : Slice (Option Std.Usize)) : ℕ × Option Std.Usize :=
  search (targetEntry rows checked source slots) slots.val.length 0

theorem targetEntry_bound (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (slots : Slice (Option Std.Usize)) (position : ℕ) :
    (targetEntry rows checked source slots position).1 ≤ 1 + Profile.work rows := by
  classical
  unfold targetEntry
  cases slots.val.getD position none <;> dsimp only
  · omega
  · split <;> dsimp only <;> omega

theorem targetPlan_bound (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (slots : Slice (Option Std.Usize)) :
    (targetPlan rows checked source slots).1 ≤ slots.val.length * (1 + Profile.work rows) :=
  search_bound _ _ _ _ (fun _ _ _ => targetEntry_bound rows checked source slots _)

theorem targetPlan_none_iff (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (slots : Slice (Option Std.Usize)) :
    (targetPlan rows checked source slots).2 = none ↔
      ∀ position < slots.val.length, ∀ target, slots.val.getD position none = some target →
        target.val < (Profile.worlds rows).val →
        Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
          (Profile.rowProfile rows checked source) (Profile.rowProfile rows checked target) := by
  classical
  rw [targetPlan, search_none_iff]
  simp only [Nat.zero_add, Nat.zero_le, true_implies]
  constructor
  · intro all position before target hit inside
    have absent := all position before
    simp only [targetEntry, hit, if_pos inside] at absent
    split at absent
    · assumption
    · cases absent
  · intro all position before
    cases hit : slots.val.getD position none with
    | none => simp only [targetEntry, hit]
    | some target =>
        by_cases inside : target.val < (Profile.worlds rows).val
        · simp only [targetEntry, hit, if_pos inside, if_pos (all position before target hit inside)]
        · simp only [targetEntry, hit, if_neg inside]

theorem targetPlan_some (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (source : Std.Usize)
    (slots : Slice (Option Std.Usize)) (target : Std.Usize)
    (chosen : (targetPlan rows checked source slots).2 = some target) :
    (∃ position < slots.val.length, slots.val.getD position none = some target) ∧
      target.val < (Profile.worlds rows).val ∧
      ¬Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
        (Profile.rowProfile rows checked source) (Profile.rowProfile rows checked target) := by
  classical
  obtain ⟨position, _, before, hit, _⟩ := search_some
    (targetEntry rows checked source slots) slots.val.length 0 target chosen
  cases slot : slots.val.getD position none with
  | none =>
      simp only [List.getD] at slot
      simp only [targetEntry, List.getD, slot, reduceCtorEq] at hit
  | some value =>
      simp only [List.getD] at slot
      by_cases inside : value.val < (Profile.worlds rows).val
      · by_cases includes : Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
            (Profile.rowProfile rows checked source) (Profile.rowProfile rows checked value)
        · simp only [targetEntry, List.getD, slot, if_pos inside, if_pos includes, reduceCtorEq] at hit
        · have same : value = target := by simpa only [targetEntry, List.getD, slot, if_pos inside, if_neg includes, Option.some.injEq] using hit
          subst value
          exact ⟨⟨position, by omega, slot⟩, inside, includes⟩
      · simp only [targetEntry, List.getD, slot, if_neg inside, reduceCtorEq] at hit

theorem targets_run (rows : dense.reconstruct.DenseRows)
    (matched : Matches (Profile.subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (sourceWorld : Std.Usize) (source : dense.access.DenseSignature)
    (sourceView : Profile.View rows sourceWorld source)
    (slots : Slice (Option Std.Usize)) (initial : error.Budget) :
    ∃ result, dense.production.targets rows source slots initial = ok result ∧
      Exact initial (targetPlan rows checked sourceWorld slots).1
        (targetPlan rows checked sourceWorld slots).2 result := by
  classical
  unfold dense.production.targets dense.production.targets_loop
  let entry := targetEntry rows checked sourceWorld slots
  let full := targetPlan rows checked sourceWorld slots
  let suffix := fun position => search entry (slots.val.length - position) position
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ slots.val.length ∧
    state.1.remaining.val + full.1 = initial.remaining.val + (suffix state.2.val).1 ∧
    full.2 = (suffix state.2.val).2
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => slots.val.length - state.2.val)
  · rintro ⟨budget, position⟩ ⟨bound, spent, answer⟩
    dsimp only at bound spent answer ⊢
    rw [dense.production.targets_loop.body]
    by_cases inside : position < Slice.len slots
    · have before : position.val < slots.val.length := inside
      have remainingCount : slots.val.length - position.val =
          (slots.val.length - (position.val + 1)) + 1 := by omega
      have suffixStep : suffix position.val =
          match (entry position.val).2 with
          | some value => ((entry position.val).1, some value)
          | none => ((entry position.val).1 + (suffix (position.val + 1)).1,
              (suffix (position.val + 1)).2) := by
        dsimp [suffix]
        rw [remainingCount, search]
        cases (entry position.val).2 <;> rfl
      have minCost : 1 ≤ (suffix position.val).1 := by
        have ge := search_cost_ge entry (slots.val.length - position.val) position.val (by omega)
        have one : 1 ≤ (entry position.val).1 := by
          dsimp [entry, targetEntry]
          cases slots.val.getD position.val none <;> dsimp only
          · exact le_rfl
          · split <;> dsimp only <;> omega
        exact le_trans one ge
      simp only [if_pos inside]
      obtain ⟨charged, chargeRun, cost⟩ := Intuit.spend budget
      rw [chargeRun]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases charged with
      | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok, Exact]
          change refusal = Intuit.workRefusal ∧ initial.remaining.val < full.1
          have empty : budget.remaining.val = 0 := cost.2
          exact ⟨cost.1, by omega⟩
      | Ok rest =>
          rw [Intuit.slice_index slots position none before]
          simp only [bind_tc_ok]
          have advance (remaining : error.Budget) (noAnswer : (entry position.val).2 = none)
              (entrySpent : remaining.remaining.val + (entry position.val).1 = budget.remaining.val) :
              (do
                let next ← position + 1#usize
                ok (cont (remaining, next) : ControlFlow (error.Budget × Std.Usize)
                  (core.result.Result (Option Std.Usize × error.Budget) error.Refusal))) ⦃ result =>
                  match result with
                  | done result => Exact initial full.1 full.2 result
                  | cont state => inv state ∧ slots.val.length - state.2.val < slots.val.length - position.val ⦄ := by
            obtain ⟨next, actual, nextSpec⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := position) (y := 1#usize)
                (by have := Slice.length_ineq slots; scalar_tac))
            have nextVal : next.val = position.val + 1 := by simpa using nextSpec
            rw [actual]
            simp only [bind_tc_ok, spec_ok]
            rw [noAnswer] at suffixStep
            dsimp only [inv]
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · rw [nextVal]
              have splitCost := congrArg (fun p : ℕ × Option Std.Usize => p.1) suffixStep
              dsimp only at splitCost
              omega
            · rw [nextVal]
              exact answer.trans (by simpa only [] using
                (congrArg (fun p : ℕ × Option Std.Usize => p.2) suffixStep))
          cases slot : slots.val.getD position.val none with
          | none =>
              simp only [List.getD] at slot
              have entryValue : entry position.val = (1, none) := by simp only [entry, targetEntry, List.getD, slot]
              apply spec_mono' (advance rest (by rw [entryValue]) (by rw [entryValue]; omega))
              intro result outcome
              cases result <;> exact outcome
          | some target =>
              simp only []
              simp only [List.getD] at slot
              obtain ⟨result, actual, outcome⟩ := Profile.budget_run rows matched checked storage target rest
              rw [actual]
              simp only [bind_tc_ok]
              cases result with
              | Err refusal =>
                  obtain ⟨refused, targetInside, short⟩ := outcome
                  have entryCost : (entry position.val).1 = 1 + Profile.work rows := by
                    simp only [entry, targetEntry, List.getD, slot, if_pos targetInside]
                  have lower := search_cost_ge entry (slots.val.length - position.val) position.val (by omega)
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from, bind_tc_ok, spec_ok, Exact]
                  change refusal = Intuit.workRefusal ∧ initial.remaining.val < full.1
                  have minimum : 1 + Profile.work rows ≤ (suffix position.val).1 := by
                    simpa only [entryCost] using lower
                  have chargedCost : rest.remaining.val + 1 = budget.remaining.val := cost
                  exact ⟨refused, by omega⟩
              | Ok pair =>
                  rcases pair with ⟨profile, remaining⟩
                  simp only [bind_tc_ok, uncurry_apply_pair]
                  cases profile with
                  | none =>
                      have entryValue : entry position.val = (1, none) := by
                        simp only [entry, targetEntry, List.getD, slot, if_neg (Nat.not_lt.mpr outcome.1)]
                      have noAnswer : (entry position.val).2 = none := by rw [entryValue]
                      have entrySpent : remaining.remaining.val + (entry position.val).1 = budget.remaining.val := by
                        rw [entryValue, outcome.2]; dsimp only; omega
                      apply spec_mono' (advance remaining noAnswer entrySpent)
                      intro result outcome
                      cases result <;> exact outcome
                  | some signature =>
                      obtain ⟨targetInside, targetView, profiledCost⟩ := outcome
                      simp only [dense.access.DenseSignature.impl.index, bind_tc_ok, lift]
                      have entryCost : (entry position.val).1 = 1 + Profile.work rows := by
                        simp only [entry, targetEntry, List.getD, slot, if_pos targetInside]
                      have included := Cases.profile_includes rows checked sourceWorld target source signature sourceView targetView
                      by_cases contains : source.index &&& signature.index = source.index
                      · have law := included.mpr contains
                        have noAnswer : (entry position.val).2 = none := by
                          simp only [entry, targetEntry, List.getD, slot, if_pos targetInside, if_pos law]
                        simp only [contains, bne_self_eq_false, Bool.false_eq_true, ite_false]
                        apply spec_mono' (advance remaining noAnswer (by rw [entryCost]; omega))
                        intro result outcome
                        cases result <;> exact outcome
                      · have law : ¬Signature.Includes (BoundaryCoverage.program (Profile.subject rows) checked)
                            (Profile.rowProfile rows checked sourceWorld) (Profile.rowProfile rows checked target) :=
                          fun contrary => contains (included.mp contrary)
                        have entryAnswer : (entry position.val).2 = some target := by
                          simp only [entry, targetEntry, List.getD, slot, if_pos targetInside, if_neg law]
                        have chosen := congrArg (fun p : ℕ × Option Std.Usize => p.2) suffixStep
                        have exactCost := congrArg (fun p : ℕ × Option Std.Usize => p.1) suffixStep
                        rw [entryAnswer] at chosen exactCost
                        dsimp only at chosen exactCost
                        simp only [contains, bne_iff_ne, ne_eq, not_false_eq_true, ite_true, spec_ok, Exact]
                        refine ⟨?_, ?_⟩
                        · exact (answer.trans chosen).symm
                        · change remaining.remaining.val + full.1 = initial.remaining.val
                          have finishedCost : (suffix position.val).1 = 1 + Profile.work rows := by
                            simpa only [entryCost] using exactCost
                          have chargedCost : rest.remaining.val + 1 = budget.remaining.val := cost
                          omega
    · have finished : position.val = slots.val.length := by
        change ¬position.val < slots.val.length at inside
        omega
      have suffixEnd : suffix position.val = (0, none) := by simp [suffix, finished, search]
      rw [suffixEnd] at spent answer
      simp only [if_neg inside, spec_ok, Exact]
      exact ⟨answer.symm, by dsimp only at spent; omega⟩
  · exact ⟨by simp, by simp [full, targetPlan, suffix, entry], by rfl⟩

end Minerva.Verification.Intuit.DenseProduction

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targetEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targetEntry

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targetPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targetPlan

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targetEntry_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targetEntry_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targetPlan_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targetPlan_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targetPlan_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targetPlan_none_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targetPlan_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targetPlan_some

/-- info: 'Minerva.Verification.Intuit.DenseProduction.targets_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.targets_run
