import Intuit.Rup.Clear
import Intuit.Rup.Trail

/-! Positive assumptions form one fixed baseline for the entire leaf. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def seedCost (assumptions : Slice Bool) : ℕ → ℕ
  | 0 => 0
  | index + 1 => seedCost assumptions index + if assumptions.val.getD index false then 2 else 1

theorem seed_cost_mono (assumptions : Slice Bool) : Monotone (seedCost assumptions) := by
  apply monotone_nat_of_le_succ
  intro index
  simp only [seedCost]
  omega

def Seeded (count position : ℕ) (assumptions : Slice Bool) (storage : Assignments) : Prop :=
  ∀ index, index < count → storage.val.getD index none =
    if index < position then baseline assumptions index else none

theorem seeded_step (count position : ℕ) (assumptions : Slice Bool) (storage : Assignments)
    (seeded : Seeded count position assumptions storage)
    (active : position < count) (capacity : count ≤ storage.val.length) :
    Seeded count (position + 1) assumptions
      (if assumptions.val.getD position false then storage.setAtNat position (some true) else storage) := by
  intro index inside
  by_cases known : assumptions.val.getD position false = true
  · rw [if_pos known, point_value none storage position index (some true) (by omega)]
    by_cases same : position = index
    · subst index
      simp only [ite_true, Nat.lt_succ_self, baseline, known]
    · rw [if_neg same, seeded index inside]
      have equivalent : index < position + 1 ↔ index < position := by omega
      simp only [equivalent]
  · rw [if_neg known, seeded index inside]
    by_cases same : position = index
    · subst index
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, ite_true, ite_false, baseline, if_neg known]
    · have equivalent : index < position + 1 ↔ index < position := by omega
      simp only [equivalent]

theorem seed_loop (count : ℕ) (assumptions : Slice Bool) (storage : Assignments)
    (budget : error.Budget) (capacity : count ≤ storage.val.length)
    (vocabulary : assumptions.val.length ≤ count) (cleared : Seeded count 0 assumptions storage) :
    ∃ result afterStorage, rup.replay.initialize_loop assumptions storage budget 0#usize = ok (result, afterStorage) ∧
      Frame none storage afterStorage count ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < seedCost assumptions assumptions.val.length
      | .Ok next => next.used.val = 0 ∧
          next.budget.remaining.val + seedCost assumptions assumptions.val.length = budget.remaining.val ∧
          ∀ index, index < count → afterStorage.val.getD index none = baseline assumptions index := by
  unfold rup.replay.initialize_loop
  let inv := fun state : Assignments × error.Budget × Std.Usize =>
    state.2.2.val ≤ assumptions.val.length ∧
    state.2.1.remaining.val + seedCost assumptions state.2.2.val = budget.remaining.val ∧
    Frame none storage state.1 count ∧ Seeded count state.2.2.val assumptions state.1
  suffices result : ∃ output,
      loop (fun (storage, budget, atom) => rup.replay.initialize_loop.body assumptions storage budget atom)
        (storage, budget, 0#usize) = ok output ∧
      Frame none storage output.2 count ∧
      (match output.1 with
       | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < seedCost assumptions assumptions.val.length
       | .Ok next => next.used.val = 0 ∧
           next.budget.remaining.val + seedCost assumptions assumptions.val.length = budget.remaining.val ∧
           ∀ index, index < count → output.2.val.getD index none = baseline assumptions index) by
    obtain ⟨⟨result, afterStorage⟩, run, outcome⟩ := result
    exact ⟨result, afterStorage, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => assumptions.val.length - state.2.2.val)
  · rintro ⟨current, remaining, atom⟩ ⟨bounded, spent, framed, seeded⟩
    dsimp at bounded spent framed seeded ⊢
    rw [rup.replay.initialize_loop.body]
    by_cases atEnd : atom = Slice.len assumptions
    · simp only [atEnd, ite_true, spec_ok]
      have position : atom.val = assumptions.val.length := congrArg UScalar.val atEnd
      refine ⟨framed, rfl, by simpa only [position] using spent, ?_⟩
      intro index inside
      rw [seeded index inside, position]
      by_cases original : index < assumptions.val.length
      · rw [if_pos original]
      · rw [if_neg original]
        unfold baseline
        rw [List.getD, List.getElem?_eq_none (by omega)]
        rfl
    · have before : atom.val < assumptions.val.length := by
        have unequal : atom.val ≠ assumptions.val.length := by
          intro same
          exact atEnd (UScalar.eq_of_val_eq same)
        omega
      simp only [atEnd, ite_false]
      have restCost := seed_cost_mono assumptions (show atom.val + 1 ≤ assumptions.val.length by omega)
      have storageCapacity : count ≤ current.val.length := by rw [framed.1]; exact capacity
      have active : atom.val < count := by omega
      have point := seeded_step count atom.val assumptions current seeded active storageCapacity
      obtain ⟨result, charged, cost⟩ := spend remaining
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        refine ⟨framed, cost.1, ?_⟩
        simp only [seedCost] at restCost
        split at restCost <;> omega
      | Ok rest =>
        simp only []
        rw [slice_index assumptions atom false before]
        simp only [bind_tc_ok]
        obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := atom) (y := 1#usize) (by have := Slice.length_ineq assumptions; scalar_tac))
        have position : next.val = atom.val + 1 := by simpa using nextSpec
        by_cases known : assumptions.val.getD atom.val false = true
        · simp only [if_pos known] at point ⊢
          obtain ⟨result, charged, costNext⟩ := spend rest
          rw [charged]
          simp only [bind_tc_ok]
          cases result with
          | Err refusal =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, spec_ok]
            refine ⟨framed, costNext.1, ?_⟩
            simp only [seedCost, known, ite_true] at restCost
            omega
          | Ok finalBudget =>
            simp only []
            rw [slice_update current atom (some true) (by omega)]
            simp only [bind_tc_ok]
            rw [advanced]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, ?_, frame_trans framed (frame_point none current count atom.val (some true) active storageCapacity),
              by simpa only [position] using point⟩, by omega⟩
            rw [position, seedCost, if_pos known]
            omega
        · simp only [if_neg known] at point ⊢
          rw [advanced]
          simp only [bind_tc_ok, spec_ok]
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, ?_, framed, by simpa only [position] using point⟩, by omega⟩
          rw [position, seedCost, if_neg known]
          omega
  · exact ⟨Nat.zero_le _, by simp [seedCost], frame_refl .., cleared⟩

theorem initialize_run (count : Std.Usize) (assumptions : Slice Bool) (storage : Assignments)
    (budget : error.Budget) (capacity : count.val ≤ storage.val.length)
    (vocabulary : assumptions.val.length ≤ count.val) :
    ∃ result afterStorage, rup.replay.initialize count assumptions storage budget = ok (result, afterStorage) ∧
      Frame none storage afterStorage count.val ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧
          budget.remaining.val < count.val + seedCost assumptions assumptions.val.length
      | .Ok next => next.used.val = 0 ∧
          next.budget.remaining.val + count.val + seedCost assumptions assumptions.val.length = budget.remaining.val ∧
          ∀ index, index < count.val → afterStorage.val.getD index none = baseline assumptions index := by
  obtain ⟨result, clearedStorage, clearRun, clearFrame, clearResult⟩ := clear count storage budget capacity
  rw [rup.replay.initialize, clearRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, _, rfl, clearFrame, clearResult.1, by omega⟩
  | Ok rest =>
    have cleared : Seeded count.val 0 assumptions clearedStorage := by
      intro index inside
      simpa only [Nat.not_lt_zero, ite_false] using clearResult.2 index inside
    obtain ⟨result, afterStorage, seededRun, seedFrame, outcome⟩ := seed_loop count.val assumptions clearedStorage rest
      (by rw [clearFrame.1]; exact capacity) vocabulary cleared
    refine ⟨result, afterStorage, ?_, frame_trans clearFrame seedFrame, ?_⟩
    · exact seededRun
    · cases result with
      | Err refusal => exact ⟨outcome.1, by omega⟩
      | Ok next => exact ⟨outcome.1, by omega, outcome.2.2⟩

theorem initialized_assignment (count : ℕ) (assumptions : Slice Bool) (storage : Assignments)
    (vocabulary : assumptions.val.length ≤ count)
    (initialized : ∀ index, index < count → storage.val.getD index none = baseline assumptions index) :
    assignment count storage = baseline assumptions := by
  funext index
  unfold assignment
  split
  · exact initialized index ‹index < count›
  · unfold baseline
    rw [List.getD, List.getElem?_eq_none (by omega)]
    rfl

end Intuit.Rup

/-- info: 'Intuit.Rup.seed_cost_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.seed_cost_mono

/-- info: 'Intuit.Rup.seeded_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.seeded_step

/-- info: 'Intuit.Rup.seed_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.seed_loop

/-- info: 'Intuit.Rup.initialize_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.initialize_run

/-- info: 'Intuit.Rup.initialized_assignment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.initialized_assignment
