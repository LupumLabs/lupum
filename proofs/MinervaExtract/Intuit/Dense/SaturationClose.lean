import Intuit.Dense.SaturationSweep

/-! Changing sweeps strictly increase the bounded removal count; the last sweep proves saturation. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def roundWork {layout : dense.DenseLayout} (basis : Basis layout) : ℕ :=
  1 + layout.signatures.val * sourceWork basis

def closeWork {layout : dense.DenseLayout} (basis : Basis layout) : ℕ :=
  (layout.signatures.val + 1) * roundWork basis

def Closed {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (scratch : Slice Bool) (initial : error.Budget)
    (pair : core.result.Result (Std.Usize × error.Budget) error.Refusal × Admission.Exclusions × Slice Bool) : Prop :=
  TableFrame storage pair.2.1 layout.signatures.val ∧
    Preserves scratch pair.2.2 0 layout.subject.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err refusal => Refused layout.subject.query.formula.nodes.val.length scratch.val.length initial (closeWork basis) refusal
    | .Ok (removed, rest) => Spent initial rest (closeWork basis) ∧
        ∃ state steps, Represents basis pair.2.1 state ∧
          Signature.Serial.Run basis.code (Signature.Serial.initial basis.code) steps state ∧
          removed.val = state.count ∧ Signature.Serial.Settled basis.code state

theorem close_run {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (represented : Represents basis storage (Signature.Serial.initial basis.code))
    (scratch : Slice Bool) (initial : error.Budget) :
    ∃ pair, dense.saturation.close layout storage scratch initial = ok pair ∧ Closed basis storage scratch initial pair := by
  have countBound (state : Signature.Serial.State basis.code) : state.count ≤ layout.signatures.val := by
    rw [basis.count]
    exact (Signature.Serial.count_bound basis.code state).trans (Signature.local_card_bound basis.code)
  let inv := fun current : Admission.Exclusions × Slice Bool × error.Budget × Std.Usize =>
    TableFrame storage current.1 layout.signatures.val ∧
      Preserves scratch current.2.1 0 layout.subject.query.formula.nodes.val.length ∧
      Spent initial current.2.2.1 (current.2.2.2.val * roundWork basis) ∧
      ∃ state steps, Represents basis current.1 state ∧
        Signature.Serial.Run basis.code (Signature.Serial.initial basis.code) steps state ∧ current.2.2.2.val = state.count
  simp only [dense.saturation.close, dense.saturation.close_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun current => layout.signatures.val - current.2.2.2.val)
  · rintro ⟨table, values, budget, removed⟩ ⟨tableFrame, scratchFrame, spent, state, steps, currentRepresents, path, counted⟩
    dsimp only [Prod.fst, Prod.snd] at tableFrame scratchFrame spent currentRepresents path counted ⊢
    have bounded : removed.val ≤ layout.signatures.val := by rw [counted]; exact countBound state
    have roundBound : removed.val * roundWork basis + roundWork basis ≤ closeWork basis := by
      unfold closeWork
      calc
        _ = (removed.val + 1) * roundWork basis := by simp only [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right bounded 1)
    simp only [dense.saturation.close_loop.body]
    obtain ⟨result, charged, charge⟩ := spend budget
    rw [charged]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, spec_ok]
      have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length budget 1 refusal :=
        Or.inl ⟨charge.1, by have := charge.2; omega⟩
      exact ⟨tableFrame, scratchFrame, refused_mono (refused_after spent refused) (by
        have : 1 ≤ roundWork basis := by unfold roundWork; omega
        omega)⟩
    | Ok chargedBudget =>
      simp only [bind_tc_ok]
      have chargedCost : Spent budget chargedBudget 1 := ⟨by omega, by omega⟩
      obtain ⟨⟨result, after, finalScratch⟩, swept, tableSafe, scratchSafe, outcome⟩ :=
        sweep_run basis table state currentRepresents values removed counted chargedBudget
      rw [swept]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length chargedBudget
            (layout.signatures.val * sourceWork basis) refusal := by simpa only [scratchFrame.1] using outcome
        have total := refused_after spent (refused_after chargedCost refused)
        exact ⟨table_frame_trans tableFrame tableSafe, preserves_trans scratchFrame scratchSafe,
          refused_mono total roundBound⟩
      | Ok pair =>
        rcases pair with ⟨next, rest⟩
        change WP.spec (if next = removed then ok (done (core.result.Result.Ok (E := error.Refusal) (removed, rest), after, finalScratch))
          else ok (cont (after, finalScratch, rest, next))) _
        obtain ⟨consumed, finalState, more, finalRepresents, nextPath, finalCount, settled⟩ := outcome
        have totalSpent : Spent initial rest (removed.val * roundWork basis + roundWork basis) :=
          spent_trans spent (spent_trans chargedCost consumed)
        have totalPath := Signature.Serial.run_trans basis.code path nextPath
        have counts := Signature.Serial.run_count basis.code nextPath
        by_cases same : next = removed
        · simp only [same, ite_true, spec_ok]
          have zero : more = 0 := by rw [same] at finalCount; omega
          exact ⟨table_frame_trans tableFrame tableSafe, preserves_trans scratchFrame scratchSafe,
            spent_mono totalSpent roundBound, finalState, steps + more, finalRepresents,
            totalPath, by simpa only [same] using finalCount, settled zero⟩
        · simp only [same, ite_false, spec_ok]
          have different : next.val ≠ removed.val := fun equal => same (UScalar.eq_of_val_eq equal)
          have progress : removed.val + 1 ≤ next.val := by omega
          have totalBound : removed.val * roundWork basis + roundWork basis ≤ next.val * roundWork basis := by
            calc
              _ = (removed.val + 1) * roundWork basis := by simp only [Nat.add_mul, Nat.one_mul]
              _ ≤ _ := Nat.mul_le_mul_right _ progress
          refine ⟨⟨table_frame_trans tableFrame tableSafe, preserves_trans scratchFrame scratchSafe,
            spent_mono totalSpent totalBound, finalState, steps + more, finalRepresents, totalPath, finalCount⟩, ?_⟩
          have nextBound : next.val ≤ layout.signatures.val := by rw [finalCount]; exact countBound finalState
          omega
  · exact ⟨table_frame_refl _ _, preserves_refl _ _ _, ⟨by simp, by simp⟩,
      Signature.Serial.initial basis.code, 0, represented, .nil _, rfl⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.close_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.close_run
