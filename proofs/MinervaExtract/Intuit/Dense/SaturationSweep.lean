import Intuit.Dense.SaturationStep

/-! Only an unchanged sweep retains every earlier support check through its endpoint. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite
open Exclusions

def SweepOutcome {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (state : Signature.Serial.State basis.code) (scratch : Slice Bool) (initial : error.Budget)
    (pair : core.result.Result (Std.Usize × error.Budget) error.Refusal × Admission.Exclusions × Slice Bool) : Prop :=
  TableFrame storage pair.2.1 layout.signatures.val ∧
    Preserves scratch pair.2.2 0 layout.subject.query.formula.nodes.val.length ∧
    match pair.1 with
    | .Err refusal => Refused layout.subject.query.formula.nodes.val.length scratch.val.length initial
        (layout.signatures.val * sourceWork basis) refusal
    | .Ok (removed, rest) => Spent initial rest (layout.signatures.val * sourceWork basis) ∧
        ∃ final steps, Represents basis pair.2.1 final ∧ Signature.Serial.Run basis.code state steps final ∧
          removed.val = final.count ∧ (steps = 0 → Signature.Serial.Settled basis.code final)

theorem sweep_run {layout : dense.DenseLayout} (basis : Basis layout) (storage : Admission.Exclusions)
    (state : Signature.Serial.State basis.code) (represented : Represents basis storage state)
    (scratch : Slice Bool) (removed : Std.Usize) (counted : removed.val = state.count) (initial : error.Budget) :
    ∃ pair, dense.saturation.sweep layout storage scratch removed initial = ok pair ∧
      SweepOutcome basis storage state scratch initial pair := by
  let inv := fun current : Std.Usize × Admission.Exclusions × Slice Bool × Std.Usize × error.Budget =>
    current.1.val ≤ layout.signatures.val ∧ TableFrame storage current.2.1 layout.signatures.val ∧
      Preserves scratch current.2.2.1 0 layout.subject.query.formula.nodes.val.length ∧
      Spent initial current.2.2.2.2 (current.1.val * sourceWork basis) ∧
      ∃ currentState steps, Represents basis current.2.1 currentState ∧
        Signature.Serial.Run basis.code state steps currentState ∧ current.2.2.2.1.val = currentState.count ∧
        (steps = 0 → ∀ i, i.val < current.1.val → StableSlot basis current.2.1 i)
  simp only [dense.saturation.sweep, dense.saturation.sweep_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun current => layout.signatures.val - current.1.val)
  · rintro ⟨position, table, values, count, budget⟩
      ⟨bounded, tableFrame, scratchFrame, spent, currentState, steps, currentRepresents, path, currentCount, stable⟩
    dsimp only [Prod.fst, Prod.snd] at bounded tableFrame scratchFrame spent currentRepresents path currentCount stable ⊢
    change WP.spec (sweepBody layout position table values count budget) _
    by_cases inside : position.val < layout.signatures.val
    · obtain ⟨step, actual, outcome⟩ := source_step basis table currentState currentRepresents
        position count inside currentCount values budget
      rw [actual]
      simp only [spec_ok]
      have costBound : position.val * sourceWork basis + sourceWork basis ≤ layout.signatures.val * sourceWork basis := by
        calc
          _ = (position.val + 1) * sourceWork basis := by simp only [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.mul_le_mul_right _ inside
      cases step with
      | cont current =>
        rcases current with ⟨next, after, finalScratch, removed, rest⟩
        obtain ⟨advanced, tableSafe, scratchSafe, consumed, finalState, more, finalRepresents, nextPath, finalCount, unchanged⟩ := outcome
        have totalSpent : Spent initial rest (next.val * sourceWork basis) := by
          rw [advanced, Nat.add_mul, Nat.one_mul]
          exact spent_trans spent consumed
        refine ⟨⟨by dsimp; omega, table_frame_trans tableFrame tableSafe,
          preserves_trans scratchFrame scratchSafe, totalSpent, finalState, steps + more,
          finalRepresents, Signature.Serial.run_trans basis.code path nextPath, finalCount.symm, ?_⟩, by dsimp; omega⟩
        intro zero i before
        have firstZero : steps = 0 := by omega
        have nextZero : more = 0 := by omega
        obtain ⟨sameTable, currentStable⟩ := unchanged nextZero
        rw [sameTable]
        by_cases earlier : i.val < position.val
        · exact stable firstZero i earlier
        · have same : i = ⟨position.val, inside⟩ := by
            apply Fin.ext
            change i.val = position.val
            dsimp at before
            omega
          simpa only [same] using currentStable
      | done pair =>
        rcases pair with ⟨result, after, finalScratch⟩
        obtain ⟨rfl, scratchSafe, outcome⟩ := outcome
        refine ⟨tableFrame, preserves_trans scratchFrame scratchSafe, ?_⟩
        cases result with
        | Err refusal =>
          have refused : Refused layout.subject.query.formula.nodes.val.length scratch.val.length budget (sourceWork basis) refusal := by
            simpa only [scratchFrame.1] using outcome
          exact refused_mono (refused_after spent refused) costBound
        | Ok pair => exact False.elim outcome
    · have finished : position.val = layout.signatures.val := by omega
      simp only [sweepBody, dense.saturation.sweep_loop.body, Access.signature_selection, inside, ite_false, bind_tc_ok, spec_ok]
      refine ⟨tableFrame, scratchFrame, by simpa only [finished] using spent,
        currentState, steps, currentRepresents, path, currentCount, ?_⟩
      intro unchanged
      exact stable_settled currentRepresents (fun i => stable unchanged i (by rw [finished]; exact i.isLt))
  · exact ⟨by simp, table_frame_refl _ _, preserves_refl _ _ _, ⟨by simp, by simp⟩,
      state, 0, represented, .nil state, counted, fun _ _ impossible => by cases impossible⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.sweep_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.sweep_run
