import Intuit.Rup.Buffer

/-! Every retry clears the active assignment region within its work envelope. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem clear (count : Std.Usize) (storage : Assignments) (budget : error.Budget)
    (capacity : count.val ≤ storage.val.length) :
    ∃ result afterStorage, rup.replay.clear count storage budget = ok (result, afterStorage) ∧
      Frame none storage afterStorage count.val ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < count.val
      | .Ok rest => rest.remaining.val + count.val = budget.remaining.val ∧
          ∀ index, index < count.val → afterStorage.val.getD index none = none := by
  unfold rup.replay.clear rup.replay.clear_loop
  let inv := fun state : Assignments × error.Budget × Std.Usize =>
    state.2.2.val ≤ count.val ∧ state.2.1.remaining.val + state.2.2.val = budget.remaining.val ∧
    Frame none storage state.1 count.val ∧
    ∀ index, index < state.2.2.val → state.1.val.getD index none = none
  suffices result : ∃ output,
      loop (fun (storage, budget, position) => rup.replay.clear_loop.body count storage budget position)
        (storage, budget, 0#usize) = ok output ∧
      Frame none storage output.2 count.val ∧
      (match output.1 with
       | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < count.val
       | .Ok rest => rest.remaining.val + count.val = budget.remaining.val ∧
           ∀ index, index < count.val → output.2.val.getD index none = none) by
    obtain ⟨⟨result, afterStorage⟩, run, outcome⟩ := result
    exact ⟨result, afterStorage, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => count.val - state.2.2.val)
  · rintro ⟨current, remaining, position⟩ ⟨bounded, spent, framed, cleared⟩
    dsimp at bounded spent framed cleared ⊢
    rw [rup.replay.clear_loop.body]
    by_cases inside : position < count
    · simp only [inside, ite_true]
      obtain ⟨result, charged, cost⟩ := spend remaining
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨framed, cost.1, by change position.val < count.val at inside; omega⟩
      | Ok rest =>
        have within : position.val < count.val := inside
        have storageBound : position.val < current.val.length := by rw [framed.1]; omega
        simp only [rup.replay.unassigned, bind_tc_ok]
        rw [slice_update current position none storageBound]
        simp only [bind_tc_ok]
        obtain ⟨next, advanced, positionNext⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have nextValue : next.val = position.val + 1 := by simpa using positionNext
        rw [advanced]
        simp only [bind_tc_ok, spec_ok]
        dsimp only [inv]
        refine ⟨⟨by omega, by omega,
          frame_trans framed (frame_point none current count.val position.val none within (by rw [framed.1]; exact capacity)),
          ?_⟩, by omega⟩
        intro index prior
        rw [point_value none current position.val index none storageBound]
        split
        · rfl
        · exact cleared index (by omega)
    · have atEnd : position.val = count.val := by change ¬position.val < count.val at inside; omega
      simp only [inside, ite_false, spec_ok]
      exact ⟨framed, by omega, fun index prior => cleared index (by omega)⟩
  · exact ⟨Nat.zero_le _, by simp, frame_refl .., by simp⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.clear
