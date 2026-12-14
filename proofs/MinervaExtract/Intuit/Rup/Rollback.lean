import Intuit.Rup.Trail

/-! Successful rollback restores the baseline; refusal stays inside the active frame. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit MinervaOrder.Intuitionistic.Finite

theorem rollback (count : ℕ) (base : CNF.Rup.Partial) (initial : rup.replay.State)
    (storage : Assignments) (trail : Slice Std.Usize)
    (valid : Trail count base initial.used.val storage trail) :
    ∃ result afterStorage, rup.replay.rollback initial storage trail = ok (result, afterStorage) ∧
      Frame none storage afterStorage count ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ initial.budget.remaining.val < initial.used.val
      | .Ok next => next.used.val = 0 ∧
          next.budget.remaining.val + initial.used.val = initial.budget.remaining.val ∧
          Trail count base 0 afterStorage trail := by
  unfold rup.replay.rollback rup.replay.rollback_loop
  let inv := fun state : rup.replay.State × Assignments =>
    state.1.used.val ≤ initial.used.val ∧
    state.1.budget.remaining.val + initial.used.val = initial.budget.remaining.val + state.1.used.val ∧
    Trail count base state.1.used.val state.2 trail ∧ Frame none storage state.2 count
  suffices result : ∃ output,
      loop (fun (state, storage) => rup.replay.rollback_loop.body trail state storage)
        (initial, storage) = ok output ∧
      Frame none storage output.2 count ∧
      (match output.1 with
       | .Err refusal => refusal = workRefusal ∧ initial.budget.remaining.val < initial.used.val
       | .Ok next => next.used.val = 0 ∧
           next.budget.remaining.val + initial.used.val = initial.budget.remaining.val ∧
           Trail count base 0 output.2 trail) by
    obtain ⟨⟨result, afterStorage⟩, run, outcome⟩ := result
    exact ⟨result, afterStorage, run, outcome⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => state.1.used.val)
  · rintro ⟨state, current⟩ ⟨bounded, spent, live, framed⟩
    dsimp at bounded spent live framed ⊢
    rw [rup.replay.rollback_loop.body]
    by_cases nonempty : state.used > 0#usize
    · simp only [nonempty, ite_true]
      obtain ⟨result, charged, cost⟩ := spend state.budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨framed, cost.1, by change 0 < state.used.val at nonempty; omega⟩
      | Ok rest =>
        simp only []
        obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := state.used) (y := 1#usize) (by scalar_tac))
        have position : next.val + 1 = state.used.val := by
          have subtraction : next.val = state.used.val - 1 := by simpa using nextSpec.1
          change 0 < state.used.val at nonempty
          omega
        have prior : next.val < state.used.val := by omega
        have trailBound : next.val < trail.val.length := by have := live.bounded; have := live.capacity; omega
        obtain ⟨active, _, _⟩ := live.live next.val prior
        have storageBound : entry trail next.val < current.val.length := by have := live.assignments; omega
        rw [advanced]
        simp only [rup.replay.unassigned, bind_tc_ok]
        rw [slice_index trail next 0#usize trailBound]
        simp only [bind_tc_ok]
        rw [slice_update current (trail.val.getD next.val 0#usize) none storageBound]
        simp only [bind_tc_ok, spec_ok]
        dsimp only [inv]
        refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
        · exact trail_pop (position ▸ live)
        · exact frame_trans framed (frame_point none current count (entry trail next.val) none active live.assignments)
    · have empty : state.used.val = 0 := by change ¬0 < state.used.val at nonempty; omega
      simp only [nonempty, ite_false, spec_ok]
      exact ⟨framed, empty, by omega, empty ▸ live⟩
  · dsimp only [inv]
    exact ⟨le_rfl, rfl, valid, frame_refl ..⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.rollback
