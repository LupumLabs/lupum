import Intuit.Dense.ReconstructBasis

/-! Exhausted implications inspect every future under one owned allowance. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result ControlFlow WP intuit

theorem future_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (ordinal world left right : Std.Usize) (values : Slice Bool) (budget : error.Budget)
    (nodeBound : ordinal.val < implications selected.layout.subject)
    (hw : world.val < (frame selected).worlds.val)
    (hl : (left.val + 1) * (frame selected).worlds.val ≤ values.val.length)
    (hr : (right.val + 1) * (frame selected).worlds.val ≤ values.val.length) :
    ∃ result, dense.reconstruct.exhausted_implication selected ordinal world left right values budget = ok result ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ budget.remaining.val < (frame selected).worlds.val
      | .Ok (flag, rest) =>
        rest.remaining.val + (frame selected).worlds.val = budget.remaining.val ∧
        (flag = true ↔ ∀ v, v < (frame selected).worlds.val →
          FutureLaw selected values ordinal.val world.val left.val right.val v) := by
  let inv := fun p : error.Budget × Bool × Std.Usize × Std.Usize =>
    p.2.2.2.val ≤ (frame selected).worlds.val ∧
    p.1.remaining.val + p.2.2.2.val = budget.remaining.val ∧
    p.2.2.1.val = pendingBefore selected p.2.2.2.val ∧
    (p.2.1 = true ↔ ∀ v, v < p.2.2.2.val →
      FutureLaw selected values ordinal.val world.val left.val right.val v)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => (frame selected).worlds.val - p.2.2.2.val)
  · rintro ⟨remaining, flag, pending, future⟩ ⟨hi, hb, hp, hf⟩
    dsimp at hi hb hp hf ⊢
    rw [dense.reconstruct.exhausted_implication_loop.body]
    by_cases hlt : future.val < (frame selected).worlds.val
    · have more : future < (frame selected).worlds := hlt
      simp only [more, ite_true]
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨spent.1, by omega⟩
      | Ok rest =>
        have headerInside : future.val < (headers selected).val.length := by
          rw [headers_length selected checked]; exact hlt
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          slice_index (headers selected) future ⟨0#usize, true⟩ headerInside]
        rw [boundary_run selected valid ordinal future pending headerInside nodeBound hp]
        simp only [bind_tc_ok, uncurry_apply_pair]
        rw [relates (frame selected) world future checked.observation.model.1.1 hw hlt]
        simp only [bind_tc_ok]
        have hli : left.val * (frame selected).worlds.val + future.val < values.val.length := by nlinarith
        have hri : right.val * (frame selected).worlds.val + future.val < values.val.length := by nlinarith
        have pendingBound : pending.val < Usize.max := by
          have prefixBound := List.countP_le_length (p := isPending) (l := (headers selected).val.take future.val)
          rw [List.length_take] at prefixBound
          have upper : (frame selected).worlds.val ≤ Usize.max := by scalar_tac
          dsimp [pendingBefore] at hp
          omega
        obtain ⟨nextPending, pendingRun, pendingValue⟩ :=
          advance_pending ((headers selected).val.getD future.val ⟨0#usize, true⟩) pending pendingBound
        obtain ⟨nextFuture, futureRun, futureValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := future) (y := 1#usize) (by scalar_tac))
        have nextValue : nextFuture.val = future.val + 1 := by simpa using futureValue
        simp only [matrix_index_bind values (frame selected).worlds left future hli,
          matrix_index_bind values (frame selected).worlds right future hri]
        cases ha : (frame selected).access.val.getD (world.val * (frame selected).worlds.val + future.val) false <;>
          cases hlv : values.val.getD (left.val * (frame selected).worlds.val + future.val) false <;>
          cases hrv : values.val.getD (right.val * (frame selected).worlds.val + future.val) false <;>
          cases hc : ((headers selected).val.getD future.val ⟨0#usize, true⟩).exhausted <;>
          cases hv : pendingBit selected ordinal.val future.val <;>
          simp only [Bool.false_eq_true, Bool.false_or, Bool.true_or, ite_true, ite_false,
            bind_tc_ok, pendingRun, futureRun, spec_ok]
        all_goals
          dsimp only [inv]
          refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
          · rw [nextValue, pending_succ selected future.val headerInside, pendingValue, hp]
          · rw [nextValue, forall_succ, ←hf]
            simp only [FutureLaw, ha, hlv, hrv, hc, hv, Bool.false_eq_true,
              Bool.true_eq_false, true_implies, false_implies, and_true, and_false,
              iff_self]
    · have outside : ¬future < (frame selected).worlds := hlt
      have last : future.val = (frame selected).worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      exact ⟨by omega, by simpa only [last] using hf⟩
  · exact ⟨by simp, by simp, by simp [pendingBefore], by simp⟩

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.future_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.future_run
