import Intuit.Rup.Trail
import Intuit.Rup.Literal

/-! A transient assignment charges before writing either caller-owned buffer. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result WP intuit MinervaOrder.Intuitionistic.Finite

theorem assign_unset (state : rup.replay.State) (literal : cnf.Literal)
    (storage : Assignments) (trail : Slice Std.Usize)
    (variableBound : (indexOf literal).val < storage.val.length)
    (trailBound : state.used.val < trail.val.length) :
    ∃ result afterStorage afterTrail,
      rup.replay.assign_unset state literal storage trail = ok (result, afterStorage, afterTrail) ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ state.budget.remaining.val = 0 ∧
          afterStorage = storage ∧ afterTrail = trail
      | .Ok next => next.budget.remaining.val + 1 = state.budget.remaining.val ∧
          next.used.val = state.used.val + 1 ∧
          afterStorage = storage.setAtNat (indexOf literal).val (some (polarity literal)) ∧
          afterTrail = trail.setAtNat state.used.val (indexOf literal) := by
  obtain ⟨result, charged, cost⟩ := spend state.budget
  rw [rup.replay.assign_unset, charged]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, _, _, rfl, cost.1, cost.2, rfl, rfl⟩
  | Ok rest =>
    simp only [variable_run, bind_tc_ok]
    rw [slice_update trail state.used (indexOf literal) trailBound]
    simp only [polarity_run, bind_tc_ok]
    rw [slice_update storage (indexOf literal) (some (polarity literal)) variableBound]
    simp only [bind_tc_ok]
    have lengthBound := Slice.length_ineq trail
    obtain ⟨next, advanced, position⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := state.used) (y := 1#usize) (by scalar_tac))
    rw [advanced]
    simp only [bind_tc_ok]
    exact ⟨_, _, _, rfl, cost, by simpa using position, rfl, rfl⟩

theorem assign_trail {count : ℕ} {base : CNF.Rup.Partial}
    (state : rup.replay.State) (literal : cnf.Literal)
    (storage : Assignments) (trail : Slice Std.Usize)
    (valid : Trail count base state.used.val storage trail)
    (active : (indexOf literal).val < count)
    (unset : storage.val.getD (indexOf literal).val none = none) :
    ∃ result afterStorage afterTrail,
      rup.replay.assign_unset state literal storage trail = ok (result, afterStorage, afterTrail) ∧
      Frame none storage afterStorage count ∧ Frame 0#usize trail afterTrail count ∧
      match result with
      | .Err refusal => refusal = workRefusal ∧ state.budget.remaining.val = 0
      | .Ok next => next.budget.remaining.val + 1 = state.budget.remaining.val ∧
          Trail count base next.used.val afterStorage afterTrail ∧
          assignment count afterStorage = CNF.Rup.force (assignment count storage) (Cnf.decode literal) := by
  have room := trail_room valid (indexOf literal).val active unset
  obtain ⟨result, afterStorage, afterTrail, run, outcome⟩ := assign_unset state literal storage trail
    (by have := valid.assignments; omega) (by have := valid.capacity; omega)
  refine ⟨result, afterStorage, afterTrail, run, ?_⟩
  cases result with
  | Err refusal =>
    obtain ⟨refused, empty, rfl, rfl⟩ := outcome
    exact ⟨frame_refl .., frame_refl .., refused, empty⟩
  | Ok next =>
    obtain ⟨cost, used, rfl, rfl⟩ := outcome
    refine ⟨frame_point none storage count (indexOf literal).val (some (polarity literal)) active valid.assignments,
      frame_point 0#usize trail count state.used.val (indexOf literal) room valid.capacity,
      cost, ?_, literal_force count storage literal active valid.assignments⟩
    rw [used]
    exact trail_push valid (indexOf literal) (polarity literal) active unset

end Intuit.Rup

/-- info: 'Intuit.Rup.assign_unset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.assign_unset

/-- info: 'Intuit.Rup.assign_trail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.assign_trail
