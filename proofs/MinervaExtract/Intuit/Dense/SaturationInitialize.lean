import Intuit.Dense.SaturationState

/-! Initialization clears exactly the affordable prefix before exposing any serial state. -/

namespace Intuit.Dense.Saturation

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def Initialized (required : ℕ) (storage : Admission.Exclusions) (initial : error.Budget)
    (pair : core.result.Result error.Budget error.Refusal × Admission.Exclusions) : Prop :=
  TableFrame storage pair.2 (min required initial.remaining.val) ∧
    (∀ i < min required initial.remaining.val, pair.2.val.getD i none = none) ∧
    match pair.1 with
    | .Err refusal => refusal = workRefusal ∧ initial.remaining.val < required
    | .Ok rest => rest.remaining.val + required = initial.remaining.val

theorem initialize_run (required : Std.Usize) (storage : Admission.Exclusions)
    (capacity : required.val ≤ storage.val.length) (initial : error.Budget) :
    ∃ pair, dense.saturation.initialize required storage initial = ok pair ∧
      Initialized required.val storage initial pair := by
  simp only [dense.saturation.initialize, dense.saturation.initialize_loop]
  let inv := fun state : Admission.Exclusions × error.Budget × Std.Usize =>
    state.2.2.val ≤ required.val ∧ TableFrame storage state.1 state.2.2.val ∧
      state.2.1.remaining.val + state.2.2.val = initial.remaining.val ∧
      ∀ i < state.2.2.val, state.1.val.getD i none = none
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => required.val - state.2.2.val)
  · rintro ⟨current, budget, position⟩ ⟨bound, preserved, accounted, cleared⟩
    dsimp only [Prod.fst, Prod.snd] at bound preserved accounted cleared ⊢
    simp only [dense.saturation.initialize_loop.body, UScalar.lt_equiv]
    by_cases inside : position.val < required.val
    · simp only [inside, ite_true]
      obtain ⟨result, charged, cost⟩ := spend budget
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        have stop : min required.val initial.remaining.val = position.val := by
          have := cost.2
          omega
        change Initialized required.val storage initial (.Err refusal, current)
        exact ⟨stop.symm ▸ preserved, stop.symm ▸ cleared, cost.1, by have := cost.2; omega⟩
      | Ok rest =>
        have fits : position.val < current.val.length := by rw [preserved.1]; omega
        obtain ⟨next, advanced, value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := required.hBounds; scalar_tac))
        have value : next.val = position.val + 1 := by simpa using value
        simp only [dense.saturation.empty_exclusion, bind_tc_ok, slice_update current position none fits,
          advanced, spec_ok]
        refine ⟨⟨by dsimp; omega, ?_, by dsimp; omega, ?_⟩, by omega⟩
        · change TableFrame storage (current.setAtNat position.val none) next.val
          rw [value]
          exact table_frame_update none (table_frame_mono preserved (by omega)) (by omega) fits
        · intro i before
          change (current.setAtNat position.val none).val.getD i none = none
          rw [table_value_update current position.val i none fits]
          split
          · rfl
          · exact cleared i (by dsimp at before; omega)
    · simp only [inside, ite_false, spec_ok]
      have finished : position.val = required.val := by omega
      have stop : min required.val initial.remaining.val = position.val := by omega
      change Initialized required.val storage initial (.Ok budget, current)
      exact ⟨stop.symm ▸ preserved, stop.symm ▸ cleared, by omega⟩
  · exact ⟨by simp, table_frame_refl _ _, by simp, fun _ impossible => by cases impossible⟩

end Intuit.Dense.Saturation

/-- info: 'Intuit.Dense.Saturation.initialize_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Saturation.initialize_run
