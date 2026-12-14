import Minerva.Verification.StationAbsorption.FiniteExecution
import Minerva.Verification.AeneasFiniteRun.LegacyAdapter

set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option autoImplicit false

/- These statements name the existing choice-backed loop. Strict consumers do
   not import this leaf; body normalization does not qualify the loop itself. -/
namespace Minerva.Verification.StationAbsorption.LoopCompatibility
open Aeneas Aeneas.Std Result ControlFlow WP AeneasFiniteRun

theorem loop_from_finite_run
    {state : Station.State}
    {trace : List (Station.State × Result (ControlFlow Station.State (U64 × Station.SetModel)))}
    {outcome : Result (U64 × Station.SetModel)}
    (run : FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body state trace outcome) :
    minerva.metis.dot_set.station.StationDots.absorb_loop state = outcome := by
  change loop minerva.metis.dot_set.station.StationDots.absorb_loop.body state = outcome
  exact LegacyAdapter.actual_loop_finite_run_sound run

/-- The legacy loop postcondition obtained from a constructed complete run. -/
theorem post_from_finite_run (state : Station.State) (input : Station.Absorbable state) :
    minerva.metis.dot_set.station.StationDots.absorb_loop state
      ⦃ floor above =>
        let final : Station.State := { floor, above }
        Station.Canonical final ∧ Station.denote final = Station.denote state ∧
          state.floor.val ≤ final.floor.val ⦄ := by
  obtain ⟨trace, final, run, _, canonical, meaning, monotone⟩ := maintained_finite_normal state input
  rw [loop_from_finite_run run]
  exact ⟨canonical, meaning, monotone⟩

theorem absorb_from_finite_run
    {state : Station.State}
    {trace : List (Station.State × Result (ControlFlow Station.State (U64 × Station.SetModel)))}
    {outcome : Result (U64 × Station.SetModel)}
    (run : FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body state trace outcome) :
    minerva.metis.dot_set.station.StationDots.absorb state =
      match outcome with
      | .ok (floor, above) => .ok { floor, above }
      | .fail error => .fail error
      | .div => .div := by
  unfold minerva.metis.dot_set.station.StationDots.absorb
  rw [loop_from_finite_run run]
  cases outcome <;> rfl

end Minerva.Verification.StationAbsorption.LoopCompatibility

/-- info: 'Minerva.Verification.StationAbsorption.LoopCompatibility.loop_from_finite_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.LoopCompatibility.loop_from_finite_run

/-- info: 'Minerva.Verification.StationAbsorption.LoopCompatibility.post_from_finite_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.LoopCompatibility.post_from_finite_run

/-- info: 'Minerva.Verification.StationAbsorption.LoopCompatibility.absorb_from_finite_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.LoopCompatibility.absorb_from_finite_run
