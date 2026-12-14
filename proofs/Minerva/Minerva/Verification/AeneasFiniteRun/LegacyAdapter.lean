import Minerva.Verification.AeneasFiniteRun.Core

set_option maxHeartbeats 200000
set_option maxRecDepth 8192

/- This adapter names the existing choice-backed loop. It is deliberately kept
   outside the strict core/examples/guards import path. Its footprint is an
   observed compatibility boundary, not a new production axiom allowance. -/
namespace Minerva.Verification.AeneasFiniteRun.LegacyAdapter

open _root_.Aeneas.Std
universe u v

theorem actual_loop_unfolds {S : Type u} {B : Type v}
    (body : S → Result (ControlFlow S B)) : Unfolds body (loop body) := by
  intro s
  have unfolded := loop.eq_1 body s
  cases step : body s with
  | ok flow =>
      cases flow <;> simpa only [step] using unfolded
  | fail error => simpa only [step] using unfolded
  | div => simpa only [step] using unfolded

theorem actual_loop_finite_run_sound {S : Type u} {B : Type v}
    {body : S → Result (ControlFlow S B)}
    {s : S} {trace : List (S × Result (ControlFlow S B))} {result : Result B}
    (run : FiniteRun body s trace result) : loop body s = result :=
  finite_run_sound (actual_loop_unfolds body) run

/--
info: 'Minerva.Verification.AeneasFiniteRun.LegacyAdapter.actual_loop_unfolds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.LegacyAdapter.actual_loop_unfolds

/--
info: 'Minerva.Verification.AeneasFiniteRun.LegacyAdapter.actual_loop_finite_run_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.AeneasFiniteRun.LegacyAdapter.actual_loop_finite_run_sound

end Minerva.Verification.AeneasFiniteRun.LegacyAdapter
