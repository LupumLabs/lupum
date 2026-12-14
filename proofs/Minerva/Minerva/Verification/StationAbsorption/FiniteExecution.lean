import Station.Proofs
import Minerva.Verification.AeneasFiniteRun.Core

set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option autoImplicit false

namespace Minerva.Verification.StationAbsorption
open Aeneas Aeneas.Std Result ControlFlow AeneasFiniteRun

/-- Construct a complete normal execution, counting its final body call. -/
theorem maintained_finite_normal (state : Station.State)
    (input : Station.Absorbable state) :
    ∃ trace, ∃ final : Station.State,
      FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body state trace (.ok (final.floor, final.above)) ∧
      trace.length ≤ state.above.entries.length + 1 ∧
      Station.Canonical final ∧ Station.denote final = Station.denote state ∧
      state.floor.val ≤ final.floor.val := by
  generalize count : state.above.entries.length = n
  induction n using Nat.strong_induction_on generalizing state with
  | h n ih =>
      obtain ⟨flow, bodyEq, bodyPost⟩ := Station.absorb_body_normal_cases state input
      cases flow with
      | done terminal =>
          rcases terminal with ⟨floor, above⟩
          refine ⟨[(state, .ok (.done (floor, above)))], { floor, above },
            .done bodyEq, ?_, bodyPost⟩
          simp only [List.length_cons, List.length_nil]
          omega
      | cont next =>
          rcases bodyPost with ⟨nextInput, meaning, floorStep, decrease⟩
          obtain ⟨trace, final, run, bound, canonical, finalMeaning, finalFloor⟩ :=
            ih next.above.entries.length (count ▸ decrease) next nextInput rfl
          refine ⟨(state, .ok (.cont next)) :: trace, final,
            .continued bodyEq run, ?_, canonical,
            finalMeaning.trans meaning, floorStep.trans finalFloor⟩
          rw [List.length_cons]
          omega

/-- Any supplied execution from an Absorbable input has the same postcondition. -/
theorem maintained_finite_post (state : Station.State)
    (input : Station.Absorbable state)
    {trace : List (Station.State × Result (ControlFlow Station.State
      (U64 × Station.SetModel)))} {outcome : Result (U64 × Station.SetModel)}
    (run : FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body state trace outcome) :
    ∃ final : Station.State, outcome = .ok (final.floor, final.above) ∧
      trace.length ≤ state.above.entries.length + 1 ∧
      Station.Canonical final ∧ Station.denote final = Station.denote state ∧
      state.floor.val ≤ final.floor.val := by
  induction run with
  | done bodyEq =>
      obtain ⟨flow, actualEq, post⟩ := Station.absorb_body_normal_cases _ input
      rw [bodyEq] at actualEq
      cases actualEq
      exact ⟨_, rfl, by simp only [List.length_cons, List.length_nil]; omega, post⟩
  | failed bodyEq =>
      obtain ⟨flow, actualEq, _⟩ := Station.absorb_body_normal_cases _ input
      rw [bodyEq] at actualEq
      cases actualEq
  | continued bodyEq _ ih =>
      obtain ⟨flow, actualEq, post⟩ := Station.absorb_body_normal_cases _ input
      rw [bodyEq] at actualEq
      cases actualEq
      rcases post with ⟨nextInput, meaning, floorStep, decrease⟩
      obtain ⟨final, outcomeEq, bound, canonical, finalMeaning, finalFloor⟩ := ih nextInput
      refine ⟨final, outcomeEq, ?_, canonical,
        finalMeaning.trans meaning, floorStep.trans finalFloor⟩
      rw [List.length_cons]
      omega

/-- info: 'Minerva.Verification.StationAbsorption.maintained_finite_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.maintained_finite_normal
/-- info: 'Minerva.Verification.StationAbsorption.maintained_finite_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.maintained_finite_post

end Minerva.Verification.StationAbsorption
