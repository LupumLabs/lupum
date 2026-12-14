import Minerva.Affect.DependentSequencing
import Minerva.Experiments.Navier.ModeEvolution

/-!
Use Minerva's existing supported sequencing, with its family/transport
premises intact. The continuation is indexed by the producer's actual support;
it is not forced to factor through a coefficient or closure observation.

The finite example is a solver-choice discriminator: two admitted returned
choices may have the same reported field view, but select different next
requests. These Booleans are a semantic control, not a CFD result or a new
interpretation of unrestricted dCBPV+.
-/

namespace Minerva.Navier.SupportedEvolution

open CategoryTheory MinervaOrder.RestrictedEvidence
open MinervaOrder.RestrictedEvidence.Worlds

abbrev Root : Finset Bool ⥤ Type := (Functor.const _).obj Unit
abbrev Choice : Root.Elements ⥤ Type := (Functor.const _).obj Bool

noncomputable def trial : Generated (finite_constant Unit) Choice :=
  Generated.ofSeed _ (fun _ _ => ({false, true} : Finset Bool))

noncomputable abbrev NextRequest : trial.support.Elements ⥤ Type := (Functor.const _).obj Nat

/-- Both choices deliberately expose the same coarse coefficient observation. -/
def fieldView (_ : Bool) : Nat := 0

/-- A computational discriminator is retained as data, not replaced by an
erased proof of equality of the coarse observations. -/
def nextDuration (choice : Bool) : Nat := if choice then 1 else 2

noncomputable def continuation : Generated trial.finite_support NextRequest :=
  Generated.ofSeed _ (fun _ returned => {nextDuration returned.2.val})

noncomputable def advanceThenSelect := trial.bind continuation

theorem trial_returns_both (world : Bool) :
    trial.computation.app ⟨{world}, ()⟩ = ({false, true} : Finset Bool) :=
  aggregate_singleton (finite_constant Unit) Choice
    (fun _ _ => ({false, true} : Finset Bool)) world ()

/-- The second computation reads the actual first returned support element. -/
theorem continuation_uses_actual_return (world : Bool)
    (returned : trial.support.obj {world}) :
    continuation.computation.app ⟨{world}, returned⟩ =
      {nextDuration returned.2.val} :=
  aggregate_singleton trial.finite_support NextRequest
    (fun _ returned => {nextDuration returned.2.val}) world returned

/-- Flattening preserves the complete first-and-second dependent prefix. -/
noncomputable def returnedSupport : advanceThenSelect.support ≅ continuation.support :=
  trial.bindSupportIso continuation

theorem equal_field_view_does_not_determine_next_request :
    fieldView false = fieldView true ∧ nextDuration false ≠ nextDuration true := by
  decide

/-- A subsequent exact ODE segment can depend on the retained discriminator,
even when both choices expose the same present field observation. -/
noncomputable def nextCoefficient (choice : Bool) : ℝ :=
  decay 1 (nextDuration choice : ℝ) 1

theorem equal_field_view_can_precede_different_mode_values :
    fieldView false = fieldView true ∧ nextCoefficient false ≠ nextCoefficient true := by
  constructor
  · rfl
  · apply ne_of_lt
    simp only [nextCoefficient, nextDuration, decay]
    norm_num


end Minerva.Navier.SupportedEvolution

/-- info: 'Minerva.Navier.SupportedEvolution.trial_returns_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.SupportedEvolution.trial_returns_both
/-- info: 'Minerva.Navier.SupportedEvolution.continuation_uses_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.SupportedEvolution.continuation_uses_actual_return
/-- info: 'Minerva.Navier.SupportedEvolution.returnedSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.SupportedEvolution.returnedSupport
/-- info: 'Minerva.Navier.SupportedEvolution.equal_field_view_does_not_determine_next_request' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Navier.SupportedEvolution.equal_field_view_does_not_determine_next_request
/-- info: 'Minerva.Navier.SupportedEvolution.equal_field_view_can_precede_different_mode_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.SupportedEvolution.equal_field_view_can_precede_different_mode_values
