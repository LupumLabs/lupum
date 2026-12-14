import Minerva.Verification.VavTelescopeOwnedComposition

/-! Constructor-backed controls for complete actual owned-composition returns. -/

namespace Minerva.Verification.VavTelescopeOwnedCompositionExamples

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeOwnedComposition
open scoped Minerva.Verification.VavTelescopeComposeChargeContract

private def gamma : telescope.Context := ⟨⟨[.Length, .Vector 0#usize], by scalar_tac⟩⟩
private def delta : telescope.Context := ⟨⟨[.Length, .Vector 0#usize, .Vector 0#usize], by scalar_tac⟩⟩
private def booleanContext : telescope.Context := ⟨⟨[.Boolean], by scalar_tac⟩⟩
private def vector2 : alloc.vec.Vec Bool := ⟨[true, false], by scalar_tac⟩
private def identity : Substitution := ⟨gamma, gamma,
  ⟨[.Parameter 0#usize, .Parameter 1#usize], by scalar_tac⟩⟩
private def closed : Substitution := ⟨gamma, gamma,
  ⟨[.Literal (.Length 2#usize), .Literal (.Vector vector2)], by scalar_tac⟩⟩
private def duplicate : Substitution := ⟨gamma, delta,
  ⟨[.Parameter 0#usize, .Parameter 1#usize, .Parameter 1#usize], by scalar_tac⟩⟩
private def doubled : Substitution := ⟨gamma, delta,
  ⟨[.Literal (.Length 2#usize), .Literal (.Vector vector2), .Literal (.Vector vector2)], by scalar_tac⟩⟩
private def mismatched : Substitution := ⟨booleanContext, gamma, closed.terms⟩

private theorem gamma_formed : Vav.Telescope.Formed gamma := by
  intro index bound
  change index.val < 2 at bound
  have cases : index.val = 0 ∨ index.val = 1 := by omega
  rcases cases with one | two <;>
    simp [Vav.Telescope.FieldValid, gamma, *]

private theorem delta_formed : Vav.Telescope.Formed delta := by
  intro index bound
  change index.val < 3 at bound
  have cases : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases cases with one | two | three <;>
    simp [Vav.Telescope.FieldValid, delta, *]

private theorem identity_fits : Model.Fits gamma gamma identity.terms := by
  refine ⟨rfl, ?_⟩
  intro index bound
  change index.val < 2 at bound
  have cases : index.val = 0 ∨ index.val = 1 := by omega
  rcases cases with one | two <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.fieldType, Model.lengthTerm,
      identity, gamma, *]

private theorem closed_fits : Model.Fits gamma gamma closed.terms := by
  refine ⟨rfl, ?_⟩
  intro index bound
  change index.val < 2 at bound
  have cases : index.val = 0 ∨ index.val = 1 := by omega
  rcases cases with one | two <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.literalType, Model.lengthTerm,
      closed, gamma, vector2, alloc.vec.Vec.len, *]
  all_goals exact UScalar.eq_of_val_eq rfl

private theorem duplicate_fits : Model.Fits gamma delta duplicate.terms := by
  refine ⟨rfl, ?_⟩
  intro index bound
  change index.val < 3 at bound
  have cases : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases cases with one | two | three <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.fieldType, Model.lengthTerm,
      duplicate, gamma, delta, *]

private theorem doubled_fits : Model.Fits gamma delta doubled.terms := by
  refine ⟨rfl, ?_⟩
  intro index bound
  change index.val < 3 at bound
  have cases : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases cases with one | two | three <;>
    simp [Model.FieldFits, Model.infer, Model.expected, Model.literalType, Model.lengthTerm,
      doubled, gamma, delta, vector2, alloc.vec.Vec.len, *]
  all_goals exact UScalar.eq_of_val_eq rfl

theorem constructor_admitted_fixtures :
    admit_telescope gamma.fields = ok (.Ok gamma) ∧
      admit_telescope delta.fields = ok (.Ok delta) ∧
      admit_telescope_substitution gamma gamma identity.terms = ok (.Ok identity) ∧
      admit_telescope_substitution gamma gamma closed.terms = ok (.Ok closed) ∧
      admit_telescope_substitution gamma delta duplicate.terms = ok (.Ok duplicate) ∧
      admit_telescope_substitution gamma delta doubled.terms = ok (.Ok doubled) := by
  exact ⟨(Vav.Telescope.admit_iff gamma.fields gamma).mpr ⟨rfl, gamma_formed⟩,
    (Vav.Telescope.admit_iff delta.fields delta).mpr ⟨rfl, delta_formed⟩,
    (admission_iff gamma gamma gamma_formed identity.terms identity).mpr ⟨rfl, identity_fits⟩,
    (admission_iff gamma gamma gamma_formed closed.terms closed).mpr ⟨rfl, closed_fits⟩,
    (admission_iff gamma delta delta_formed duplicate.terms duplicate).mpr ⟨rfl, duplicate_fits⟩,
    (admission_iff gamma delta delta_formed doubled.terms doubled).mpr ⟨rfl, doubled_fits⟩⟩

private theorem identity_admitted : Model.Admitted identity :=
  (admitted gamma gamma gamma_formed gamma_formed identity.terms identity constructor_admitted_fixtures.2.2.1).2
private theorem closed_admitted : Model.Admitted closed :=
  (admitted gamma gamma gamma_formed gamma_formed closed.terms closed constructor_admitted_fixtures.2.2.2.1).2
private theorem duplicate_admitted : Model.Admitted duplicate :=
  (admitted gamma delta gamma_formed delta_formed duplicate.terms duplicate constructor_admitted_fixtures.2.2.2.2.1).2

private theorem first_composes : Model.Composes closed.terms identity.terms closed.terms := by
  refine ⟨rfl, ?_⟩
  intro index bound
  change index.val < 2 at bound
  have cases : index.val = 0 ∨ index.val = 1 := by omega
  rcases cases with one | two <;> simp [Model.replace, closed, *]

private theorem second_composes : Model.Composes duplicate.terms closed.terms doubled.terms := by
  refine ⟨rfl, ?_⟩
  intro index bound
  change index.val < 3 at bound
  have cases : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases cases with one | two | three <;> simp [Model.replace, duplicate, closed, doubled, *]

private theorem first_return (allowance remaining : Usize)
    (conserved : 2 + remaining.val = allowance.val) :
    successful (.compose closed : Joint identity closed) allowance remaining := by
  apply (successful_iff closed identity closed closed_admitted identity_admitted rfl allowance remaining).mpr
  exact ⟨rfl, rfl, first_composes, by simpa [outputCost, Model.prefixCost, Model.literalCost,
    Model.valueCost, closed, vector2] using conserved⟩

private theorem second_return (allowance remaining : Usize)
    (conserved : 4 + remaining.val = allowance.val) :
    successful (.compose duplicate : Joint closed doubled) allowance remaining := by
  apply (successful_iff duplicate closed doubled duplicate_admitted closed_admitted rfl allowance remaining).mpr
  exact ⟨rfl, rfl, second_composes, by simpa [outputCost, Model.prefixCost, Model.literalCost,
    Model.valueCost, doubled, vector2] using conserved⟩

private theorem second_refusal :
    compose_owned_telescope_substitution duplicate closed 3#usize =
      ok (.Err (closed, .Entries 2#usize 2#usize 1#usize)) := by
  have spent : Model.Spending doubled.terms.val Model.literalCost 3#usize doubled.terms.val.length
      (.Err (.Entries 2#usize 2#usize 1#usize)) := by
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, doubled, vector2]
    rfl
  have refused := composition_return_of_spending duplicate closed doubled rfl rfl rfl
    second_composes 3#usize (.Err (.Entries 2#usize 2#usize 1#usize)) spent
  exact (owned_refusal_iff duplicate closed closed 3#usize _).mpr ⟨rfl, refused⟩

theorem changing_output_owned_step :
    ∃ returned : compose_owned_telescope_substitution closed identity 2#usize = ok (.Ok closed),
    ∃ charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 2#usize = ok (.Ok 0#usize),
      (lift (ownedRecordStep closed identity closed 2#usize 0#usize returned charged)).length = 1 ∧
      identity ≠ closed ∧ Model.Admitted closed ∧ outputCost closed = 2 ∧
      ((0#usize).val : ℤ) - ((2#usize).val : ℤ) = -(outputCost closed : ℤ) := by
  have joint := first_return 2#usize 0#usize rfl
  have returned := (owned_success_iff closed identity closed 2#usize).mpr joint.1
  refine ⟨returned, joint.2, rfl, ?_, closed_admitted, rfl,
    (owned_accounting closed identity closed 2#usize 0#usize returned joint.2).2.2⟩
  intro same
  have terms := congrArg (fun map : Substitution => map.terms.val) same
  simp [identity, closed] at terms

theorem substituted_retained_map_rejected :
    compose_owned_telescope_substitution duplicate closed 3#usize =
      ok (.Err (closed, .Entries 2#usize 2#usize 1#usize)) ∧
      compose_owned_telescope_substitution duplicate closed 3#usize ≠
        ok (.Err (identity, .Entries 2#usize 2#usize 1#usize)) := by
  refine ⟨second_refusal, ?_⟩
  intro substituted
  have same := (owned_refusal_iff duplicate closed identity 3#usize _).mp substituted
  have terms := congrArg (fun map : Substitution => map.terms.val) same.1
  simp [identity, closed] at terms

theorem two_changing_outputs_budget_six :
    ∃ firstReturned : compose_owned_telescope_substitution closed identity 6#usize = ok (.Ok closed),
    ∃ firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 6#usize = ok (.Ok 4#usize),
    ∃ secondReturned : compose_owned_telescope_substitution duplicate closed 4#usize = ok (.Ok doubled),
    ∃ secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref doubled.terms) 4#usize = ok (.Ok 0#usize),
      (lift (ownedRecordTwo closed duplicate identity closed doubled 6#usize 4#usize 0#usize
        firstReturned firstCharge secondReturned secondCharge)).length = 2 ∧
      occurrences (erasePath (lift (ownedRecordTwo closed duplicate identity closed doubled 6#usize 4#usize 0#usize
        firstReturned firstCharge secondReturned secondCharge))) =
        [⟨identity, closed, .compose closed⟩, ⟨closed, doubled, .compose duplicate⟩] ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (ownedRecordTwo closed duplicate identity closed doubled 6#usize 4#usize 0#usize
          firstReturned firstCharge secondReturned secondCharge)) = -6 ∧
      Model.Admitted closed ∧ Model.Admitted doubled ∧
      doubled.source = gamma ∧ doubled.target = delta ∧
      outputCost closed + outputCost doubled + (0#usize).val = (6#usize).val := by
  have first := first_return 6#usize 4#usize rfl
  have second := second_return 4#usize 0#usize rfl
  have firstOwned := (owned_success_iff closed identity closed 6#usize).mpr first.1
  have secondOwned := (owned_success_iff duplicate closed doubled 4#usize).mpr second.1
  have admitted := owned_success_semantics duplicate closed doubled duplicate_admitted closed_admitted
    rfl 4#usize secondOwned
  have accounting := ownedRecordTwo_accounting closed duplicate identity closed doubled
    6#usize 4#usize 0#usize firstOwned first.2 secondOwned second.2
  refine ⟨firstOwned, first.2, secondOwned, second.2, rfl,
    ownedRecordTwo_trace closed duplicate identity closed doubled 6#usize 4#usize 0#usize
      firstOwned first.2 secondOwned second.2, ?_, closed_admitted, admitted.2.2.2.1,
    rfl, rfl, accounting.1⟩
  simpa [outputCost, Model.prefixCost, Model.literalCost, Model.valueCost, closed, doubled, vector2]
    using accounting.2

theorem budget_five_retains_actual_middle :
    compose_owned_telescope_substitution closed identity 5#usize = ok (.Ok closed) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 5#usize = ok (.Ok 3#usize) ∧
      compose_owned_telescope_substitution duplicate closed 3#usize =
        ok (.Err (closed, .Entries 2#usize 2#usize 1#usize)) ∧
      ∀ after remaining, ¬ successful (.compose duplicate : Joint closed after) 3#usize remaining := by
  have first := first_return 5#usize 3#usize rfl
  exact ⟨(owned_success_iff closed identity closed 5#usize).mpr first.1, first.2,
    second_refusal, (owned_refusal_no_success duplicate closed closed 3#usize _ second_refusal).2⟩

theorem context_refusal_precedes_entries (allowance : Usize) :
    compose_owned_telescope_substitution mismatched identity allowance = ok (.Err (identity, .Context)) ∧
      ∀ after remaining, ¬ successful (.compose mismatched : Joint identity after) allowance remaining := by
  have different : mismatched.source ≠ identity.target := by
    intro same
    have fields := congrArg (fun context : telescope.Context => context.fields.val) same
    simp [mismatched, identity, gamma, booleanContext] at fields
  have refused := owned_context_refusal mismatched identity allowance different
  exact ⟨refused, (owned_refusal_no_success mismatched identity identity allowance .Context refused).2⟩

end Minerva.Verification.VavTelescopeOwnedCompositionExamples

/-- info: 'Minerva.Verification.VavTelescopeOwnedCompositionExamples.constructor_admitted_fixtures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedCompositionExamples.constructor_admitted_fixtures

/-- info: 'Minerva.Verification.VavTelescopeOwnedCompositionExamples.changing_output_owned_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedCompositionExamples.changing_output_owned_step

/-- info: 'Minerva.Verification.VavTelescopeOwnedCompositionExamples.substituted_retained_map_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedCompositionExamples.substituted_retained_map_rejected

/-- info: 'Minerva.Verification.VavTelescopeOwnedCompositionExamples.two_changing_outputs_budget_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedCompositionExamples.two_changing_outputs_budget_six

/-- info: 'Minerva.Verification.VavTelescopeOwnedCompositionExamples.budget_five_retains_actual_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedCompositionExamples.budget_five_retains_actual_middle

/-- info: 'Minerva.Verification.VavTelescopeOwnedCompositionExamples.context_refusal_precedes_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedCompositionExamples.context_refusal_precedes_entries
