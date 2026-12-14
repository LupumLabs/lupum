import Minerva.Verification.VavTelescopeComposeChargeContract

/-! Concrete admitted changing-output controls for the joint function contract. -/

namespace Minerva.Verification.VavTelescopeComposeChargeContract.Controls

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeCharging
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

theorem changing_output_exact_exhaustion :
    compose_telescope_substitution closed identity 2#usize = ok (.Ok closed) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 2#usize = ok (.Ok 0#usize) ∧
      identity ≠ closed ∧ outputCost closed = 2 := by
  have returned := first_return 2#usize 0#usize rfl
  refine ⟨returned.1, returned.2, ?_, rfl⟩
  intro same
  have terms := congrArg (fun map : Substitution => map.terms.val) same
  simp [identity, closed] at terms

theorem two_changing_outputs_budget_six :
    ∃ firstCompose : compose_telescope_substitution closed identity 6#usize = ok (.Ok closed),
    ∃ firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 6#usize = ok (.Ok 4#usize),
    ∃ secondCompose : compose_telescope_substitution duplicate closed 4#usize = ok (.Ok doubled),
    ∃ secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref doubled.terms) 4#usize = ok (.Ok 0#usize),
      (lift (recordTwo closed duplicate identity closed doubled 6#usize 4#usize 0#usize
        firstCompose firstCharge secondCompose secondCharge)).length = 2 ∧
      occurrences (erasePath (lift (recordTwo closed duplicate identity closed doubled 6#usize 4#usize 0#usize
        firstCompose firstCharge secondCompose secondCharge))) =
        [⟨identity, closed, .compose closed⟩, ⟨closed, doubled, .compose duplicate⟩] ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (recordTwo closed duplicate identity closed doubled 6#usize 4#usize 0#usize
          firstCompose firstCharge secondCompose secondCharge)) = -6 ∧
      Model.Admitted closed ∧ Model.Admitted doubled ∧ doubled.terms.val.length = 3 := by
  have first := first_return 6#usize 4#usize rfl
  have second := second_return 4#usize 0#usize rfl
  have semantics := recordTwo_semantics closed duplicate identity closed doubled
    closed_admitted duplicate_admitted identity_admitted rfl rfl 6#usize 4#usize 0#usize
    first.1 first.2 second.1 second.2
  refine ⟨first.1, first.2, second.1, second.2, rfl,
    recordTwo_trace closed duplicate identity closed doubled 6#usize 4#usize 0#usize
      first.1 first.2 second.1 second.2, ?_, semantics.1, semantics.2.1, rfl⟩
  rw [recordTwo_observation]
  rfl

theorem budget_five_second_complete_refusal :
    compose_telescope_substitution closed identity 5#usize = ok (.Ok closed) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 5#usize = ok (.Ok 3#usize) ∧
      compose_telescope_substitution duplicate closed 3#usize =
        ok (.Err (.Entries 2#usize 2#usize 1#usize)) ∧
      ∀ after remaining, ¬ successful (.compose duplicate : Joint closed after) 3#usize remaining := by
  have first := first_return 5#usize 3#usize rfl
  have spent : Model.Spending doubled.terms.val Model.literalCost 3#usize doubled.terms.val.length
      (.Err (.Entries 2#usize 2#usize 1#usize)) := by
    simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, doubled, vector2]
    rfl
  have refused := composition_return_of_spending duplicate closed doubled rfl rfl rfl
    second_composes 3#usize (.Err (.Entries 2#usize 2#usize 1#usize)) spent
  exact ⟨first.1, first.2, refused, composition_refusal_no_success duplicate closed 3#usize _ refused⟩

/-- The compose root discards this preflight-style residual; reusing it double-debits. -/
theorem preflight_residual_double_debit_rejected :
    compose_telescope_substitution closed identity 2#usize = ok (.Ok closed) ∧
      Model.Spending closed.terms.val Model.literalCost 2#usize closed.terms.val.length (.Ok 0#usize) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 2#usize = ok (.Ok 0#usize) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 0#usize =
        ok (.Err (.Entries 1#usize 2#usize 0#usize)) := by
  have returned := first_return 2#usize 0#usize rfl
  refine ⟨returned.1, rfl, returned.2, ?_⟩
  rw [charge_literal_entries_iff]
  simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, closed, vector2, alloc.vec.Vec.deref]
  exact UScalar.eq_of_val_eq rfl

theorem intermediate_contact_cannot_be_replaced :
    (¬ successful (.compose duplicate : Joint identity doubled) 4#usize 0#usize) ∧
      (¬ successful (.compose duplicate : Joint closed doubled) 4#usize 2#usize) := by
  constructor
  · intro returned
    have composed := (successful_semantics duplicate identity doubled duplicate_admitted identity_admitted rfl
      4#usize 0#usize returned).2.2.1
    have selected := composed.field 0#usize (by change (0 : Nat) < 3; decide)
    simp [Model.replace, duplicate, identity, doubled] at selected
  · intro returned
    have conservation := (successful_conservation duplicate closed doubled 4#usize 2#usize returned).1
    norm_num [outputCost, Model.prefixCost, Model.literalCost, Model.valueCost, doubled, vector2] at conservation

theorem context_refusal_precedes_entries (allowance : Usize) :
    compose_telescope_substitution mismatched identity allowance = ok (.Err .Context) ∧
      ∀ after remaining, ¬ successful (.compose mismatched : Joint identity after) allowance remaining := by
  have different : mismatched.source ≠ identity.target := by
    intro same
    have fields := congrArg (fun context : telescope.Context => context.fields.val) same
    simp [mismatched, identity, gamma, booleanContext] at fields
  have refused := composition_context_refusal mismatched identity allowance different
  exact ⟨refused, composition_refusal_no_success mismatched identity allowance _ refused⟩

end Minerva.Verification.VavTelescopeComposeChargeContract.Controls

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.constructor_admitted_fixtures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.constructor_admitted_fixtures

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.changing_output_exact_exhaustion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.changing_output_exact_exhaustion

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.two_changing_outputs_budget_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.two_changing_outputs_budget_six

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.budget_five_second_complete_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.budget_five_second_complete_refusal

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.preflight_residual_double_debit_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.preflight_residual_double_debit_rejected

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.intermediate_contact_cannot_be_replaced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.intermediate_contact_cannot_be_replaced

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Controls.context_refusal_precedes_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Controls.context_refusal_precedes_entries
