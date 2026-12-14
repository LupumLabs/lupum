import Minerva.Verification.VavTelescopeIteration

/-! Constructor-backed controls for complete actual iteration returns. -/

namespace Minerva.Verification.VavTelescopeIterationExamples

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeOwnedComposition
open Minerva.Verification.VavTelescopeIteration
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


private theorem first_advance (allowance remaining position arrow : Usize)
    (conserved : 2 + remaining.val = allowance.val) :
    advance_telescope_substitution closed identity allowance position arrow = ok (closed, .Ok remaining) :=
  (advance_success_iff closed identity closed allowance position arrow remaining).mpr
    (first_return allowance remaining conserved)

private theorem second_advance (allowance remaining position arrow : Usize)
    (conserved : 4 + remaining.val = allowance.val) :
    advance_telescope_substitution duplicate closed allowance position arrow = ok (doubled, .Ok remaining) :=
  (advance_success_iff duplicate closed doubled allowance position arrow remaining).mpr
    (second_return allowance remaining conserved)

private theorem second_advance_refusal :
    advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize =
      ok (closed, .Err (.Composition 1#usize 11#usize (.Entries 2#usize 2#usize 1#usize))) := by
  rw [advance_return, second_refusal]

/-- Both edges, their exact occurrence trace and the integer debit come from actual returns. -/
theorem two_changing_outputs_budget_six :
    ∃ firstReturned : advance_telescope_substitution closed identity 6#usize 0#usize 7#usize =
      ok (closed, .Ok 4#usize),
    ∃ secondReturned : advance_telescope_substitution duplicate closed 4#usize 1#usize 11#usize =
      ok (doubled, .Ok 0#usize),
      (lift (advanceRecordTwo closed duplicate identity closed doubled
        6#usize 4#usize 0#usize 0#usize 7#usize 1#usize 11#usize
        firstReturned secondReturned)).length = 2 ∧
      occurrences (erasePath (lift (advanceRecordTwo closed duplicate identity closed doubled
        6#usize 4#usize 0#usize 0#usize 7#usize 1#usize 11#usize
        firstReturned secondReturned))) =
        [⟨identity, closed, .compose closed⟩, ⟨closed, doubled, .compose duplicate⟩] ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (advanceRecordTwo closed duplicate identity closed doubled
          6#usize 4#usize 0#usize 0#usize 7#usize 1#usize 11#usize
          firstReturned secondReturned)) = -6 ∧
      identity ≠ closed ∧ closed ≠ doubled ∧
      Model.Admitted closed ∧ Model.Admitted doubled ∧
      doubled.source = gamma ∧ doubled.target = delta ∧
      outputCost closed = 2 ∧ outputCost doubled = 4 ∧
      outputCost closed + outputCost doubled + (0#usize).val = (6#usize).val := by
  have first := first_advance 6#usize 4#usize 0#usize 7#usize rfl
  have second := second_advance 4#usize 0#usize 1#usize 11#usize rfl
  have admitted := advance_success_semantics duplicate closed doubled duplicate_admitted closed_admitted
    rfl 4#usize 1#usize 11#usize 0#usize second
  have accounting := advanceRecordTwo_accounting closed duplicate identity closed doubled
    6#usize 4#usize 0#usize 0#usize 7#usize 1#usize 11#usize first second
  refine ⟨first, second, rfl,
    advanceRecordTwo_trace closed duplicate identity closed doubled
      6#usize 4#usize 0#usize 0#usize 7#usize 1#usize 11#usize first second,
    ?_, ?_, ?_, closed_admitted, admitted.2.2.2.1, rfl, rfl, rfl, rfl, accounting.1⟩
  · simpa [outputCost, Model.prefixCost, Model.literalCost, Model.valueCost, closed, doubled, vector2]
      using accounting.2
  · intro same
    have terms := congrArg (fun map : Substitution => map.terms.val) same
    simp [identity, closed] at terms
  · intro same
    have terms := congrArg (fun map : Substitution => map.terms.val) same
    simp [closed, doubled] at terms

/-- The second composition refuses before charging and retains the first actual complete output. -/
theorem budget_five_retains_actual_middle :
    advance_telescope_substitution closed identity 5#usize 0#usize 7#usize = ok (closed, .Ok 3#usize) ∧
      advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize =
        ok (closed, .Err (.Composition 1#usize 11#usize (.Entries 2#usize 2#usize 1#usize))) ∧
      ∀ after remaining, advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize ≠
        ok (after, .Ok remaining) := by
  refine ⟨first_advance 5#usize 3#usize 0#usize 7#usize rfl, second_advance_refusal, ?_⟩
  intro after remaining accepted
  rw [second_advance_refusal] at accepted
  cases accepted

theorem successful_output_and_residual_substitution_rejected :
    advance_telescope_substitution closed identity 6#usize 0#usize 7#usize = ok (closed, .Ok 4#usize) ∧
      advance_telescope_substitution closed identity 6#usize 0#usize 7#usize ≠ ok (identity, .Ok 4#usize) ∧
      advance_telescope_substitution closed identity 6#usize 0#usize 7#usize ≠ ok (closed, .Ok 2#usize) := by
  have returned := first_advance 6#usize 4#usize 0#usize 7#usize rfl
  refine ⟨returned, ?_, ?_⟩
  · intro replaced
    rw [returned] at replaced
    have maps : closed = identity := (Prod.mk.inj (Result.ok.inj replaced)).1
    have terms := congrArg (fun map : Substitution => map.terms.val) maps
    simp [identity, closed] at terms
  · intro replaced
    rw [returned] at replaced
    have residuals : (4#usize : Usize) = 2#usize :=
      core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj replaced)).2
    have values := congrArg UScalar.val residuals
    contradiction

theorem refusal_map_and_wrapper_substitution_rejected :
    advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize ≠
        ok (identity, .Err (.Composition 1#usize 11#usize (.Entries 2#usize 2#usize 1#usize))) ∧
      advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize ≠
        ok (closed, .Err (.Composition 0#usize 11#usize (.Entries 2#usize 2#usize 1#usize))) ∧
      advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize ≠
        ok (closed, .Err (.Composition 1#usize 7#usize (.Entries 2#usize 2#usize 1#usize))) ∧
      advance_telescope_substitution duplicate closed 3#usize 1#usize 11#usize ≠
        ok (closed, .Err (.Composition 1#usize 11#usize (.Entries 2#usize 2#usize 0#usize))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro replaced
    rw [second_advance_refusal] at replaced
    have maps : closed = identity := (Prod.mk.inj (Result.ok.inj replaced)).1
    have terms := congrArg (fun map : Substitution => map.terms.val) maps
    simp [identity, closed] at terms
  all_goals
    intro replaced
    rw [second_advance_refusal] at replaced
    have errors := core.result.Result.Err.inj (Prod.mk.inj (Result.ok.inj replaced)).2
    simp only [quiver_error.InterpretError.Composition.injEq,
      telescope.substitution.ExpansionError.Entries.injEq] at errors
    simp_all

private theorem boolean_formed : Vav.Telescope.Formed booleanContext := by
  intro index bound
  change index.val < 1 at bound
  have zero : index.val = 0 := by omega
  simp [Vav.Telescope.FieldValid, booleanContext, zero]

private theorem mismatched_admitted : Model.Admitted mismatched := by
  have fits : Model.Fits booleanContext gamma mismatched.terms := by
    refine ⟨rfl, ?_⟩
    intro index bound
    change index.val < 2 at bound
    have cases : index.val = 0 ∨ index.val = 1 := by omega
    rcases cases with one | two <;>
      simp [Model.FieldFits, Model.infer, Model.expected, Model.literalType, Model.lengthTerm,
        mismatched, closed, gamma, vector2, alloc.vec.Vec.len, *]
    all_goals exact UScalar.eq_of_val_eq rfl
  exact (admitted booleanContext gamma boolean_formed gamma_formed mismatched.terms mismatched
    ((admission_iff booleanContext gamma gamma_formed mismatched.terms mismatched).mpr ⟨rfl, fits⟩)).2

theorem context_refusal_precedes_entries (allowance : Usize) :
    Model.Admitted mismatched ∧ Model.Admitted identity ∧
      advance_telescope_substitution mismatched identity allowance 0#usize 7#usize =
      ok (identity, .Err (.Composition 0#usize 7#usize .Context)) ∧
      advance_telescope_substitution mismatched identity 0#usize 0#usize 7#usize =
        ok (identity, .Err (.Composition 0#usize 7#usize .Context)) ∧
      ∀ after remaining, advance_telescope_substitution mismatched identity allowance 0#usize 7#usize ≠
        ok (after, .Ok remaining) := by
  have different : mismatched.source ≠ identity.target := by
    intro same
    have fields := congrArg (fun context : telescope.Context => context.fields.val) same
    simp [mismatched, identity, gamma, booleanContext] at fields
  have refused := advance_context_refusal mismatched identity allowance 0#usize 7#usize different
  refine ⟨mismatched_admitted, identity_admitted, refused, advance_context_refusal mismatched identity 0#usize 0#usize 7#usize different, ?_⟩
  intro after remaining accepted
  rw [refused] at accepted
  cases accepted

/-- A hypothetical debit of composition's preflight residual would reject this exact affordable call. -/
theorem original_allowance_excludes_repeated_preflight_debit :
    advance_telescope_substitution closed identity 2#usize 0#usize 7#usize = ok (closed, .Ok 0#usize) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref closed.terms) 0#usize =
        ok (.Err (.Entries 1#usize 2#usize 0#usize)) := by
  refine ⟨first_advance 2#usize 0#usize 0#usize 7#usize rfl, ?_⟩
  apply (Minerva.Verification.VavTelescopeCharging.charge_literal_entries_iff _ _ _).mpr
  simp [Model.Spending, Model.prefixCost, Model.literalCost, Model.valueCost, closed, vector2, alloc.vec.Vec.deref]
  rfl

private def emptyContext : telescope.Context := ⟨⟨[], by scalar_tac⟩⟩
private def empty : Substitution := ⟨emptyContext, emptyContext, ⟨[], by scalar_tac⟩⟩
private def scalarContext : telescope.Context := ⟨⟨[.Length], by scalar_tac⟩⟩
private def scalar : Substitution := ⟨scalarContext, scalarContext,
  ⟨[.Literal (.Length core.num.Usize.MAX)], by scalar_tac⟩⟩

private theorem empty_admitted : Model.Admitted empty := by
  have formed : Vav.Telescope.Formed emptyContext := by
    intro index bound
    change index.val < 0 at bound
    omega
  have fits : Model.Fits emptyContext emptyContext empty.terms := by
    refine ⟨rfl, ?_⟩
    intro index bound
    change index.val < 0 at bound
    omega
  exact (admitted emptyContext emptyContext formed formed empty.terms empty
    ((admission_iff emptyContext emptyContext formed empty.terms empty).mpr ⟨rfl, fits⟩)).2

private theorem scalar_admitted : Model.Admitted scalar := by
  have formed : Vav.Telescope.Formed scalarContext := by
    intro index bound
    change index.val < 1 at bound
    have zero : index.val = 0 := by omega
    simp [Vav.Telescope.FieldValid, scalarContext, zero]
  have fits : Model.Fits scalarContext scalarContext scalar.terms := by
    refine ⟨rfl, ?_⟩
    intro index bound
    change index.val < 1 at bound
    have zero : index.val = 0 := by omega
    simp [Model.FieldFits, Model.infer, Model.expected, Model.literalType, scalar, scalarContext, zero]
  exact (admitted scalarContext scalarContext formed formed scalar.terms scalar
    ((admission_iff scalarContext scalarContext formed scalar.terms scalar).mpr ⟨rfl, fits⟩)).2

private theorem empty_advance (allowance : Usize) :
    advance_telescope_substitution empty empty allowance 0#usize 7#usize = ok (empty, .Ok allowance) := by
  apply (advance_success_iff empty empty empty allowance 0#usize 7#usize allowance).mpr
  apply (successful_iff empty empty empty empty_admitted empty_admitted rfl allowance allowance).mpr
  refine ⟨rfl, rfl, ⟨rfl, ?_⟩, ?_⟩
  · intro index bound
    change index.val < 0 at bound
    omega
  · simp [outputCost, Model.prefixCost, empty]

private theorem scalar_advance (allowance : Usize) :
    advance_telescope_substitution scalar scalar allowance 0#usize 7#usize = ok (scalar, .Ok allowance) := by
  apply (advance_success_iff scalar scalar scalar allowance 0#usize 7#usize allowance).mpr
  apply (successful_iff scalar scalar scalar scalar_admitted scalar_admitted rfl allowance allowance).mpr
  refine ⟨rfl, rfl, ⟨rfl, ?_⟩, ?_⟩
  · intro index bound
    change index.val < 1 at bound
    have zero : index.val = 0 := by omega
    simp [Model.replace, scalar, zero]
  · simp [outputCost, Model.prefixCost, Model.literalCost, Model.valueCost, scalar]

/-- Empty terms and a maximum-size scalar cost no vector entries at either allowance boundary. -/
theorem zero_cost_empty_and_scalar_boundaries :
    Model.Admitted empty ∧ Model.Admitted scalar ∧
      advance_telescope_substitution empty empty 0#usize 0#usize 7#usize = ok (empty, .Ok 0#usize) ∧
      advance_telescope_substitution empty empty core.num.Usize.MAX 0#usize 7#usize =
        ok (empty, .Ok core.num.Usize.MAX) ∧
      advance_telescope_substitution scalar scalar 0#usize 0#usize 7#usize = ok (scalar, .Ok 0#usize) ∧
      advance_telescope_substitution scalar scalar core.num.Usize.MAX 0#usize 7#usize =
        ok (scalar, .Ok core.num.Usize.MAX) ∧
      outputCost empty = 0 ∧ outputCost scalar = 0 :=
  ⟨empty_admitted, scalar_admitted, empty_advance 0#usize, empty_advance core.num.Usize.MAX,
    scalar_advance 0#usize, scalar_advance core.num.Usize.MAX, rfl, rfl⟩

end Minerva.Verification.VavTelescopeIterationExamples

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.constructor_admitted_fixtures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.constructor_admitted_fixtures

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.two_changing_outputs_budget_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.two_changing_outputs_budget_six

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.budget_five_retains_actual_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.budget_five_retains_actual_middle

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.successful_output_and_residual_substitution_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.successful_output_and_residual_substitution_rejected

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.refusal_map_and_wrapper_substitution_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.refusal_map_and_wrapper_substitution_rejected

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.context_refusal_precedes_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.context_refusal_precedes_entries

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.original_allowance_excludes_repeated_preflight_debit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.original_allowance_excludes_repeated_preflight_debit

/-- info: 'Minerva.Verification.VavTelescopeIterationExamples.zero_cost_empty_and_scalar_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIterationExamples.zero_cost_empty_and_scalar_boundaries
