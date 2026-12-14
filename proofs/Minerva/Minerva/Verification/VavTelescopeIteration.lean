import Minerva.Verification.VavTelescopeOwnedComposition

/-! Complete returns of the actual generated iteration helper.
Caller selection, native ownership, cleanup and the full fold remain separate. -/

namespace Minerva.Verification.VavTelescopeIteration

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeOwnedComposition
open scoped Minerva.Verification.VavTelescopeComposeChargeContract

abbrev ContextualError := quiver_error.InterpretError

/-- Both calls use the entry allowance; only normal channels return a map. -/
theorem advance_return (generator before : Substitution)
    (allowance position arrow : Usize) :
    advance_telescope_substitution generator before allowance position arrow =
      match compose_owned_telescope_substitution generator before allowance with
      | ok (.Err (retained, source)) =>
        ok (retained, .Err (.Composition position arrow source))
      | ok (.Ok after) =>
        match quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance with
        | ok (.Ok remaining) => ok (after, .Ok remaining)
        | ok (.Err source) => ok (after, .Err (.Composition position arrow source))
        | fail error => fail error
        | div => div
      | fail error => fail error
      | div => div := by
  unfold advance_telescope_substitution quiver_iteration.advance
    compose_owned_telescope_substitution telescope.substitution.Substitution.impl.terms
  cases composedRun : quiver_composition.compose_owned generator before allowance with
  | ok returned =>
    cases returned with
    | Ok after =>
      simp only []
      cases chargedRun : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance with
      | ok charged => cases charged <;> simp_all
      | fail error => simp_all
      | div => simp_all
    | Err retained => cases retained; simp_all
  | fail error => simp_all
  | div => simp_all

/-- One actual return supplies the complete output and both callee equations. -/
theorem advance_success_iff (generator before after : Substitution)
    (allowance position arrow remaining : Usize) :
    advance_telescope_substitution generator before allowance position arrow = ok (after, .Ok remaining) ↔
      successful (.compose generator : Joint before after) allowance remaining := by
  rw [advance_return]
  simp only [successful]
  rw [← owned_success_iff]
  cases composedRun : compose_owned_telescope_substitution generator before allowance with
  | ok returned =>
    cases returned with
    | Ok actual =>
      simp only []
      cases chargedRun : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref actual.terms) allowance with
      | ok charged =>
        cases charged <;> simp_all [eq_comm, and_comm]
        intro same
        subst after
        simp only [← chargedRun]
        simp
      | fail error =>
        simp_all
        intro same
        subst after
        simp_all
      | div =>
        simp_all
        intro same
        subst after
        simp_all
    | Err retained => cases retained; simp_all
  | fail error => simp_all
  | div => simp_all

/-- Refusal retains the original map or the actual successful composition output. -/
theorem advance_refusal_iff (generator before current : Substitution)
    (allowance position arrow : Usize) (error : ContextualError) :
    advance_telescope_substitution generator before allowance position arrow = ok (current, .Err error) ↔
      (∃ source, current = before ∧
        compose_telescope_substitution generator before allowance = ok (.Err source) ∧
        error = .Composition position arrow source) ∨
      (∃ source, compose_telescope_substitution generator before allowance = ok (.Ok current) ∧
        quiver_charging.charge_literal_entries (alloc.vec.Vec.deref current.terms) allowance = ok (.Err source) ∧
        error = .Composition position arrow source) := by
  rw [advance_return, owned_return]
  cases composedRun : compose_telescope_substitution generator before allowance with
  | ok returned =>
    cases returned with
    | Ok after =>
      simp only []
      cases chargedRun : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance with
      | ok charged =>
        cases charged <;> simp_all [eq_comm, and_comm]
        intro same
        subst current
        simp only [← chargedRun]
        simp [eq_comm]
      | fail error =>
        simp_all
        intro same
        subst current
        simp_all
      | div =>
        simp_all
        intro same
        subst current
        simp_all
    | Err source => simp_all [eq_comm, and_comm]
  | fail error => simp_all
  | div => simp_all

theorem advance_no_wrong_quiv (generator before current : Substitution)
    (allowance position arrow : Usize) :
    advance_telescope_substitution generator before allowance position arrow ≠
      ok (current, .Err .WrongQuiv) := by
  intro refused
  have impossible := (advance_refusal_iff generator before current allowance position arrow .WrongQuiv).mp refused
  simp at impossible

theorem advance_fail_iff (generator before : Substitution)
    (allowance position arrow : Usize) (error : Aeneas.Std.Error) :
    advance_telescope_substitution generator before allowance position arrow = fail error ↔
      compose_telescope_substitution generator before allowance = fail error ∨
      ∃ after, compose_telescope_substitution generator before allowance = ok (.Ok after) ∧
        quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = fail error := by
  rw [advance_return, owned_return]
  cases composedRun : compose_telescope_substitution generator before allowance with
  | ok returned =>
    cases returned with
    | Ok after =>
      simp only []
      cases chargedRun : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance with
      | ok charged => cases charged <;> simp_all
      | fail failure => simp_all
      | div => simp_all
    | Err source => simp_all
  | fail failure => simp_all
  | div => simp_all

theorem advance_div_iff (generator before : Substitution)
    (allowance position arrow : Usize) :
    advance_telescope_substitution generator before allowance position arrow = div ↔
      compose_telescope_substitution generator before allowance = div ∨
      ∃ after, compose_telescope_substitution generator before allowance = ok (.Ok after) ∧
        quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = div := by
  rw [advance_return, owned_return]
  cases composedRun : compose_telescope_substitution generator before allowance with
  | ok returned =>
    cases returned with
    | Ok after =>
      simp only []
      cases chargedRun : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance with
      | ok charged => cases charged <;> simp_all
      | fail failure => simp_all
      | div => simp_all
    | Err source => simp_all
  | fail failure => simp_all
  | div => simp_all

/-- Affordability established by admitted composition excludes a second typed refusal. -/
theorem admitted_charge_no_refusal (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance : Usize)
    (composed : compose_telescope_substitution generator before allowance = ok (.Ok after)) :
    ∀ error, quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance ≠ ok (.Err error) := by
  obtain ⟨remaining, joint⟩ :=
    (success_domain_iff generator before after generatorAdmitted beforeAdmitted sameContext allowance).mpr composed
  intro error refused
  rw [joint.2] at refused
  cases refused

theorem admitted_refusal_iff (generator before current : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance position arrow : Usize)
    (error : ContextualError) :
    advance_telescope_substitution generator before allowance position arrow = ok (current, .Err error) ↔
      ∃ source, current = before ∧
        compose_telescope_substitution generator before allowance = ok (.Err source) ∧
        error = .Composition position arrow source := by
  rw [advance_refusal_iff]
  constructor
  · intro refused
    rcases refused with first | ⟨source, composed, charged, _⟩
    · exact first
    · exact False.elim (admitted_charge_no_refusal generator before current
        generatorAdmitted beforeAdmitted sameContext allowance composed source charged)
  · exact Or.inl

theorem advance_context_refusal (generator before : Substitution)
    (allowance position arrow : Usize) (different : generator.source ≠ before.target) :
    advance_telescope_substitution generator before allowance position arrow =
      ok (before, .Err (.Composition position arrow .Context)) := by
  rw [advance_return, owned_context_refusal generator before allowance different]

theorem advance_success_semantics (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance position arrow remaining : Usize)
    (returned : advance_telescope_substitution generator before allowance position arrow = ok (after, .Ok remaining)) :
    after.source = before.source ∧ after.target = generator.target ∧
      Model.Composes generator.terms before.terms after.terms ∧ Model.Admitted after ∧
      outputCost after ≤ allowance.val ∧ outputCost after + remaining.val = allowance.val :=
  successful_semantics generator before after generatorAdmitted beforeAdmitted sameContext allowance remaining
    ((advance_success_iff generator before after allowance position arrow remaining).mp returned)

/-- The receipt is extracted from one actual helper return. -/
def advanceRecordStep (generator before after : Substitution)
    (allowance position arrow remaining : Usize)
    (returned : advance_telescope_substitution generator before allowance position arrow = ok (after, .Ok remaining)) :
    Execution (system (fun _ : Substitution => Usize) successful)
      (configuration before allowance) (configuration after remaining) :=
  let joint := (advance_success_iff generator before after allowance position arrow remaining).mp returned
  recordStep generator before after allowance remaining joint.1 joint.2

theorem advanceRecordStep_lift (generator before after : Substitution)
    (allowance position arrow remaining : Usize)
    (returned : advance_telescope_substitution generator before allowance position arrow = ok (after, .Ok remaining)) :
    lift (advanceRecordStep generator before after allowance position arrow remaining returned) =
      (jointEdge generator before after allowance remaining
        ((advance_success_iff generator before after allowance position arrow remaining).mp returned).1
        ((advance_success_iff generator before after allowance position arrow remaining).mp returned).2).toPath := rfl

theorem advance_accounting (generator before after : Substitution)
    (allowance position arrow remaining : Usize)
    (returned : advance_telescope_substitution generator before allowance position arrow = ok (after, .Ok remaining)) :
    outputCost after + remaining.val = allowance.val ∧
      remaining.val = allowance.val - outputCost after ∧
      (remaining.val : ℤ) - (allowance.val : ℤ) = -(outputCost after : ℤ) := by
  have joint := (advance_success_iff generator before after allowance position arrow remaining).mp returned
  exact ⟨(successful_conservation generator before after allowance remaining joint).1,
    (successful_conservation generator before after allowance remaining joint).2,
    successful_delta generator before after allowance remaining joint⟩

/-- The second call consumes the first actual complete map and residual. -/
def advanceRecordTwo (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining firstPosition firstArrow secondPosition secondArrow : Usize)
    (firstReturned : advance_telescope_substitution firstGenerator before allowance firstPosition firstArrow = ok (middle, .Ok intermediate))
    (secondReturned : advance_telescope_substitution secondGenerator middle intermediate secondPosition secondArrow = ok (after, .Ok remaining)) :
    Execution (system (fun _ : Substitution => Usize) successful)
      (configuration before allowance) (configuration after remaining) :=
  (advanceRecordStep firstGenerator before middle allowance firstPosition firstArrow intermediate firstReturned).append
    (advanceRecordStep secondGenerator middle after intermediate secondPosition secondArrow remaining secondReturned)

theorem advanceRecordTwo_trace (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining firstPosition firstArrow secondPosition secondArrow : Usize)
    (firstReturned : advance_telescope_substitution firstGenerator before allowance firstPosition firstArrow = ok (middle, .Ok intermediate))
    (secondReturned : advance_telescope_substitution secondGenerator middle intermediate secondPosition secondArrow = ok (after, .Ok remaining)) :
    occurrences (erasePath (lift (advanceRecordTwo firstGenerator secondGenerator before middle after
      allowance intermediate remaining firstPosition firstArrow secondPosition secondArrow firstReturned secondReturned))) =
      [⟨before, middle, .compose firstGenerator⟩, ⟨middle, after, .compose secondGenerator⟩] := by
  have first := (advance_success_iff firstGenerator before middle allowance firstPosition firstArrow intermediate).mp firstReturned
  have second := (advance_success_iff secondGenerator middle after intermediate secondPosition secondArrow remaining).mp secondReturned
  exact recordTwo_trace firstGenerator secondGenerator before middle after allowance intermediate remaining
    first.1 first.2 second.1 second.2

theorem advanceRecordTwo_accounting (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining firstPosition firstArrow secondPosition secondArrow : Usize)
    (firstReturned : advance_telescope_substitution firstGenerator before allowance firstPosition firstArrow = ok (middle, .Ok intermediate))
    (secondReturned : advance_telescope_substitution secondGenerator middle intermediate secondPosition secondArrow = ok (after, .Ok remaining)) :
    outputCost middle + outputCost after + remaining.val = allowance.val ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (advanceRecordTwo firstGenerator secondGenerator before middle after
          allowance intermediate remaining firstPosition firstArrow secondPosition secondArrow firstReturned secondReturned)) =
        -((outputCost middle + outputCost after : Nat) : ℤ) := by
  have first := (advance_success_iff firstGenerator before middle allowance firstPosition firstArrow intermediate).mp firstReturned
  have second := (advance_success_iff secondGenerator middle after intermediate secondPosition secondArrow remaining).mp secondReturned
  exact ⟨recordTwo_total_cost firstGenerator secondGenerator before middle after allowance intermediate remaining
      first.1 first.2 second.1 second.2,
    recordTwo_observation firstGenerator secondGenerator before middle after allowance intermediate remaining
      first.1 first.2 second.1 second.2⟩

end Minerva.Verification.VavTelescopeIteration

/-- info: 'Minerva.Verification.VavTelescopeIteration.ContextualError' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.ContextualError

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_return

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_success_iff

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_refusal_iff

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_no_wrong_quiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_no_wrong_quiv

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_fail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_fail_iff

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_div_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_div_iff

/-- info: 'Minerva.Verification.VavTelescopeIteration.admitted_charge_no_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.admitted_charge_no_refusal

/-- info: 'Minerva.Verification.VavTelescopeIteration.admitted_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.admitted_refusal_iff

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_context_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_context_refusal

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_success_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_success_semantics

/-- info: 'Minerva.Verification.VavTelescopeIteration.advanceRecordStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advanceRecordStep

/-- info: 'Minerva.Verification.VavTelescopeIteration.advanceRecordStep_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advanceRecordStep_lift

/-- info: 'Minerva.Verification.VavTelescopeIteration.advance_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advance_accounting

/-- info: 'Minerva.Verification.VavTelescopeIteration.advanceRecordTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advanceRecordTwo

/-- info: 'Minerva.Verification.VavTelescopeIteration.advanceRecordTwo_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advanceRecordTwo_trace

/-- info: 'Minerva.Verification.VavTelescopeIteration.advanceRecordTwo_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeIteration.advanceRecordTwo_accounting

/-- info: 'vav_core.quiver_iteration.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.quiver_iteration.advance

/-- info: 'vav_core.advance_telescope_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.advance_telescope_substitution

/-- info: 'vav_core.telescope.substitution.Substitution.impl.terms' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav_core.telescope.substitution.Substitution.impl.terms
