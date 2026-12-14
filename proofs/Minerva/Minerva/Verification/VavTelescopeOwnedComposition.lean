import Minerva.Verification.VavTelescopeComposeChargeContract

/-! Exact generated owned-composition returns and their conditional charge linkage.
Native frame, drop, caller installation, owner contact and the full fold remain separate. -/

namespace Minerva.Verification.VavTelescopeOwnedComposition

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeComposeChargeContract
open scoped Minerva.Verification.VavTelescopeComposeChargeContract

/-- The actual helper adds the original map only to normal typed refusal. -/
theorem owned_return (generator before : Substitution) (allowance : Usize) :
    compose_owned_telescope_substitution generator before allowance =
      match compose_telescope_substitution generator before allowance with
      | ok (.Ok after) => ok (.Ok after)
      | ok (.Err error) => ok (.Err (before, error))
      | fail error => fail error
      | div => div := by
  unfold compose_owned_telescope_substitution quiver_composition.compose_owned
    compose_telescope_substitution
  cases telescope.substitution.Substitution.compose generator before allowance with
  | ok returned => cases returned <;> rfl
  | fail error => rfl
  | div => rfl

theorem owned_success_iff (generator before after : Substitution) (allowance : Usize) :
    compose_owned_telescope_substitution generator before allowance = ok (.Ok after) ↔
      compose_telescope_substitution generator before allowance = ok (.Ok after) := by
  rw [owned_return]
  cases compose_telescope_substitution generator before allowance with
  | ok returned => cases returned <;> simp
  | fail error => simp
  | div => simp

theorem owned_refusal_iff (generator before retained : Substitution) (allowance : Usize)
    (error : telescope.substitution.ExpansionError) :
    compose_owned_telescope_substitution generator before allowance = ok (.Err (retained, error)) ↔
      retained = before ∧ compose_telescope_substitution generator before allowance = ok (.Err error) := by
  rw [owned_return]
  cases compose_telescope_substitution generator before allowance with
  | ok returned => cases returned <;> simp [eq_comm]
  | fail failure => simp
  | div => simp

theorem owned_fail_iff (generator before : Substitution) (allowance : Usize)
    (error : Aeneas.Std.Error) :
    compose_owned_telescope_substitution generator before allowance = fail error ↔
      compose_telescope_substitution generator before allowance = fail error := by
  rw [owned_return]
  cases compose_telescope_substitution generator before allowance with
  | ok returned => cases returned <;> simp
  | fail failure => simp
  | div => simp

theorem owned_div_iff (generator before : Substitution) (allowance : Usize) :
    compose_owned_telescope_substitution generator before allowance = div ↔
      compose_telescope_substitution generator before allowance = div := by
  rw [owned_return]
  cases compose_telescope_substitution generator before allowance with
  | ok returned => cases returned <;> simp
  | fail error => simp
  | div => simp

/-- Forget retained refusal data without fabricating values on outer nonreturns. -/
def eraseRetained
    (outcome : Result (core.result.Result Substitution
      (Substitution × telescope.substitution.ExpansionError))) :
    Result (core.result.Result Substitution telescope.substitution.ExpansionError) :=
  match outcome with
  | ok (.Ok after) => ok (.Ok after)
  | ok (.Err (_, error)) => ok (.Err error)
  | fail error => fail error
  | div => div

theorem erase_owned (generator before : Substitution) (allowance : Usize) :
    eraseRetained (compose_owned_telescope_substitution generator before allowance) =
      compose_telescope_substitution generator before allowance := by
  rw [owned_return]
  cases compose_telescope_substitution generator before allowance with
  | ok returned => cases returned <;> rfl
  | fail error => rfl
  | div => rfl

theorem owned_success_semantics (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance : Usize)
    (returned : compose_owned_telescope_substitution generator before allowance = ok (.Ok after)) :
    after.source = before.source ∧ after.target = generator.target ∧
      Model.Composes generator.terms before.terms after.terms ∧ Model.Admitted after ∧
      outputCost after ≤ allowance.val :=
  composition_success generator before after generatorAdmitted beforeAdmitted sameContext allowance
    ((owned_success_iff generator before after allowance).mp returned)

theorem owned_context_refusal (generator before : Substitution) (allowance : Usize)
    (different : generator.source ≠ before.target) :
    compose_owned_telescope_substitution generator before allowance = ok (.Err (before, .Context)) :=
  (owned_refusal_iff generator before before allowance .Context).mpr
    ⟨rfl, composition_context_refusal generator before allowance different⟩

theorem owned_refusal_no_success (generator before retained : Substitution) (allowance : Usize)
    (error : telescope.substitution.ExpansionError)
    (refused : compose_owned_telescope_substitution generator before allowance = ok (.Err (retained, error))) :
    retained = before ∧ ∀ after remaining,
      ¬ successful (.compose generator : Joint before after) allowance remaining := by
  obtain ⟨same, original⟩ := (owned_refusal_iff generator before retained allowance error).mp refused
  exact ⟨same, composition_refusal_no_success generator before allowance error original⟩

/-- Admitted owned success permits charging the actual output at the original allowance. -/
theorem owned_success_domain_iff (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance : Usize) :
    (∃ remaining, successful (.compose generator : Joint before after) allowance remaining) ↔
      compose_owned_telescope_substitution generator before allowance = ok (.Ok after) :=
  (success_domain_iff generator before after generatorAdmitted beforeAdmitted sameContext allowance).trans
    (owned_success_iff generator before after allowance).symm

/-- Record construction consumes the actual owned return and supplied actual residual. -/
def ownedRecordStep (generator before after : Substitution) (allowance remaining : Usize)
    (returned : compose_owned_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    Execution (system (fun _ : Substitution => Usize) successful)
      (configuration before allowance) (configuration after remaining) :=
  recordStep generator before after allowance remaining
    ((owned_success_iff generator before after allowance).mp returned) charged

theorem ownedRecordStep_lift (generator before after : Substitution) (allowance remaining : Usize)
    (returned : compose_owned_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    lift (ownedRecordStep generator before after allowance remaining returned charged) =
      (jointEdge generator before after allowance remaining
        ((owned_success_iff generator before after allowance).mp returned) charged).toPath := rfl

theorem owned_accounting (generator before after : Substitution) (allowance remaining : Usize)
    (returned : compose_owned_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    outputCost after + remaining.val = allowance.val ∧
      remaining.val = allowance.val - outputCost after ∧
      (remaining.val : ℤ) - (allowance.val : ℤ) = -(outputCost after : ℤ) := by
  have joint : successful (.compose generator : Joint before after) allowance remaining :=
    ⟨(owned_success_iff generator before after allowance).mp returned, charged⟩
  exact ⟨(successful_conservation generator before after allowance remaining joint).1,
    (successful_conservation generator before after allowance remaining joint).2,
    successful_delta generator before after allowance remaining joint⟩

/-- Both actual owned calls retain the first changed map and residual as second inputs. -/
def ownedRecordTwo (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstReturned : compose_owned_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondReturned : compose_owned_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    Execution (system (fun _ : Substitution => Usize) successful)
      (configuration before allowance) (configuration after remaining) :=
  recordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
    ((owned_success_iff firstGenerator before middle allowance).mp firstReturned) firstCharge
    ((owned_success_iff secondGenerator middle after intermediate).mp secondReturned) secondCharge

theorem ownedRecordTwo_contact (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstReturned : compose_owned_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondReturned : compose_owned_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    ownedRecordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
      firstReturned firstCharge secondReturned secondCharge =
      .cons (middle := configuration middle intermediate) ⟨before, middle, .compose firstGenerator⟩
        ⟨rfl, rfl, (owned_success_iff firstGenerator before middle allowance).mp firstReturned, firstCharge⟩
        (.cons (middle := configuration after remaining) ⟨middle, after, .compose secondGenerator⟩
          ⟨rfl, rfl, (owned_success_iff secondGenerator middle after intermediate).mp secondReturned, secondCharge⟩
          (.nil (configuration after remaining))) := rfl

theorem ownedRecordTwo_trace (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstReturned : compose_owned_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondReturned : compose_owned_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    occurrences (erasePath (lift (ownedRecordTwo firstGenerator secondGenerator before middle after
      allowance intermediate remaining firstReturned firstCharge secondReturned secondCharge))) =
      [⟨before, middle, .compose firstGenerator⟩, ⟨middle, after, .compose secondGenerator⟩] :=
  recordTwo_trace firstGenerator secondGenerator before middle after allowance intermediate remaining
    ((owned_success_iff firstGenerator before middle allowance).mp firstReturned) firstCharge
    ((owned_success_iff secondGenerator middle after intermediate).mp secondReturned) secondCharge

theorem ownedRecordTwo_accounting (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstReturned : compose_owned_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondReturned : compose_owned_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    outputCost middle + outputCost after + remaining.val = allowance.val ∧
      wordSum (scalarTransport (R := ℤ) (M := ℤ))
        (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
        (lift (ownedRecordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
          firstReturned firstCharge secondReturned secondCharge)) = -((outputCost middle + outputCost after : Nat) : ℤ) :=
  ⟨recordTwo_total_cost firstGenerator secondGenerator before middle after allowance intermediate remaining
      ((owned_success_iff firstGenerator before middle allowance).mp firstReturned) firstCharge
      ((owned_success_iff secondGenerator middle after intermediate).mp secondReturned) secondCharge,
    recordTwo_observation firstGenerator secondGenerator before middle after allowance intermediate remaining
      ((owned_success_iff firstGenerator before middle allowance).mp firstReturned) firstCharge
      ((owned_success_iff secondGenerator middle after intermediate).mp secondReturned) secondCharge⟩

end Minerva.Verification.VavTelescopeOwnedComposition

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_return

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_success_iff

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_refusal_iff

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_fail_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_fail_iff

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_div_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_div_iff

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.eraseRetained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.eraseRetained

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.erase_owned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.erase_owned

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_success_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_success_semantics

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_context_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_context_refusal

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_refusal_no_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_refusal_no_success

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_success_domain_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_success_domain_iff

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordStep

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordStep_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordStep_lift

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.owned_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.owned_accounting

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo_contact

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo_trace

/-- info: 'Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeOwnedComposition.ownedRecordTwo_accounting

/-- info: 'vav_core.quiver_composition.compose_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.quiver_composition.compose_owned

/-- info: 'vav_core.compose_owned_telescope_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav_core.compose_owned_telescope_substitution
