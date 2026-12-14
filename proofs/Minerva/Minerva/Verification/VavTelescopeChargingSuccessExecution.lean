import Minerva.Verification.VavTelescopeCharging
import Minerva.Integration.SuccessExecution

/-! Successful records of the actual generated private charger.
The term frame retains input data; no native storage frame or call placement is certified. -/

namespace Minerva.Verification.VavTelescopeChargingSuccessExecution

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeCharging

abbrev Terms := Slice telescope.substitution.Term

/-- The only constructor keeps both exact raw term endpoints. -/
inductive Charge : Terms → Terms → Type where
  | literalEntries (terms : Terms) : Charge terms terms

scoped instance chargeQuiver : Quiver Terms where
  Hom := Charge

def successful : Success (fun _ : Terms => Usize) :=
  fun {terms _} _ allowance remaining =>
    quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)

abbrev Configuration := Vertex (fun _ : Terms => Usize) successful

def configuration (terms : Terms) (allowance : Usize) : Configuration := ⟨terms, allowance⟩

theorem charge_frame {first last : Terms} (event : first ⟶ last) : first = last := by
  cases event
  rfl

theorem successful_iff (terms : Terms) (allowance remaining : Usize) :
    successful (.literalEntries terms) allowance remaining ↔
      Model.prefixCost terms.val Model.literalCost terms.val.length + remaining.val = allowance.val := by
  exact charge_literal_entries_iff terms allowance (.Ok remaining)

theorem success_domain_iff (terms : Terms) (allowance : Usize) :
    (∃ remaining, successful (.literalEntries terms) allowance remaining) ↔
      Model.prefixCost terms.val Model.literalCost terms.val.length ≤ allowance.val :=
  charge_literal_entries_success_iff terms allowance

theorem residual_deterministic {first last : Terms} (event : first ⟶ last)
    (allowance left right : Usize)
    (one : successful event allowance left) (two : successful event allowance right) : left = right := by
  exact core.result.Result.Ok.inj (Result.ok.inj (one.symm.trans two))

def allowanceObservation (value : Configuration) : ℤ := value.value.val

theorem successful_delta (terms : Terms) (allowance remaining : Usize)
    (returned : quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)) :
    (remaining.val : ℤ) - (allowance.val : ℤ) =
      -(Model.prefixCost terms.val Model.literalCost terms.val.length : ℤ) := by
  have conservation := (charge_literal_entries_remaining terms allowance remaining returned).1
  omega

def chargeEdge (terms : Terms) (allowance remaining : Usize)
    (returned : quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)) :
    configuration terms allowance ⟶ configuration terms remaining :=
  ⟨.literalEntries terms, returned⟩

def recordCharge (terms : Terms) (allowance remaining : Usize)
    (returned : quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)) :
    Execution (system (fun _ : Terms => Usize) successful)
      (configuration terms allowance) (configuration terms remaining) :=
  .cons (middle := configuration terms remaining)
    ⟨terms, terms, .literalEntries terms⟩ ⟨rfl, rfl, returned⟩
    (.nil (configuration terms remaining))

theorem recordCharge_lift (terms : Terms) (allowance remaining : Usize)
    (returned : quiver_charging.charge_literal_entries terms allowance = ok (.Ok remaining)) :
    lift (recordCharge terms allowance remaining returned) =
      (chargeEdge terms allowance remaining returned).toPath := rfl

/-- The second return equation uses the first actual residual. -/
def recordTwo (terms : Terms) (allowance middle remaining : Usize)
    (first : quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle))
    (second : quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) :
    Execution (system (fun _ : Terms => Usize) successful)
      (configuration terms allowance) (configuration terms remaining) :=
  (recordCharge terms allowance middle first).append (recordCharge terms middle remaining second)

theorem recordTwo_contact (terms : Terms) (allowance middle remaining : Usize)
    (first : quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle))
    (second : quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) :
    recordTwo terms allowance middle remaining first second =
      .cons (middle := configuration terms middle) ⟨terms, terms, .literalEntries terms⟩
        ⟨rfl, rfl, first⟩
        (.cons (middle := configuration terms remaining)
          ⟨terms, terms, .literalEntries terms⟩ ⟨rfl, rfl, second⟩
          (.nil (configuration terms remaining))) := rfl

theorem recordTwo_lift (terms : Terms) (allowance middle remaining : Usize)
    (first : quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle))
    (second : quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) :
    lift (recordTwo terms allowance middle remaining first second) =
      (chargeEdge terms allowance middle first).toPath.comp
        (chargeEdge terms middle remaining second).toPath := rfl

theorem recordTwo_trace (terms : Terms) (allowance middle remaining : Usize)
    (first : quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle))
    (second : quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) :
    occurrences (erasePath (lift (recordTwo terms allowance middle remaining first second))) =
      [⟨terms, terms, .literalEntries terms⟩, ⟨terms, terms, .literalEntries terms⟩] :=
  erase_lift_word (recordTwo terms allowance middle remaining first second)

theorem recordTwo_total_cost (terms : Terms) (allowance middle remaining : Usize)
    (first : quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle))
    (second : quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) :
    Model.prefixCost terms.val Model.literalCost terms.val.length +
      Model.prefixCost terms.val Model.literalCost terms.val.length + remaining.val = allowance.val := by
  have firstCost := (charge_literal_entries_remaining terms allowance middle first).1
  have secondCost := (charge_literal_entries_remaining terms middle remaining second).1
  omega

theorem two_call_domain_iff (terms : Terms) (allowance : Usize) :
    (∃ middle remaining,
      quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle) ∧
      quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) ↔
    Model.prefixCost terms.val Model.literalCost terms.val.length +
      Model.prefixCost terms.val Model.literalCost terms.val.length ≤ allowance.val := by
  constructor
  · rintro ⟨middle, remaining, first, second⟩
    have accounted := recordTwo_total_cost terms allowance middle remaining first second
    omega
  · intro enough
    have fits : Model.prefixCost terms.val Model.literalCost terms.val.length ≤ allowance.val := by omega
    obtain ⟨middle, first⟩ := (charge_literal_entries_success_iff terms allowance).mpr fits
    have accounted := (charge_literal_entries_remaining terms allowance middle first).1
    have tailFits : Model.prefixCost terms.val Model.literalCost terms.val.length ≤ middle.val := by omega
    obtain ⟨remaining, second⟩ := (charge_literal_entries_success_iff terms middle).mpr tailFits
    exact ⟨middle, remaining, first, second⟩

theorem recordTwo_observation (terms : Terms) (allowance middle remaining : Usize)
    (first : quiver_charging.charge_literal_entries terms allowance = ok (.Ok middle))
    (second : quiver_charging.charge_literal_entries terms middle = ok (.Ok remaining)) :
    wordSum (scalarTransport (R := ℤ) (M := ℤ))
      (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
      (lift (recordTwo terms allowance middle remaining first second)) =
    -((Model.prefixCost terms.val Model.literalCost terms.val.length +
      Model.prefixCost terms.val Model.literalCost terms.val.length : Nat) : ℤ) := by
  rw [scalar_wordSum_telescope]
  have accounted := recordTwo_total_cost terms allowance middle remaining first second
  change (remaining.val : ℤ) - (allowance.val : ℤ) = _
  omega

theorem changed_terms_no_arrow (first last : Terms) (different : first ≠ last) :
    ¬ Nonempty (first ⟶ last) := by
  rintro ⟨event⟩
  exact different (charge_frame event)

theorem refusal_no_success (terms : Terms) (allowance : Usize)
    (error : telescope.substitution.ExpansionError)
    (refused : quiver_charging.charge_literal_entries terms allowance = ok (.Err error)) :
    ∀ last : Configuration, ¬ Nonempty (configuration terms allowance ⟶ last) := by
  rintro last ⟨event⟩
  have accepted : quiver_charging.charge_literal_entries terms allowance = ok (.Ok last.value) :=
    event.property
  rw [refused] at accepted
  cases accepted

theorem outer_channels_excluded (terms : Terms) (allowance : Usize) :
    (∀ error : Error, quiver_charging.charge_literal_entries terms allowance ≠ fail error) ∧
      quiver_charging.charge_literal_entries terms allowance ≠ div := by
  obtain ⟨checked, returned, _⟩ := charge_literal_entries_total terms allowance
  rw [returned]
  simp

end Minerva.Verification.VavTelescopeChargingSuccessExecution

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Terms' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Terms

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Charge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Charge

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Charge.literalEntries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Charge.literalEntries

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.chargeQuiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.chargeQuiver

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.successful

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.Configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.Configuration

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.configuration

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.charge_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.charge_frame

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.successful_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.successful_iff

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.success_domain_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.success_domain_iff

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.residual_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.residual_deterministic

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.allowanceObservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.allowanceObservation

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.successful_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.successful_delta

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.chargeEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.chargeEdge

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordCharge

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordCharge_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordCharge_lift

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_contact

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_lift

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_trace

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_total_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_total_cost

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.two_call_domain_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.two_call_domain_iff

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.recordTwo_observation

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.changed_terms_no_arrow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.changed_terms_no_arrow

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.refusal_no_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.refusal_no_success

/-- info: 'Minerva.Verification.VavTelescopeChargingSuccessExecution.outer_channels_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeChargingSuccessExecution.outer_channels_excluded
