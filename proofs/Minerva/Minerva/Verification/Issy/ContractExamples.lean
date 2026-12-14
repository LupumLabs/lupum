import Aeneas.Std.Core.Result
import Minerva.Verification.Issy.AeneasSpec

/-! A caller can preserve state using contracts that reveal no Rust return value.
The integration control identifies this call skeleton with an extracted caller. -/

namespace Minerva.Verification.Issy.ContractExamples

open Aeneas.Std

def twice {α : Type}
    (replace : α → α → Bool → Result (core.result.Result α α × α))
    (initial first second : α) : Result (core.result.Result α α × α) :=
  Aeneas.Std.bind (replace initial first true) (Aeneas.Std.uncurry fun returned afterFirst =>
    match returned with
    | .Ok _ => replace afterFirst second false
    | .Err _ => .ok (returned, afterFirst))

theorem retained_state {α : Type}
    (replace : α → α → Bool → Result (core.result.Result α α × α))
    (enabled : ∀ initial requested,
      WP.spec (replace initial requested true) (fun outcome => outcome.2 = requested))
    (disabled : ∀ initial requested,
      WP.spec (replace initial requested false) (fun outcome => outcome.2 = initial))
    (initial first second : α) :
    WP.spec (twice replace initial first second) (fun outcome => outcome.2 = first) := by
  unfold twice
  apply WP.spec_bind (enabled initial first)
  intro (returned, afterFirst) changed
  cases returned with
  | Ok _ =>
      exact AeneasSpec.consequence (disabled afterFirst second)
        (fun _ preserved => preserved.trans changed)
  | Err _ => exact changed

def withReturn {α : Type} (returned : α → α → Bool → core.result.Result α α)
    (initial requested : α) (allowed : Bool) : Result (core.result.Result α α × α) :=
  .ok (returned initial requested allowed, if allowed then requested else initial)

theorem withReturn_enabled {α : Type} (returned : α → α → Bool → core.result.Result α α)
    (initial requested : α) :
    WP.spec (withReturn returned initial requested true) (fun outcome => outcome.2 = requested) :=
  rfl

theorem withReturn_disabled {α : Type} (returned : α → α → Bool → core.result.Result α α)
    (initial requested : α) :
    WP.spec (withReturn returned initial requested false) (fun outcome => outcome.2 = initial) :=
  rfl

theorem arbitrary_returns_retain_state {α : Type}
    (returned : α → α → Bool → core.result.Result α α) (initial first second : α) :
    WP.spec (twice (withReturn returned) initial first second) (fun outcome => outcome.2 = first) :=
  retained_state _ (withReturn_enabled returned) (withReturn_disabled returned) initial first second

theorem success_on_denial {α : Type} (initial first second : α) :
    twice (withReturn (fun _ requested _ => .Ok requested)) initial first second =
      .ok (.Ok second, first) :=
  rfl

theorem refusal_on_permission {α : Type} (initial first second : α) :
    twice (withReturn (fun _ requested _ => .Err requested)) initial first second =
      .ok (.Err first, first) :=
  rfl

theorem enabled_write_necessary :
    let replace := fun (initial requested : Bool) (_ : Bool) =>
      Result.ok ((.Err requested : core.result.Result Bool Bool), initial)
    (∀ initial requested,
      WP.spec (replace initial requested false) (fun outcome => outcome.2 = initial)) ∧
    ¬ WP.spec (twice replace false true false) (fun outcome => outcome.2 = true) := by
  constructor
  · intro _ _; rfl
  · intro impossible; cases impossible

theorem disabled_preservation_necessary :
    let replace := fun (_ requested : Bool) (_ : Bool) =>
      Result.ok ((.Ok requested : core.result.Result Bool Bool), requested)
    (∀ initial requested,
      WP.spec (replace initial requested true) (fun outcome => outcome.2 = requested)) ∧
    ¬ WP.spec (twice replace false true false) (fun outcome => outcome.2 = true) := by
  constructor
  · intro _ _; rfl
  · intro impossible; cases impossible

theorem rollback_not_implied :
    ¬ WP.spec (twice (withReturn (fun _ requested _ => .Ok requested)) false true false)
      (fun outcome => outcome.2 = false) := by
  intro impossible; cases impossible

theorem refusal_not_implied :
    ¬ WP.spec (twice (withReturn (fun _ requested _ => .Ok requested)) false true false)
      (fun outcome => outcome.1 = .Err true) := by
  intro impossible; cases impossible

end Minerva.Verification.Issy.ContractExamples

/-- info: 'Minerva.Verification.Issy.ContractExamples.retained_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.retained_state

/-- info: 'Minerva.Verification.Issy.ContractExamples.withReturn_enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.withReturn_enabled

/-- info: 'Minerva.Verification.Issy.ContractExamples.withReturn_disabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.withReturn_disabled

/-- info: 'Minerva.Verification.Issy.ContractExamples.arbitrary_returns_retain_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.arbitrary_returns_retain_state

/-- info: 'Minerva.Verification.Issy.ContractExamples.success_on_denial' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.success_on_denial

/-- info: 'Minerva.Verification.Issy.ContractExamples.refusal_on_permission' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.refusal_on_permission

/-- info: 'Minerva.Verification.Issy.ContractExamples.enabled_write_necessary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.enabled_write_necessary

/-- info: 'Minerva.Verification.Issy.ContractExamples.disabled_preservation_necessary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.disabled_preservation_necessary

/-- info: 'Minerva.Verification.Issy.ContractExamples.rollback_not_implied' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.rollback_not_implied

/-- info: 'Minerva.Verification.Issy.ContractExamples.refusal_not_implied' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.ContractExamples.refusal_not_implied
