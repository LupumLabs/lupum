import Aeneas.Std.Core.Result
import Minerva.Verification.Issy.AeneasSpec

/-! Rollback requires a relation between a returned checkpoint and the entry state.
The integration consumer identifies this skeleton with the extracted Rust caller. -/

namespace Minerva.Verification.Issy.RollbackContracts

open Aeneas.Std

def stagePost {State Error : Type} (initial : State)
    (outcome : core.result.Result State Error × State) : Prop :=
  match outcome.1 with
  | .Ok saved => saved = initial
  | .Err _ => outcome.2 = initial

def refusalPreserves {State Value Error : Type} (initial : State)
    (outcome : core.result.Result Value Error × State) : Prop :=
  match outcome.1 with
  | .Ok _ => True
  | .Err _ => outcome.2 = initial

def update {State Value Error : Type}
    (stage : State → Result (core.result.Result State Error × State))
    (finish : State → State → Result (core.result.Result Value Error × State))
    (initial : State) : Result (core.result.Result Value Error × State) :=
  Aeneas.Std.bind (stage initial) (Aeneas.Std.uncurry fun returned afterStage =>
    match returned with
    | .Ok saved => finish afterStage saved
    | .Err error => .ok (.Err error, afterStage))

theorem rollback {State Value Error : Type}
    (stage : State → Result (core.result.Result State Error × State))
    (finish : State → State → Result (core.result.Result Value Error × State))
    (stage_spec : ∀ initial, WP.spec (stage initial) (stagePost initial))
    (finish_spec : ∀ current saved, WP.spec (finish current saved) (refusalPreserves saved))
    (initial : State) : WP.spec (update stage finish initial) (refusalPreserves initial) := by
  unfold update
  apply WP.spec_bind (stage_spec initial)
  intro (returned, afterStage) retained
  cases returned with
  | Err _ => exact retained
  | Ok saved =>
      change saved = initial at retained
      change WP.spec (finish afterStage saved) (refusalPreserves initial)
      exact AeneasSpec.consequence (finish_spec afterStage saved) (fun _ restored => retained ▸ restored)

theorem saved_value_necessary :
    let stage := fun (_ : Bool) => Result.ok ((.Ok false : core.result.Result Bool Bool), true)
    let finish := fun (_ saved : Bool) => Result.ok ((.Err false : core.result.Result Bool Bool), saved)
    (∀ current saved, WP.spec (finish current saved) (refusalPreserves saved)) ∧
    ¬ WP.spec (update stage finish true) (refusalPreserves true) := by
  constructor
  · intro _ _; rfl
  · intro impossible; cases impossible

theorem early_refusal_state_necessary :
    let stage := fun (_ : Bool) => Result.ok ((.Err false : core.result.Result Bool Bool), false)
    let finish := fun (_ saved : Bool) => Result.ok ((.Err false : core.result.Result Bool Bool), saved)
    (∀ current saved, WP.spec (finish current saved) (refusalPreserves saved)) ∧
    ¬ WP.spec (update stage finish true) (refusalPreserves true) := by
  constructor
  · intro _ _; rfl
  · intro impossible; cases impossible

theorem late_restoration_necessary :
    let stage := fun initial : Bool => Result.ok ((.Ok initial : core.result.Result Bool Bool), false)
    let finish := fun (current _ : Bool) => Result.ok ((.Err false : core.result.Result Bool Bool), current)
    (∀ initial, WP.spec (stage initial) (stagePost initial)) ∧
    ¬ WP.spec (update stage finish true) (refusalPreserves true) := by
  constructor
  · intro _; rfl
  · intro impossible; cases impossible

theorem success_unconstrained {State Value Error : Type}
    (staged final : State) (value : Value) :
    let stage := fun initial => Result.ok ((.Ok initial : core.result.Result State Error), staged)
    let finish := fun (_ _ : State) => Result.ok ((.Ok value : core.result.Result Value Error), final)
    (∀ initial, WP.spec (stage initial) (stagePost initial)) ∧
    (∀ current saved, WP.spec (finish current saved) (refusalPreserves saved)) ∧
    (∀ initial, update stage finish initial = .ok (.Ok value, final)) := by
  exact ⟨fun _ => rfl, fun _ _ => True.intro, fun _ => rfl⟩

end Minerva.Verification.Issy.RollbackContracts

/-- info: 'Minerva.Verification.Issy.RollbackContracts.rollback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RollbackContracts.rollback

/-- info: 'Minerva.Verification.Issy.RollbackContracts.saved_value_necessary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RollbackContracts.saved_value_necessary

/-- info: 'Minerva.Verification.Issy.RollbackContracts.early_refusal_state_necessary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RollbackContracts.early_refusal_state_necessary

/-- info: 'Minerva.Verification.Issy.RollbackContracts.late_restoration_necessary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RollbackContracts.late_restoration_necessary

/-- info: 'Minerva.Verification.Issy.RollbackContracts.success_unconstrained' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RollbackContracts.success_unconstrained
