import Issy.Lifecycle.Funs
import Minerva.Verification.Issy.LifecyclePredicate
import Minerva.Verification.Issy.AeneasSpec

/-! The generated `take` consumes `dispatch` only through a specification.
`takeWith` is the generated body with the decision function as a variable; `take_shape`
identifies it with the generated `take` by `rfl`. `take_stale_of` derives the stale
refusal from any specification whose predicate forces `Stale` off the active slot.
A predicate that constrains the result only on some stale slots cannot discharge it. -/

namespace Minerva.Verification.Issy.LifecycleDispatchConsumer

open Aeneas Aeneas.Std Result issy_lifecycle.protocol

/-- The generated `take` body over an arbitrary decision function. -/
def takeWith (decide : Slot → U32 → Option U32 → Result Decision) (slot : Slot)
    (queued : Option Event) (owner : U32) :
    Result ((core.result.Result Event Pending) × (Option Event)) := do
  match queued with
  | none => ok (core.result.Result.Err Pending.Empty, none)
  | some event =>
    let d ← decide slot event.incarnation (some owner)
    match d with
    | Decision.Stale => ok (core.result.Result.Err Pending.DiscardedStale, none)
    | Decision.NeedsOwner => ok (core.result.Result.Err Pending.NeedsOwner, queued)
    | Decision.Ready => ok (core.result.Result.Ok event, none)

theorem take_shape : take = takeWith dispatch := rfl

/-- A stale event is discarded under every decision function whose specification
forces `Stale` whenever the slot is not active for the notification. -/
theorem take_stale_of (decide : Slot → U32 → Option U32 → Result Decision)
    (P : Slot → U32 → Option U32 → Decision → Prop)
    (specification : ∀ slot notification owner,
      WP.spec (decide slot notification owner) (P slot notification owner))
    (forced : ∀ slot notification owner result,
      slot ≠ .Active notification → P slot notification owner result → result = .Stale)
    (slot : Slot) (event : Event) (owner : U32) (stale : slot ≠ .Active event.incarnation) :
    WP.spec (takeWith decide slot (some event) owner)
      (fun result => result = (.Err .DiscardedStale, none)) := by
  have narrowed : WP.spec (decide slot event.incarnation (some owner)) (· = .Stale) :=
    AeneasSpec.consequence (specification slot event.incarnation (some owner))
      (fun result holds => forced slot event.incarnation (some owner) result stale holds)
  have exact := AeneasSpec.to_eq_ok narrowed
  simp only [takeWith, exact]
  rfl

open LifecyclePredicate in
/-- The pinned `dispatch` claim meets the requirement of `take_stale_of`. -/
theorem dispatchClaim_forces_stale (slot : Slot) (notification : U32) (owner : Option U32)
    (result : Decision) (stale : slot ≠ .Active notification)
    (holds : dispatchClaim.eval (slot, notification, owner, ()) result) : result = .Stale := by
  rw [dispatchClaim_eval] at holds
  simpa [stale] using holds

end Minerva.Verification.Issy.LifecycleDispatchConsumer

/-- info: 'Minerva.Verification.Issy.LifecycleDispatchConsumer.take_shape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDispatchConsumer.take_shape

/-- info: 'Minerva.Verification.Issy.LifecycleDispatchConsumer.take_stale_of' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDispatchConsumer.take_stale_of

/-- info: 'Minerva.Verification.Issy.LifecycleDispatchConsumer.dispatchClaim_forces_stale' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDispatchConsumer.dispatchClaim_forces_stale
