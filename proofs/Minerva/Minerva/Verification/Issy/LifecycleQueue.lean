import Minerva.Verification.Issy.Lifecycle

/-! Queue effects of the actual Rust controller primitives.
The branded ingress and callback invocation remain native ownership boundaries. -/

namespace Minerva.Verification.Issy.LifecycleQueue

open Aeneas Aeneas.Std issy_lifecycle.protocol Lifecycle

attribute [local irreducible] dispatch

theorem enqueue_stale (slot : Slot) (queued : Option Event) (event : Event)
    (stale : slot ≠ .Active event.incarnation) :
    enqueue slot queued event = .ok (.Err .Stale, queued) := by
  unfold enqueue
  rw [dispatch_stale slot event.incarnation none stale]
  simp [Decision.Insts.CoreCmpPartialEqDecision.eq]

theorem enqueue_full (event previous : Event) :
    enqueue (.Active event.incarnation) (some previous) event =
      .ok (.Err .Full, some previous) := by
  unfold enqueue
  rw [missing_owner]
  simp [Decision.Insts.CoreCmpPartialEqDecision.eq]
  simp [Decision.read_discriminant]

theorem enqueue_empty (event : Event) :
    enqueue (.Active event.incarnation) none event = .ok (.Ok (), some event) := by
  unfold enqueue
  rw [missing_owner]
  simp [Decision.Insts.CoreCmpPartialEqDecision.eq]
  simp [Decision.read_discriminant]

theorem poll_empty (slot : Slot) : poll slot none = .ok (.Empty, none) := rfl

theorem poll_stale (slot : Slot) (event : Event) (stale : slot ≠ .Active event.incarnation) :
    poll slot (some event) = .ok (.DiscardedStale, none) := by
  simp only [poll]
  rw [dispatch_stale slot event.incarnation none stale]
  rfl

theorem poll_waits (event : Event) :
    poll (.Active event.incarnation) (some event) = .ok (.NeedsOwner, some event) := by
  simp only [poll]
  rw [missing_owner]
  rfl

theorem take_empty (slot : Slot) (owner : U32) :
    take slot none owner = .ok (.Err .Empty, none) := rfl

theorem take_stale (slot : Slot) (event : Event) (owner : U32)
    (stale : slot ≠ .Active event.incarnation) :
    take slot (some event) owner = .ok (.Err .DiscardedStale, none) := by
  simp only [take]
  rw [dispatch_stale slot event.incarnation (some owner) stale]
  rfl

theorem take_waits (event : Event) (owner : U32) (different : owner ≠ event.incarnation) :
    take (.Active event.incarnation) (some event) owner = .ok (.Err .NeedsOwner, some event) := by
  simp only [take]
  rw [dispatch_live]
  simp only [Option.some.injEq, if_neg different]
  rfl

theorem take_ready (event : Event) :
    take (.Active event.incarnation) (some event) event.incarnation = .ok (.Ok event, none) := by
  simp only [take]
  rw [dispatch_live]
  simp only [ite_true]
  rfl

theorem take_success_frame (slot : Slot) (queued : Option Event) (owner : U32)
    (delivered : Event) (after : Option Event)
    (success : take slot queued owner = .ok (.Ok delivered, after)) :
    queued = some delivered ∧ slot = .Active delivered.incarnation ∧
      owner = delivered.incarnation ∧ after = none := by
  cases queued with
  | none => simp [take] at success
  | some event =>
      simp only [take] at success
      cases evaluated : dispatch slot event.incarnation (some owner) with
      | fail _ => simp [evaluated] at success
      | div => simp [evaluated] at success
      | ok decision =>
          cases decision with
          | Stale => simp [evaluated] at success
          | NeedsOwner => simp [evaluated] at success
          | Ready =>
              simp only [evaluated] at success
              have valid := (ready_iff slot event.incarnation (some owner)).mp evaluated
              cases success
              exact ⟨rfl, valid.1, Option.some.inj valid.2, rfl⟩

attribute [local irreducible] take enqueue poll

theorem take_once (event : Event) :
    WP.spec (Aeneas.Std.bind (take (.Active event.incarnation) (some event) event.incarnation)
      (fun result => take (.Active event.incarnation) result.2 event.incarnation))
      (fun result => result = (.Err .Empty, none)) := by
  rw [take_ready]
  change WP.spec (take (.Active event.incarnation) none event.incarnation) _
  rw [take_empty]
  rfl

theorem enqueue_then_take (event : Event) :
    WP.spec (Aeneas.Std.bind (enqueue (.Active event.incarnation) none event)
      (fun result => take (.Active event.incarnation) result.2 event.incarnation))
      (fun result => result = (.Ok event, none)) := by
  rw [enqueue_empty]
  change WP.spec (take (.Active event.incarnation) (some event) event.incarnation) _
  rw [take_ready]
  rfl

end Minerva.Verification.Issy.LifecycleQueue

/-- info: 'Minerva.Verification.Issy.LifecycleQueue.enqueue_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.enqueue_stale
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.enqueue_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.enqueue_full
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.enqueue_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.enqueue_empty
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.poll_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.poll_empty
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.poll_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.poll_stale
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.poll_waits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.poll_waits
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.take_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.take_empty
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.take_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.take_stale
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.take_waits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.take_waits
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.take_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.take_ready
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.take_success_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.take_success_frame
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.take_once' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.take_once
/-- info: 'Minerva.Verification.Issy.LifecycleQueue.enqueue_then_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleQueue.enqueue_then_take
