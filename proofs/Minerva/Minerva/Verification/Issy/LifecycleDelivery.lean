import Minerva.Verification.Issy.LifecycleQueue

/-! Delivery composes queue consumption with the extracted callback capability.
Native closure adaptation, unwinding and external effects have separate obligations. -/

namespace Minerva.Verification.Issy.LifecycleDelivery

open Aeneas Aeneas.Std issy_lifecycle protocol delivery LifecycleQueue

attribute [local irreducible] take

theorem deliver_refusal {S F : Type} (capability : Callback F S)
    (slot : Slot) (queued after : Option Event) (owner : U32) (state : S) (callback : F)
    (reason : Pending) (refused : take slot queued owner = .ok (.Err reason, after)) :
    deliver capability slot queued owner state callback = .ok (.Err reason, after, state, callback) := by
  unfold deliver
  rw [refused]
  rfl

theorem deliver_empty {S F : Type} (capability : Callback F S)
    (slot : Slot) (owner : U32) (state : S) (callback : F) :
    deliver capability slot none owner state callback = .ok (.Err .Empty, none, state, callback) :=
  deliver_refusal capability slot none none owner state callback .Empty (take_empty slot owner)

theorem deliver_stale {S F : Type} (capability : Callback F S)
    (slot : Slot) (event : Event) (owner : U32) (state : S) (callback : F)
    (stale : slot ≠ .Active event.incarnation) :
    deliver capability slot (some event) owner state callback =
      .ok (.Err .DiscardedStale, none, state, callback) :=
  deliver_refusal capability slot (some event) none owner state callback .DiscardedStale
    (take_stale slot event owner stale)

theorem deliver_waits {S F : Type} (capability : Callback F S)
    (event : Event) (owner : U32) (state : S) (callback : F) (different : owner ≠ event.incarnation) :
    deliver capability (.Active event.incarnation) (some event) owner state callback =
      .ok (.Err .NeedsOwner, some event, state, callback) :=
  deliver_refusal capability (.Active event.incarnation) (some event) (some event) owner state
    callback .NeedsOwner (take_waits event owner different)

theorem deliver_ready_eq {S F : Type} (capability : Callback F S)
    (event : Event) (state : S) (callback : F) :
    deliver capability (.Active event.incarnation) (some event) event.incarnation state callback =
      Aeneas.Std.bind (capability.invoke callback state event.value)
        (fun result => .ok (.Ok (), none, result.2, result.1)) := by
  unfold deliver
  rw [take_ready]
  rfl

theorem deliver_ready_exact {S F : Type} (capability : Callback F S)
    (event : Event) (state afterState : S) (callback afterCallback : F)
    (called : capability.invoke callback state event.value = .ok (afterCallback, afterState)) :
    deliver capability (.Active event.incarnation) (some event) event.incarnation state callback =
      .ok (.Ok (), none, afterState, afterCallback) := by
  rw [deliver_ready_eq, called]
  rfl

theorem deliver_ready_spec {S F : Type} (capability : Callback F S)
    (event : Event) (state : S) (callback : F) (post : F × S → Prop)
    (called : WP.spec (capability.invoke callback state event.value) post) :
    WP.spec (deliver capability (.Active event.incarnation) (some event) event.incarnation state callback)
      (fun (outcome, queued, afterState, afterCallback) =>
        outcome = .Ok () ∧ queued = none ∧ post (afterCallback, afterState)) := by
  rw [deliver_ready_eq]
  apply WP.spec_bind called
  intro result verified
  exact ⟨rfl, rfl, verified⟩

theorem deliver_backend_failure {S F : Type} (capability : Callback F S)
    (event : Event) (state : S) (callback : F) (error : Error)
    (failed : capability.invoke callback state event.value = .fail error) :
    deliver capability (.Active event.incarnation) (some event) event.incarnation state callback =
      .fail error := by
  rw [deliver_ready_eq, failed]
  rfl

theorem deliver_divergence {S F : Type} (capability : Callback F S)
    (event : Event) (state : S) (callback : F)
    (diverged : capability.invoke callback state event.value = .div) :
    deliver capability (.Active event.incarnation) (some event) event.incarnation state callback = .div := by
  rw [deliver_ready_eq, diverged]
  rfl

theorem recorder_exact (recorder : recording.Recorder) (state value : U32) :
    recording.Recorder.Insts.Issy_lifecycleDeliveryCallbackU32.invoke recorder state value =
      .ok ({ allowed := recorder.allowed, previous := recorder.latest, latest := value },
        if recorder.allowed then value else state) := by
  cases recorder with
  | mk allowed previous latest => cases allowed <;> rfl

attribute [local irreducible] deliver recording.Recorder.Insts.Issy_lifecycleDeliveryCallbackU32.invoke

theorem record_next_ready (event : Event) (state : U32) (recorder : recording.Recorder) :
    recording.record_next (.Active event.incarnation) (some event) event.incarnation state recorder =
      .ok (.Ok (), none, if recorder.allowed then event.value else state,
        { allowed := recorder.allowed, previous := recorder.latest, latest := event.value }) := by
  unfold recording.record_next
  apply deliver_ready_exact
  exact recorder_exact recorder state event.value

theorem record_next_refusal (slot : Slot) (queued after : Option Event) (owner state : U32)
    (recorder : recording.Recorder) (reason : Pending)
    (refused : take slot queued owner = .ok (.Err reason, after)) :
    recording.record_next slot queued owner state recorder = .ok (.Err reason, after, state, recorder) := by
  unfold recording.record_next
  exact deliver_refusal _ slot queued after owner state recorder reason refused

end Minerva.Verification.Issy.LifecycleDelivery

/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_refusal
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_empty
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_stale
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_waits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_waits
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_ready_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_ready_eq
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_ready_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_ready_exact
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_ready_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_ready_spec
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_backend_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_backend_failure
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.deliver_divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.deliver_divergence
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.recorder_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.recorder_exact
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.record_next_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.record_next_ready
/-- info: 'Minerva.Verification.Issy.LifecycleDelivery.record_next_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleDelivery.record_next_refusal
