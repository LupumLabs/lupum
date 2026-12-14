import Minerva.Verification.Issy.LifecycleRetryConnector
import Minerva.Verification.Issy.LifecycleRuntimePathExamples

/-! Generated-model controls for exact retry continuity. The WriteOnce provider
changes both the resource and capability before a separate fresh release call.
No control adds an edge leaving the first completed call's terminal cursor. -/

namespace Minerva.Verification.Issy.LifecycleRetryConnectorExamples

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Transition MinervaOrder.Spine
open LifecycleRuntimePath LifecycleRuntimeMatching LifecycleRuntimeComposition
open LifecycleRetryConnector

private abbrev Capability := field.WriteOnce
private def operation := field.WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32
private def queued : Option protocol.Event := some ⟨7#u32, 11#u32⟩
private def empty : Slice U32 := ⟨[], by scalar_tac⟩

private def original : runtime.Retiring Unit (Borrowed U32 Capability) :=
  ⟨1#u32, (), ⟨3#u32, .Pending 5#u32⟩, ()⟩
private def pending : runtime.Retiring Unit (Borrowed U32 Capability) :=
  ⟨1#u32, (), ⟨5#u32, .Ready⟩, ()⟩
private def live : runtime.Runtime := ⟨.Retiring 1#u32, queued, ()⟩

private def before : Input Unit Capability :=
  ((fun value => value), 1#u32, (), 3#u32, .Pending 5#u32, (), live, 0#usize)
private def retryOutput : Output Unit Capability :=
  (.Retryable pending, live, fun final => match final with
    | .Retryable later => later.release.resource | _ => 3#u32)
private def prior : IndexedEvent Unit Capability := (0, .returned before retryOutput)
private def first : IndexedEndpoint Unit Capability := (.cont before, 0)
private def last : IndexedEndpoint Unit Capability := (.done retryOutput, 1)

private theorem retry_normal : NormalBody operation empty before (.done retryOutput) := by
  unfold before retryOutput pending live
  have law := NormalBody.exhaustedRetry (operation := operation) (replacements := empty)
    (back := fun value => value) (owner := 1#u32) (state := ())
    (resource := 3#u32) (changed := 5#u32) (capability := field.WriteOnce.Pending 5#u32)
    (remaining := field.WriteOnce.Ready) (queued := queued) (next := 0#usize) rfl rfl
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

private theorem historical : (indexedSystem operation empty).step first prior last :=
  ⟨⟨rfl, rfl, retry_normal⟩, rfl, rfl⟩

private theorem connector : RetryConnector operation empty first last prior pending live :=
  RetryConnector.returned historical

private def firstCalls :
    Execution (AeneasLoop.callSystem (body operation empty)) (.cont before) (.done retryOutput) :=
  .cons before ⟨rfl, retry_normal.generated⟩ (.nil _)

private def firstRestore : runtime.Finish Unit (Borrowed U32 Capability) →
    runtime.Retiring Unit (Borrowed U32 Capability) :=
  fun result => ⟨1#u32, (), ⟨match result with
    | .Retryable later => later.release.resource | _ => 5#u32, .Pending 5#u32⟩, ()⟩

theorem historical_retry_generated :
    body operation empty before = .ok (.done retryOutput) := retry_normal.generated

theorem exact_returned_connector : RetryConnector operation empty first last prior pending live :=
  connector

/-- The second method invocation uses the returned Ready capability and resource 5. -/
theorem two_fresh_attempts :
    runtime.RetiringIdSBorrowed.try_finish_resource operation original live =
        .ok (.Retryable pending, firstRestore, live) ∧
      runtime.RetiringIdSBorrowed.try_finish_resource operation pending live =
        .ok (.Released (), fun _ => ⟨1#u32, (), ⟨5#u32, .Ready⟩, ()⟩,
          ⟨.Free 2#u32, queued, ()⟩) := by
  constructor
  · unfold original pending firstRestore live
    have law := LifecycleRuntime.retry operation 1#u32 () 3#u32 5#u32
      (.Pending 5#u32) .Ready queued rfl
    convert law using 1
    congr 4
    funext final
    cases final <;> rfl
  · exact connector.fresh_released 5#u32 rfl

/-- The old event still contains the whole historical callback and its wrong-tag fallback. -/
theorem historical_callback_retained :
    (composed.run firstCalls first (initialMemory first.1)).memory.second =
        some (.returned before retryOutput) ∧
      retryOutput.2.2 (.Retryable ⟨1#u32, (), ⟨17#u32, .Ready⟩, ()⟩) = 17#u32 ∧
      retryOutput.2.2 (.Released ()) = 3#u32 :=
  ⟨rfl, rfl, rfl⟩

theorem old_capability_rejected :
    ¬ RetryConnector operation empty first last prior
      ⟨1#u32, (), ⟨5#u32, .Pending 5#u32⟩, ()⟩ live := by
  intro bad
  have incompatible := congrArg (fun owner => owner.release.capability) bad.returned_input.1
  change field.WriteOnce.Pending 5#u32 = .Ready at incompatible
  cases incompatible

theorem restored_capability_rejected :
    (firstRestore (.Retryable pending)).release.capability = .Pending 5#u32 ∧
      ¬ RetryConnector operation empty first last prior (firstRestore (.Retryable pending)) live :=
  ⟨rfl, old_capability_rejected⟩

theorem wrong_resource_rejected :
    ¬ RetryConnector operation empty first last prior
      ⟨1#u32, (), ⟨3#u32, .Ready⟩, ()⟩ live := by
  intro bad
  have incompatible := congrArg (fun owner => owner.release.resource.val) bad.returned_input.1
  norm_num [pending] at incompatible

theorem wrong_runtime_queue_rejected :
    ¬ RetryConnector operation empty first last prior pending ⟨.Retiring 1#u32, none, ()⟩ := by
  intro bad
  have incompatible := congrArg runtime.Runtime.queued bad.returned_input.2
  change (none : Option protocol.Event) = some ⟨7#u32, 11#u32⟩ at incompatible
  cases incompatible

theorem wrong_runtime_slot_rejected :
    ¬ RetryConnector operation empty first last prior pending ⟨.Free 1#u32, queued, ()⟩ := by
  intro bad
  have incompatible := congrArg runtime.Runtime.slot bad.returned_input.2
  change protocol.Slot.Free 1#u32 = .Retiring 1#u32 at incompatible
  cases incompatible

theorem wrong_incarnation_rejected :
    ¬ RetryConnector operation empty first last prior
      ⟨2#u32, (), ⟨5#u32, .Ready⟩, ()⟩ live := by
  intro bad
  have incompatible := congrArg (fun owner => owner.incarnation.val) bad.returned_input.1
  norm_num [pending] at incompatible

private def freshBodyInput : Input Unit Capability :=
  ((fun value => value), 1#u32, (), 5#u32, .Ready, (), live, 0#usize)
private def releasedOutput : Output Unit Capability :=
  (.Released (), ⟨.Free 2#u32, queued, ()⟩, fun _ => 5#u32)
private theorem released_normal : NormalBody operation empty freshBodyInput (.done releasedOutput) :=
  .released (back := fun value => value) (owner := 1#u32) (state := ())
    (resource := 5#u32) (changed := 5#u32) (capability := field.WriteOnce.Ready)
    (queued := queued) (next := 0#usize) rfl

theorem released_return_rejected :
    body operation empty freshBodyInput = .ok (.done releasedOutput) ∧
      ¬ RetryConnector operation empty (.cont freshBodyInput, 0) (.done releasedOutput, 1)
        (0, .returned freshBodyInput releasedOutput) pending live :=
  ⟨released_normal.generated, RetryConnector.released_rejected⟩

private def uncertainInput : Input Unit Bool :=
  ((fun value => value), 1#u32, (), 3#u32, false, (), live, 0#usize)
private def uncertainOutput : Output Unit Bool :=
  (.Uncertain ⟨1#u32, (), ⟨3#u32, false⟩, ()⟩, live, fun final => match final with
    | .Uncertain later => later.release.resource | _ => 3#u32)
private theorem uncertain_normal :
    NormalBody LifecycleRuntimePathExamples.uncertainProvider empty uncertainInput (.done uncertainOutput) := by
  unfold uncertainInput uncertainOutput live
  have law := NormalBody.uncertain (operation := LifecycleRuntimePathExamples.uncertainProvider)
    (replacements := empty) (back := fun value => value) (owner := 1#u32) (state := ())
    (resource := 3#u32) (changed := 3#u32) (capability := false) (remaining := false)
    (queued := queued) (next := 0#usize) rfl
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

theorem uncertain_return_rejected :
    body LifecycleRuntimePathExamples.uncertainProvider empty uncertainInput =
        .ok (.done uncertainOutput) ∧
      ¬ RetryConnector LifecycleRuntimePathExamples.uncertainProvider empty
        (.cont uncertainInput, 0) (.done uncertainOutput, 1)
        (0, .returned uncertainInput uncertainOutput) ⟨1#u32, (), ⟨3#u32, false⟩, ()⟩ live :=
  ⟨uncertain_normal.generated, RetryConnector.uncertain_rejected⟩

private def mismatchedRuntime : runtime.Runtime := ⟨.Free 1#u32, queued, ()⟩
private def mismatchInput : Input Unit Capability :=
  ((fun value => value), 1#u32, (), 3#u32, .Pending 5#u32, (), mismatchedRuntime, 0#usize)
private def mismatchOutput : Output Unit Capability :=
  (.ReservationMismatch original, mismatchedRuntime, fun final => match final with
    | .ReservationMismatch later => later.release.resource | _ => 3#u32)
private theorem mismatch_normal : NormalBody operation empty mismatchInput (.done mismatchOutput) := by
  unfold mismatchInput mismatchOutput original mismatchedRuntime
  have law := NormalBody.mismatch (operation := operation) (replacements := empty)
    (back := fun value => value) (owner := 1#u32) (state := ())
    (resource := 3#u32) (capability := field.WriteOnce.Pending 5#u32)
    (slot := .Free 1#u32) (queued := queued) (next := 0#usize)
    (by intro incompatible; cases incompatible)
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

theorem mismatch_return_rejected :
    body operation empty mismatchInput = .ok (.done mismatchOutput) ∧
      ¬ RetryConnector operation empty (.cont mismatchInput, 0) (.done mismatchOutput, 1)
        (0, .returned mismatchInput mismatchOutput) original mismatchedRuntime :=
  ⟨mismatch_normal.generated, RetryConnector.mismatch_rejected⟩

theorem continued_return_rejected :
    body LifecycleRuntimePathExamples.retryProvider LifecycleRuntimePathExamples.replacements
        LifecycleRuntimePathExamples.first = .ok (.cont LifecycleRuntimePathExamples.exhausted) ∧
      ¬ RetryConnector LifecycleRuntimePathExamples.retryProvider LifecycleRuntimePathExamples.replacements
        (.cont LifecycleRuntimePathExamples.first, 0) (.cont LifecycleRuntimePathExamples.exhausted, 1)
        (0, .continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.exhausted)
        ⟨1#u32, (), ⟨9#u32, false⟩, ()⟩ ⟨.Retiring 1#u32, none, ()⟩ := by
  constructor
  · have prefixPath := LifecycleRuntimePathExamples.retry_prefix
    cases prefixPath with
    | cons legal tail => cases tail; exact legal.2
  · exact RetryConnector.continued_rejected

theorem old_terminal_cursor_closed :
    (indexedSystem operation empty).Terminal last :=
  indexed_returned_terminal operation empty retryOutput 1

end Minerva.Verification.Issy.LifecycleRetryConnectorExamples

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.historical_retry_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.historical_retry_generated

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.exact_returned_connector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.exact_returned_connector

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.two_fresh_attempts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.two_fresh_attempts

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.historical_callback_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.historical_callback_retained

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.old_capability_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.old_capability_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.restored_capability_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.restored_capability_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_resource_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_resource_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_runtime_queue_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_runtime_queue_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_runtime_slot_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_runtime_slot_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_incarnation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.wrong_incarnation_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.released_return_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.released_return_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.uncertain_return_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.uncertain_return_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.mismatch_return_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.mismatch_return_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.continued_return_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.continued_return_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRetryConnectorExamples.old_terminal_cursor_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRetryConnectorExamples.old_terminal_cursor_closed
