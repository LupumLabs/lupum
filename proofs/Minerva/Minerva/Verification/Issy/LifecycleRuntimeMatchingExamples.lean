import Minerva.Verification.Issy.LifecycleRuntimeMatching
import Minerva.Verification.Issy.LifecycleRuntimePathExamples

/-! Completed-call controls retain current reservations, remaining capabilities,
indexed occurrences and exact callbacks. They make no native effect claim. -/

namespace Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Transition MinervaOrder.Spine
open LifecycleRuntimePath LifecycleRuntimeMatching

private def queued : Option protocol.Event := some ⟨7#u32, 11#u32⟩

private def replacements : Slice U32 := ⟨[9#u32], by scalar_tac⟩

private def readiness := Readiness.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32

private def first : Input Unit Readiness :=
  ((fun value => value), 1#u32, (), 3#u32, ⟨false⟩, (),
    ⟨.Retiring 1#u32, queued, ()⟩, 0#usize)

private def ready : Input Unit Readiness :=
  ((fun value => value), 1#u32, (), 9#u32, ⟨true⟩, (),
    ⟨.Retiring 1#u32, queued, ()⟩, 1#usize)

private def completed : Output Unit Readiness :=
  (.Released (), ⟨.Free 2#u32, queued, ()⟩, fun _ => 0#u32)

private theorem increment_zero : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
  obtain ⟨next, returned, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 1#usize := by scalar_tac
  simpa [same] using returned

private theorem increment_one : (1#usize + 1#usize : Result Usize) = .ok 2#usize := by
  obtain ⟨next, returned, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 2#usize := by scalar_tac
  simpa [same] using returned

private theorem first_normal : NormalBody readiness replacements first (.cont ready) :=
  .retry (by decide) rfl increment_zero rfl

private theorem ready_normal : NormalBody readiness replacements ready (.done completed) := by
  exact NormalBody.released rfl

private def readinessPrefix :
    Execution (AeneasLoop.callSystem (body readiness replacements)) (.cont first) (.cont ready) :=
  .cons first ⟨rfl, first_normal.generated⟩ (.nil _)

private def readinessReturn :
    Execution (AeneasLoop.callSystem (body readiness replacements)) (.cont ready) (.done completed) :=
  .cons ready ⟨rfl, ready_normal.generated⟩ (.nil _)

private def readinessCalls := readinessPrefix.append readinessReturn

theorem readiness_matches :
    (selector (S := Unit) (X := Readiness)).run readinessCalls (.cont first) () =
      ⟨[.continued first ready, .returned ready completed], .done completed, ()⟩ := rfl

theorem readiness_abstract_path :
    (abstractSystem readiness replacements).Path
      [.continued first ready, .returned ready completed] (.cont first) (.done completed) :=
  (matching_run readiness replacements readinessCalls (memory := ()) ⟨rfl, by
    change (0#usize).val ≤ [9#u32].length
    decide⟩).1

theorem readiness_suffix_same_selector :
    (selector (S := Unit) (X := Readiness)).run readinessCalls (.cont first) () =
      ((selector (S := Unit) (X := Readiness)).run readinessPrefix (.cont first) ()).append
        ((selector (S := Unit) (X := Readiness)).run readinessReturn (.cont ready) ()) :=
  Selector.run_append _ _ _ _ _

theorem readiness_generated_caller :
    scheduled_retry.finish_scheduled readiness ⟨1#u32, (), ⟨3#u32, ⟨false⟩⟩, ()⟩
      ⟨.Retiring 1#u32, queued, ()⟩ replacements =
      .ok (.Released (), fun _ => ⟨1#u32, (), ⟨0#u32, ⟨false⟩⟩, ()⟩,
        ⟨.Free 2#u32, queued, ()⟩) := by
  exact caller_erasure readiness replacements 1#u32 ()
    3#u32 ⟨false⟩ ⟨.Retiring 1#u32, queued, ()⟩ readinessCalls

theorem readiness_current_data :
    ready.2.2.2.1 = 9#u32 ∧ ready.2.2.2.2.1 = (⟨true⟩ : Readiness) ∧
      completed.2.1.slot = .Free 2#u32 ∧ completed.2.1.queued = queued ∧
      completed.2.2 (.Retryable ⟨1#u32, (), ⟨17#u32, ⟨true⟩⟩, ()⟩) = 0#u32 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem stale_capability_rejected :
    ¬ NormalBody readiness replacements first
      (.cont ((fun value => value), 1#u32, (), 9#u32, ⟨false⟩, (),
        ⟨.Retiring 1#u32, queued, ()⟩, 1#usize)) := by
  intro normal
  have same := ControlFlow.cont.inj (Result.ok.inj
    (first_normal.generated.symm.trans normal.generated))
  have capability := congrArg (fun input : Input Unit Readiness => input.2.2.2.2.1.ready) same
  cases capability

theorem wrong_replacement_rejected :
    ¬ NormalBody readiness replacements first
      (.cont ((fun value => value), 1#u32, (), 0#u32, ⟨true⟩, (),
        ⟨.Retiring 1#u32, queued, ()⟩, 1#usize)) := by
  intro normal
  have same := ControlFlow.cont.inj (Result.ok.inj
    (first_normal.generated.symm.trans normal.generated))
  have resource := congrArg (fun input : Input Unit Readiness => input.2.2.2.1.val) same
  norm_num [ready] at resource

theorem final_call_required :
    ¬ (AeneasLoop.callSystem (body readiness replacements)).Path
      [first] (.cont first) (.done completed) := by
  intro path
  cases path with
  | cons step tail =>
      cases tail
      have incompatible := first_normal.generated.symm.trans step.2
      cases incompatible

theorem lost_queue_rejected :
    ¬ NormalBody readiness replacements ready
      (.done (.Released (), ⟨.Free 2#u32, none, ()⟩, fun _ => 0#u32)) := by
  intro normal
  have same := ControlFlow.done.inj (Result.ok.inj
    (ready_normal.generated.symm.trans normal.generated))
  have notification := congrArg (fun output : Output Unit Readiness => output.2.1.queued) same
  cases notification

private def empty : Slice U32 := ⟨[], by scalar_tac⟩

private def writeRetry : ReleaseResource Bool U32 where
  try_release _ _ := .ok (.Retryable true, 5#u32)

private def writeUncertain : ReleaseResource Bool U32 where
  try_release _ _ := .ok (.Uncertain true, 5#u32)

private def pendingInput (back : U32 → U32) : Input Unit Bool :=
  (back, 1#u32, (), 3#u32, false, (), ⟨.Retiring 1#u32, queued, ()⟩, 0#usize)

private def retried (back : U32 → U32) : Output Unit Bool :=
  (.Retryable ⟨1#u32, (), ⟨5#u32, true⟩, ()⟩,
    ⟨.Retiring 1#u32, queued, ()⟩, fun final => back (match final with
      | .Retryable pending => pending.release.resource | _ => 3#u32))

private def uncertain (back : U32 → U32) : Output Unit Bool :=
  (.Uncertain ⟨1#u32, (), ⟨5#u32, true⟩, ()⟩,
    ⟨.Retiring 1#u32, queued, ()⟩, fun final => back (match final with
      | .Uncertain pending => pending.release.resource | _ => 3#u32))

private theorem exhausted_normal (back : U32 → U32) :
    NormalBody writeRetry empty (pendingInput back) (.done (retried back)) := by
  unfold pendingInput retried
  have law := NormalBody.exhaustedRetry (operation := writeRetry) (replacements := empty)
    (back := back) (owner := 1#u32) (state := ()) (resource := 3#u32) (changed := 5#u32)
    (capability := false) (remaining := true) (queued := queued) (next := 0#usize) rfl rfl
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

private theorem uncertain_normal (back : U32 → U32) :
    NormalBody writeUncertain replacements (pendingInput back) (.done (uncertain back)) := by
  unfold pendingInput uncertain
  have law := NormalBody.uncertain (operation := writeUncertain) (replacements := replacements)
    (back := back) (owner := 1#u32) (state := ()) (resource := 3#u32) (changed := 5#u32)
    (capability := false) (remaining := true) (queued := queued) (next := 0#usize) rfl
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

private def exhaustedCalls (back : U32 → U32) :
    Execution (AeneasLoop.callSystem (body writeRetry empty))
      (.cont (pendingInput back)) (.done (retried back)) :=
  .cons (pendingInput back) ⟨rfl, (exhausted_normal back).generated⟩ (.nil _)

private def uncertainCalls (back : U32 → U32) :
    Execution (AeneasLoop.callSystem (body writeUncertain replacements))
      (.cont (pendingInput back)) (.done (uncertain back)) :=
  .cons (pendingInput back) ⟨rfl, (uncertain_normal back).generated⟩ (.nil _)

theorem exhausted_retry_callback (back : U32 → U32) (later : U32) :
    (selector (S := Unit) (X := Bool)).run (exhaustedCalls back) (.cont (pendingInput back)) () =
        ⟨[.returned (pendingInput back) (retried back)], .done (retried back), ()⟩ ∧
      (retried back).2.2 (.Retryable ⟨1#u32, (), ⟨later, true⟩, ()⟩) = back later ∧
      (retried back).2.2 (.Released ()) = back 3#u32 ∧
      (retried back).2.1.slot = .Retiring 1#u32 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem uncertainty_stops_with_unused_replacement (back : U32 → U32) (later : U32) :
    (selector (S := Unit) (X := Bool)).run (uncertainCalls back) (.cont (pendingInput back)) () =
        ⟨[.returned (pendingInput back) (uncertain back)], .done (uncertain back), ()⟩ ∧
      (uncertain back).2.2 (.Uncertain ⟨1#u32, (), ⟨later, true⟩, ()⟩) = back later ∧
      (uncertain back).2.2 (.Retryable ⟨1#u32, (), ⟨later, true⟩, ()⟩) = back 3#u32 :=
  ⟨rfl, rfl, rfl⟩

theorem prewrite_callback_rejected :
    ¬ NormalBody writeRetry empty (pendingInput (fun value => value))
      (.done (.Retryable ⟨1#u32, (), ⟨5#u32, true⟩, ()⟩,
        ⟨.Retiring 1#u32, queued, ()⟩, fun _ => 3#u32)) := by
  intro normal
  have same := ControlFlow.done.inj (Result.ok.inj
    ((exhausted_normal (fun value => value)).generated.symm.trans normal.generated))
  have callback := congrArg
    (fun output : Output Unit Bool => output.2.2 (.Retryable ⟨1#u32, (), ⟨17#u32, true⟩, ()⟩)) same
  norm_num [retried] at callback

private def alwaysFails : ReleaseResource Bool U32 where
  try_release _ _ := .fail .panic

private def mismatchedInput : Input Unit Bool :=
  ((fun value => value), 1#u32, (), 3#u32, false, (), ⟨.Free 2#u32, queued, ()⟩, 0#usize)

private def refused : Output Unit Bool :=
  (.ReservationMismatch ⟨1#u32, (), ⟨3#u32, false⟩, ()⟩,
    ⟨.Free 2#u32, queued, ()⟩, fun final => match final with
      | .ReservationMismatch pending => pending.release.resource | _ => 3#u32)

private theorem mismatch_normal :
    NormalBody alwaysFails replacements mismatchedInput (.done refused) := by
  unfold mismatchedInput refused
  have law := NormalBody.mismatch (operation := alwaysFails) (replacements := replacements)
    (back := fun value => value) (owner := 1#u32) (state := ()) (resource := 3#u32)
    (capability := false) (slot := .Free 2#u32) (queued := queued) (next := 0#usize)
    (by intro same; cases same)
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

private def mismatchCalls :
    Execution (AeneasLoop.callSystem (body alwaysFails replacements))
      (.cont mismatchedInput) (.done refused) :=
  .cons mismatchedInput ⟨rfl, mismatch_normal.generated⟩ (.nil _)

theorem mismatched_reservation_bypasses_failure :
    (selector (S := Unit) (X := Bool)).run mismatchCalls (.cont mismatchedInput) () =
        ⟨[.returned mismatchedInput refused], .done refused, ()⟩ ∧
      body alwaysFails replacements mismatchedInput = .ok (.done refused) ∧
      refused.2.1.queued = queued ∧
      refused.2.2 (.ReservationMismatch ⟨1#u32, (), ⟨17#u32, false⟩, ()⟩) = 17#u32 :=
  ⟨rfl, mismatch_normal.generated, rfl, rfl⟩

private def twice : Slice U32 := ⟨[9#u32, 9#u32], by scalar_tac⟩

private def repeated (next : Usize) (resource : U32) : Input Unit Bool :=
  ((fun value => value), 1#u32, (), resource, false, (),
    ⟨.Retiring 1#u32, queued, ()⟩, next)

private def repeatedOutput : Output Unit Bool :=
  (.Retryable ⟨1#u32, (), ⟨9#u32, false⟩, ()⟩,
    ⟨.Retiring 1#u32, queued, ()⟩, fun final => match final with
      | .Retryable pending => pending.release.resource | _ => 9#u32)

private theorem repeated_first :
    NormalBody LifecycleRuntimePathExamples.retryProvider twice
      (repeated 0#usize 3#u32) (.cont (repeated 1#usize 9#u32)) :=
  .retry (by decide) rfl increment_zero rfl

private theorem repeated_second :
    NormalBody LifecycleRuntimePathExamples.retryProvider twice
      (repeated 1#usize 9#u32) (.cont (repeated 2#usize 9#u32)) :=
  .retry (by decide) rfl increment_one rfl

private theorem repeated_end :
    NormalBody LifecycleRuntimePathExamples.retryProvider twice
      (repeated 2#usize 9#u32) (.done repeatedOutput) := by
  unfold repeated repeatedOutput
  have law := NormalBody.exhaustedRetry (operation := LifecycleRuntimePathExamples.retryProvider)
    (replacements := twice) (back := fun value => value) (owner := 1#u32) (state := ())
    (resource := 9#u32) (changed := 9#u32) (capability := false) (remaining := false)
    (queued := queued) (next := 2#usize) rfl rfl
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

private def repeatedCalls :
    Execution (AeneasLoop.callSystem (body LifecycleRuntimePathExamples.retryProvider twice))
      (.cont (repeated 0#usize 3#u32)) (.done repeatedOutput) :=
  .cons (repeated 0#usize 3#u32) ⟨rfl, repeated_first.generated⟩
    (.cons (repeated 1#usize 9#u32) ⟨rfl, repeated_second.generated⟩
      (.cons (repeated 2#usize 9#u32) ⟨rfl, repeated_end.generated⟩ (.nil _)))

theorem repeated_values_keep_occurrences :
    (selector (S := Unit) (X := Bool)).run repeatedCalls (.cont (repeated 0#usize 3#u32)) () =
        ⟨[.continued (repeated 0#usize 3#u32) (repeated 1#usize 9#u32),
          .continued (repeated 1#usize 9#u32) (repeated 2#usize 9#u32),
          .returned (repeated 2#usize 9#u32) repeatedOutput], .done repeatedOutput, ()⟩ ∧
      repeated 1#usize 9#u32 ≠ repeated 2#usize 9#u32 := by
  refine ⟨rfl, ?_⟩
  intro same
  have next := congrArg (fun input : Input Unit Bool => (cursor input).val) same
  norm_num [repeated, cursor] at next

private def lastOwner : Input Unit Readiness :=
  ((fun value => value), 4294967295#u32, (), 3#u32, ⟨true⟩, (),
    ⟨.Retiring 4294967295#u32, queued, ()⟩, 0#usize)

private def lastOutput : Output Unit Readiness :=
  (.Released (), ⟨.Exhausted, queued, ()⟩, fun _ => 0#u32)

private theorem last_normal : NormalBody readiness replacements lastOwner (.done lastOutput) := by
  exact NormalBody.released rfl

private def lastCalls :
    Execution (AeneasLoop.callSystem (body readiness replacements))
      (.cont lastOwner) (.done lastOutput) :=
  .cons lastOwner ⟨rfl, last_normal.generated⟩ (.nil _)

theorem maximum_incarnation_exhausts :
    (selector (S := Unit) (X := Readiness)).run lastCalls (.cont lastOwner) () =
        ⟨[.returned lastOwner lastOutput], .done lastOutput, ()⟩ ∧
      lastOutput.2.1.slot = .Exhausted := ⟨rfl, rfl⟩

private def stoppedPrefix (operation : ReleaseResource Bool U32)
    (continued : (AeneasLoop.system (body operation LifecycleRuntimePathExamples.replacements)).Path
      [LifecycleRuntimePathExamples.first] LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second) :
    Execution (AeneasLoop.callSystem (body operation LifecycleRuntimePathExamples.replacements))
      (.cont LifecycleRuntimePathExamples.first) (.cont LifecycleRuntimePathExamples.second) :=
  .cons LifecycleRuntimePathExamples.first ⟨rfl, by
    cases continued with
    | cons step tail => cases tail; exact step.2⟩ (.nil _)

theorem failure_keeps_completed_prefix :
    (selector (S := Unit) (X := Bool)).run
      (stoppedPrefix LifecycleRuntimePathExamples.failure LifecycleRuntimePathExamples.failure_prefix)
      (.cont LifecycleRuntimePathExamples.first) () =
        ⟨[.continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second],
          .cont LifecycleRuntimePathExamples.second, ()⟩ ∧
      body LifecycleRuntimePathExamples.failure LifecycleRuntimePathExamples.replacements
        LifecycleRuntimePathExamples.second = .fail .panic :=
  ⟨rfl, LifecycleRuntimePathExamples.failure_stop⟩

theorem divergence_keeps_completed_prefix :
    (selector (S := Unit) (X := Bool)).run
      (stoppedPrefix LifecycleRuntimePathExamples.divergence LifecycleRuntimePathExamples.divergence_prefix)
      (.cont LifecycleRuntimePathExamples.first) () =
        ⟨[.continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second],
          .cont LifecycleRuntimePathExamples.second, ()⟩ ∧
      body LifecycleRuntimePathExamples.divergence LifecycleRuntimePathExamples.replacements
        LifecycleRuntimePathExamples.second = .div :=
  ⟨rfl, LifecycleRuntimePathExamples.divergence_stop⟩

theorem failure_rejects_returned_owner (output : Output Unit Bool) :
    ¬Nonempty (Execution
      (AeneasLoop.callSystem (body LifecycleRuntimePathExamples.failure LifecycleRuntimePathExamples.replacements))
      (.cont LifecycleRuntimePathExamples.second) (.done output)) :=
  no_return_after_failure LifecycleRuntimePathExamples.failure_stop output

theorem divergence_rejects_returned_owner (output : Output Unit Bool) :
    ¬Nonempty (Execution
      (AeneasLoop.callSystem (body LifecycleRuntimePathExamples.divergence LifecycleRuntimePathExamples.replacements))
      (.cont LifecycleRuntimePathExamples.second) (.done output)) :=
  no_return_after_divergence LifecycleRuntimePathExamples.divergence_stop output

end Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_matches

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_abstract_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_abstract_path

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_suffix_same_selector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_suffix_same_selector

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_generated_caller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_generated_caller

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_current_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.readiness_current_data

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.stale_capability_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.stale_capability_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.wrong_replacement_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.wrong_replacement_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.final_call_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.final_call_required

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.lost_queue_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.lost_queue_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.exhausted_retry_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.exhausted_retry_callback

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.uncertainty_stops_with_unused_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.uncertainty_stops_with_unused_replacement

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.prewrite_callback_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.prewrite_callback_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.mismatched_reservation_bypasses_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.mismatched_reservation_bypasses_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.repeated_values_keep_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.repeated_values_keep_occurrences

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.maximum_incarnation_exhausts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.maximum_incarnation_exhausts

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.failure_keeps_completed_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.failure_keeps_completed_prefix

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.divergence_keeps_completed_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.divergence_keeps_completed_prefix

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.failure_rejects_returned_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.failure_rejects_returned_owner

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.divergence_rejects_returned_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples.divergence_rejects_returned_owner
