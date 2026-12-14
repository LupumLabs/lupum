import Minerva.Verification.Issy.LifecycleRuntimeComposition
import Minerva.Verification.Issy.LifecycleRuntimePathExamples

/-! Actual completed-call composition controls include the final return, exact
restoration and suffix memory. Failed or divergent attempts add no returning owner. -/

namespace Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Transition MinervaOrder.Spine
open LifecycleRuntimePath LifecycleRuntimeMatching LifecycleRuntimeComposition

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

private theorem first_normal : NormalBody readiness replacements first (.cont ready) :=
  .retry (by decide) rfl increment_zero rfl

private theorem ready_normal : NormalBody readiness replacements ready (.done completed) :=
  .released rfl

private def readinessPrefix :
    Execution (AeneasLoop.callSystem (body readiness replacements)) (.cont first) (.cont ready) :=
  .cons first ⟨rfl, first_normal.generated⟩ (.nil _)

private def readinessReturn :
    Execution (AeneasLoop.callSystem (body readiness replacements)) (.cont ready) (.done completed) :=
  .cons ready ⟨rfl, ready_normal.generated⟩ (.nil _)

private def readinessCalls := readinessPrefix.append readinessReturn

theorem readiness_recorded_fragments :
    composed.run readinessCalls (.cont first, 0) (initialMemory (.cont first)) =
      ⟨[((0, .continued first ready), (.cont ready, 1)),
          ((1, .returned ready completed), (.done completed, 2))],
        ⟨.done completed, (), some (.returned ready completed)⟩⟩ := rfl

theorem readiness_composed :
    composed.toSelector.run readinessCalls (.cont first, 0) (initialMemory (.cont first)) =
      ⟨[(0, .continued first ready), (1, .returned ready completed)], (.done completed, 2),
        ⟨.done completed, (), some (.returned ready completed)⟩⟩ := rfl

theorem readiness_indexed_path :
    (indexedSystem readiness replacements).Path
      [(0, .continued first ready), (1, .returned ready completed)]
      (.cont first, 0) (.done completed, 2) :=
  (composition_run readiness replacements readinessCalls
    (initial_related (by change (0#usize).val ≤ [9#u32].length; decide))).1

theorem readiness_suffix_resumes :
    let earlierReply := composed.toSelector.run readinessPrefix (.cont first, 0) (initialMemory (.cont first))
    earlierReply.state = (.cont ready, 1) ∧
      earlierReply.memory = ⟨.cont ready, (), some (.continued first ready)⟩ ∧
      composed.toSelector.run readinessCalls (.cont first, 0) (initialMemory (.cont first)) =
        earlierReply.append (composed.toSelector.run readinessReturn earlierReply.state earlierReply.memory) ∧
      (composed.toSelector.run readinessReturn earlierReply.state earlierReply.memory).word =
        [(1, .returned ready completed)] := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  exact composition_append readinessPrefix readinessReturn _ _

theorem final_callback_retained :
    (composed.toSelector.run readinessCalls (.cont first, 0) (initialMemory (.cont first))).memory.second =
        some (.returned ready completed) ∧
      completed.2.2 (.Retryable ⟨1#u32, (), ⟨17#u32, ⟨true⟩⟩, ()⟩) = 0#u32 :=
  ⟨rfl, rfl⟩

private def empty : Slice U32 := ⟨[], by scalar_tac⟩

private def retryWrites : ReleaseResource Bool U32 where
  try_release _ _ := .ok (.Retryable true, 5#u32)

private def retryInput : Input Unit Bool :=
  ((fun value => value), 1#u32, (), 3#u32, false, (),
    ⟨.Retiring 1#u32, queued, ()⟩, 0#usize)

private def retryOutput : Output Unit Bool :=
  (.Retryable ⟨1#u32, (), ⟨5#u32, true⟩, ()⟩,
    ⟨.Retiring 1#u32, queued, ()⟩, fun final => match final with
      | .Retryable pending => pending.release.resource | _ => 3#u32)

private theorem retry_normal : NormalBody retryWrites empty retryInput (.done retryOutput) := by
  unfold retryInput retryOutput
  have law := NormalBody.exhaustedRetry (operation := retryWrites) (replacements := empty)
    (back := fun value => value) (owner := 1#u32) (state := ()) (resource := 3#u32)
    (changed := 5#u32) (capability := false) (remaining := true) (queued := queued)
    (next := 0#usize) rfl rfl
  convert law using 1
  congr 3
  funext final
  cases final <;> rfl

private def retryCalls :
    Execution (AeneasLoop.callSystem (body retryWrites empty)) (.cont retryInput) (.done retryOutput) :=
  .cons retryInput ⟨rfl, retry_normal.generated⟩ (.nil _)

/-- The callback reached through composed memory distinguishes later payload from wrong-tag fallback. -/
theorem exhausted_retry_retains_payload_callback :
    let reply := composed.toSelector.run retryCalls (.cont retryInput, 0) (initialMemory (.cont retryInput))
    reply.word = [(0, .returned retryInput retryOutput)] ∧ reply.state = (.done retryOutput, 1) ∧
      match reply.memory.second with
      | some (.returned before output) =>
          before = retryInput ∧ output.1 = .Retryable ⟨1#u32, (), ⟨5#u32, true⟩, ()⟩ ∧
            output.2.2 (.Retryable ⟨1#u32, (), ⟨17#u32, true⟩, ()⟩) = 17#u32 ∧
            output.2.2 (.Uncertain ⟨1#u32, (), ⟨17#u32, true⟩, ()⟩) = 3#u32
      | _ => False :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem original_generated_caller :
    scheduled_retry.finish_scheduled readiness ⟨1#u32, (), ⟨3#u32, ⟨false⟩⟩, ()⟩
      ⟨.Retiring 1#u32, queued, ()⟩ replacements =
      .ok (.Released (), fun _ => ⟨1#u32, (), ⟨0#u32, ⟨false⟩⟩, ()⟩,
        ⟨.Free 2#u32, queued, ()⟩) :=
  LifecycleRuntimeMatching.caller_erasure readiness replacements 1#u32 ()
    3#u32 ⟨false⟩ ⟨.Retiring 1#u32, queued, ()⟩ readinessCalls

theorem reset_memory_rejected :
    ¬ compositionRelated replacements (.cont ready) (.cont ready, 1)
      ⟨.cont ready, (), none⟩ := by
  intro related
  have incompatible : 1 = 0 := related.2.2
  cases incompatible

theorem stale_memory_rejected :
    ¬ compositionRelated replacements (.done completed) (.done completed, 2)
      ⟨.done completed, (), some (.continued first ready)⟩ := by
  intro related
  have incompatible : (.cont ready : Endpoint Unit Readiness) = .done completed := related.2.2.1
  cases incompatible

theorem premature_memory_rejected :
    ¬ indexRelated (.cont ready) (.cont ready, 0) (some (.continued first ready)) := by
  intro related
  have positive : 0 < 0 := related.2.2
  omega

theorem wrong_occurrence_index_rejected :
    ¬ (indexedSystem readiness replacements).step (.cont first, 0)
      (1, .continued first ready) (.cont ready, 1) := by
  intro legal
  have incompatible : 1 = 0 := legal.2.1
  cases incompatible

private def stoppedPrefix (operation : ReleaseResource Bool U32)
    (continued : (AeneasLoop.system (body operation LifecycleRuntimePathExamples.replacements)).Path
      [LifecycleRuntimePathExamples.first] LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second) :
    Execution (AeneasLoop.callSystem (body operation LifecycleRuntimePathExamples.replacements))
      (.cont LifecycleRuntimePathExamples.first) (.cont LifecycleRuntimePathExamples.second) :=
  .cons LifecycleRuntimePathExamples.first ⟨rfl, by
    cases continued with
    | cons step tail => cases tail; exact step.2⟩ (.nil _)

theorem failure_has_one_completed_index :
    composed.toSelector.run
      (stoppedPrefix LifecycleRuntimePathExamples.failure LifecycleRuntimePathExamples.failure_prefix)
      (.cont LifecycleRuntimePathExamples.first, 0) (initialMemory (.cont LifecycleRuntimePathExamples.first)) =
        ⟨[(0, .continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second)],
          (.cont LifecycleRuntimePathExamples.second, 1),
          ⟨.cont LifecycleRuntimePathExamples.second, (),
            some (.continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second)⟩⟩ ∧
      body LifecycleRuntimePathExamples.failure LifecycleRuntimePathExamples.replacements
        LifecycleRuntimePathExamples.second = .fail .panic :=
  ⟨rfl, LifecycleRuntimePathExamples.failure_stop⟩

theorem divergence_has_one_completed_index :
    composed.toSelector.run
      (stoppedPrefix LifecycleRuntimePathExamples.divergence LifecycleRuntimePathExamples.divergence_prefix)
      (.cont LifecycleRuntimePathExamples.first, 0) (initialMemory (.cont LifecycleRuntimePathExamples.first)) =
        ⟨[(0, .continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second)],
          (.cont LifecycleRuntimePathExamples.second, 1),
          ⟨.cont LifecycleRuntimePathExamples.second, (),
            some (.continued LifecycleRuntimePathExamples.first LifecycleRuntimePathExamples.second)⟩⟩ ∧
      body LifecycleRuntimePathExamples.divergence LifecycleRuntimePathExamples.replacements
        LifecycleRuntimePathExamples.second = .div :=
  ⟨rfl, LifecycleRuntimePathExamples.divergence_stop⟩

theorem failure_rejects_indexed_return (output : Output Unit Bool) (lastIndex : Nat) :
    ¬Nonempty (Execution
      (indexedSystem LifecycleRuntimePathExamples.failure LifecycleRuntimePathExamples.replacements)
      (.cont LifecycleRuntimePathExamples.second, 1) (.done output, lastIndex)) :=
  LifecycleRuntimeComposition.no_return_after_failure LifecycleRuntimePathExamples.failure_stop output 1 lastIndex

theorem divergence_rejects_indexed_return (output : Output Unit Bool) (lastIndex : Nat) :
    ¬Nonempty (Execution
      (indexedSystem LifecycleRuntimePathExamples.divergence LifecycleRuntimePathExamples.replacements)
      (.cont LifecycleRuntimePathExamples.second, 1) (.done output, lastIndex)) :=
  LifecycleRuntimeComposition.no_return_after_divergence LifecycleRuntimePathExamples.divergence_stop output 1 lastIndex

end Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_recorded_fragments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_recorded_fragments

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_composed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_composed

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_indexed_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_indexed_path

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_suffix_resumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.readiness_suffix_resumes

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.final_callback_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.final_callback_retained

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.exhausted_retry_retains_payload_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.exhausted_retry_retains_payload_callback

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.original_generated_caller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.original_generated_caller

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.reset_memory_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.reset_memory_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.stale_memory_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.stale_memory_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.premature_memory_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.premature_memory_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.wrong_occurrence_index_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.wrong_occurrence_index_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.failure_has_one_completed_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.failure_has_one_completed_index

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.divergence_has_one_completed_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.divergence_has_one_completed_index

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.failure_rejects_indexed_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.failure_rejects_indexed_return

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.divergence_rejects_indexed_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples.divergence_rejects_indexed_return
