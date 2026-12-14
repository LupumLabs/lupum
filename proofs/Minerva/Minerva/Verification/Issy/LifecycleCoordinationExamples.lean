import Minerva.Process.Scoped.CoordinationInterpretation
import Minerva.Verification.Issy.LifecycleInterpretation
import Minerva.Verification.Issy.LifecycleRuntimePathExamples
import Mathlib.Data.Fin.VecNotation

/-! Returning retry exhaustion retains responsibility; failed and diverging calls
preserve their completed process prefixes without a returned edge. -/

namespace Minerva.Verification.Issy.LifecycleCoordinationExamples

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Process Scoped
open LifecycleRuntimePath LifecycleRuntimePathExamples

def returned : Output Unit Bool :=
  (.Retryable ⟨1#u32, (), ⟨9#u32, false⟩, ()⟩,
    ⟨.Retiring 1#u32, none, ()⟩, fun final => match final with
      | .Retryable pending => pending.release.resource | _ => 9#u32)

def graph : CoordinationGraph.Graph 3 2 where
  initial := 0
  source := ![0, 1]
  target := ![1, 2]
  rank vertex := 2 - vertex.val
  decreases edge := by fin_cases edge <;> decide

def meaning : CoordinationGraph.Interpretation graph
    (AeneasLoop.callSystem (body (S := Unit) retryProvider replacements)) where
  endpoint := ![.cont first, .cont exhausted, .done returned]
  event := ![first, exhausted]
  steps edge := by
    fin_cases edge
    · refine ⟨rfl, ?_⟩
      cases retry_prefix with
      | cons step tail => cases tail; exact step.2
    · exact ⟨rfl, retry_stop⟩

theorem graph_path : graph.system.Path [0, 1] 0 2 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

theorem generated_calls :
    (AeneasLoop.callSystem (body retryProvider replacements)).Path
      [first, exhausted] (.cont first) (.done returned) :=
  AeneasLoop.returned_calls retry_prefix retry_stop

theorem process_realization :
    ∃ after, Scoped.system.Path
      (CoordinationGraph.entryAction graph .initial ::
        [0, 1].flatMap (CoordinationGraph.edgeWord graph))
      (CoordinationGraph.source graph).initial (CoordinationGraph.state graph after) ∧
      after.phase = .done 2 ∧
      (AeneasLoop.callSystem (body retryProvider replacements)).Path
        [first, exhausted] (.cont first) (.done returned) := by
  obtain ⟨after, run, phase, _, calls⟩ := meaning.realize graph_path
  exact ⟨after, run, phase, calls⟩

theorem returned_loop : loop (body retryProvider replacements) first = .ok returned :=
  AeneasLoop.returned_erasure generated_calls

theorem final_call_required :
    ¬(AeneasLoop.callSystem (body retryProvider replacements)).Path
      [first] (.cont first) (.done returned) := by
  intro path
  cases path with
  | cons step tail =>
      cases tail
      cases retry_prefix with
      | cons continued rest =>
          cases rest
          have incompatible := continued.2.symm.trans step.2
          cases incompatible

theorem process_return {word : List Scoped.Action} {next : Scoped.State}
    (path : Scoped.system.Path word (CoordinationGraph.source graph).initial next) :
    ∃ after, next = CoordinationGraph.state graph after ∧
      (after.phase.vertex graph = 2 →
        loop (body retryProvider replacements) first = .ok returned) := by
  obtain ⟨after, same, _, calls⟩ := meaning.run_project path
  refine ⟨after, same, ?_⟩
  intro final
  rw [final] at calls
  exact AeneasLoop.returned_erasure calls

theorem returned_schedule :
    scheduled_retry.finish_scheduled retryProvider ⟨1#u32, (), ⟨3#u32, false⟩, ()⟩
      ⟨.Retiring 1#u32, none, ()⟩ replacements =
      .ok (returned.1,
        fun final => runtime.Retiring.mk 1#u32 () ⟨returned.2.2 final, false⟩ (),
        returned.2.1) := by
  exact LifecycleInterpretation.calls_schedule_erasure retryProvider replacements 1#u32 ()
    3#u32 false ⟨.Retiring 1#u32, none, ()⟩ generated_calls

theorem returned_owner_stays_reserved : returned.2.1.slot = .Retiring 1#u32 := rfl

theorem returned_restoration (resource : U32) :
    returned.2.2 (.Retryable ⟨1#u32, (), ⟨resource, false⟩, ()⟩) = resource := rfl

private def prefixGraph : CoordinationGraph.Graph 2 1 where
  initial := 0
  source := ![0]
  target := ![1]
  rank vertex := 1 - vertex.val
  decreases edge := by fin_cases edge; decide

private def prefixMeaning (operation : ReleaseResource Bool U32)
    (run : (AeneasLoop.system (body operation replacements)).Path [first] first second) :
    CoordinationGraph.Interpretation prefixGraph
      (AeneasLoop.callSystem (body (S := Unit) operation replacements)) where
  endpoint := ![.cont first, .cont second]
  event := ![first]
  steps edge := by
    fin_cases edge
    cases run with
    | cons step tail => cases tail; exact ⟨rfl, step.2⟩

private theorem prefix_graph_path : prefixGraph.system.Path [0] 0 1 :=
  .cons ⟨rfl, rfl⟩ (.nil _)

theorem failure_prefix_realization :
    ∃ after, Scoped.system.Path
      (CoordinationGraph.entryAction prefixGraph .initial ::
        [0].flatMap (CoordinationGraph.edgeWord prefixGraph))
      (CoordinationGraph.source prefixGraph).initial (CoordinationGraph.state prefixGraph after) ∧
      after.phase = .done 1 ∧
      (AeneasLoop.callSystem (body failure replacements)).Path
        [first] (.cont first) (.cont second) := by
  obtain ⟨after, run, phase, _, calls⟩ :=
    (prefixMeaning failure failure_prefix).realize prefix_graph_path
  exact ⟨after, run, phase, calls⟩

theorem divergence_prefix_realization :
    ∃ after, Scoped.system.Path
      (CoordinationGraph.entryAction prefixGraph .initial ::
        [0].flatMap (CoordinationGraph.edgeWord prefixGraph))
      (CoordinationGraph.source prefixGraph).initial (CoordinationGraph.state prefixGraph after) ∧
      after.phase = .done 1 ∧
      (AeneasLoop.callSystem (body divergence replacements)).Path
        [first] (.cont first) (.cont second) := by
  obtain ⟨after, run, phase, _, calls⟩ :=
    (prefixMeaning divergence divergence_prefix).realize prefix_graph_path
  exact ⟨after, run, phase, calls⟩

theorem no_return_after_failure {word : List (Input Unit Bool)} (value : Output Unit Bool) :
    ¬(AeneasLoop.callSystem (body failure replacements)).Path
      word (.cont second) (.done value) := by
  intro path
  cases path with
  | cons step tail => exact AeneasLoop.failure_terminal failure_stop _ _ step

theorem no_return_after_divergence {word : List (Input Unit Bool)} (value : Output Unit Bool) :
    ¬(AeneasLoop.callSystem (body divergence replacements)).Path
      word (.cont second) (.done value) := by
  intro path
  cases path with
  | cons step tail => exact AeneasLoop.divergence_terminal divergence_stop _ _ step

end Minerva.Verification.Issy.LifecycleCoordinationExamples

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.graph_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.graph_path

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.generated_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.generated_calls

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.process_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.process_realization

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_loop

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.final_call_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.final_call_required

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.process_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.process_return

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_schedule

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_owner_stays_reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_owner_stays_reserved

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_restoration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.returned_restoration

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.no_return_after_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.no_return_after_failure

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.no_return_after_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.no_return_after_divergence

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.failure_prefix_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.failure_prefix_realization

/-- info: 'Minerva.Verification.Issy.LifecycleCoordinationExamples.divergence_prefix_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleCoordinationExamples.divergence_prefix_realization
