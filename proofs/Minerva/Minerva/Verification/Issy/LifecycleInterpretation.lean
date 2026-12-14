import Minerva.Process.Scoped.CoordinationInterpretation
import Minerva.Verification.Issy.AeneasLoop
import Minerva.Verification.Issy.LifecycleRuntimePath

/-! Explicit returned endpoints erase marker paths to the exact generated caller,
including its runtime and restoration. Graph terminality alone is insufficient. -/

namespace Minerva.Verification.Issy.LifecycleInterpretation

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Process Scoped LifecycleRuntimePath

theorem calls_schedule_erasure {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (owner : U32) (state : S) (resource : U32)
    (capability : X) (live : runtime.Runtime)
    {word : List (Input S X)} {output : Output S X}
    (calls : (AeneasLoop.callSystem (body operation replacements)).Path word
      (.cont ((fun value => value), owner, state, resource, capability, (), live, 0#usize))
      (.done output)) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ live replacements =
      .ok (output.1,
        fun final => runtime.Retiring.mk owner state ⟨output.2.2 final, capability⟩ (),
        output.2.1) := by
  have returned := AeneasLoop.returned_erasure calls
  have generated : scheduled_retry.finish_scheduled_loop operation (fun value => value)
      owner state resource capability () live replacements 0#usize = .ok output := returned
  rw [scheduled_retry.finish_scheduled]
  dsimp only
  rw [generated]
  rfl

theorem process_schedule_erasure {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (owner : U32) (state : S) (resource : U32)
    (capability : X) (live : runtime.Runtime)
    {vertices edges : Nat} {graph : CoordinationGraph.Graph vertices edges}
    (meaning : CoordinationGraph.Interpretation graph
      (AeneasLoop.callSystem (body (S := S) operation replacements)))
    (initial : meaning.endpoint graph.initial =
      .cont ((fun value => value), owner, state, resource, capability, (), live, 0#usize))
    {word : List Scoped.Action} {next : Scoped.State}
    (path : Scoped.system.Path word (CoordinationGraph.source graph).initial next) :
    ∃ after, next = CoordinationGraph.state graph after ∧
      CoordinationGraph.Available graph after ∧
      ∀ output, meaning.endpoint (after.phase.vertex graph) = .done output →
        scheduled_retry.finish_scheduled operation
          ⟨owner, state, ⟨resource, capability⟩, ()⟩ live replacements =
          .ok (output.1,
            fun final => runtime.Retiring.mk owner state ⟨output.2.2 final, capability⟩ (),
            output.2.1) := by
  obtain ⟨after, same, available, calls⟩ := meaning.run_project path
  refine ⟨after, same, available, ?_⟩
  intro output final
  rw [initial, final] at calls
  exact calls_schedule_erasure operation replacements owner state resource capability live calls

end Minerva.Verification.Issy.LifecycleInterpretation

/-- info: 'Minerva.Verification.Issy.LifecycleInterpretation.calls_schedule_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleInterpretation.calls_schedule_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleInterpretation.process_schedule_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleInterpretation.process_schedule_erasure
