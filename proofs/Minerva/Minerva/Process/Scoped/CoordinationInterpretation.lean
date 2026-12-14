import Minerva.Process.Scoped.CoordinationRefinement

/-! Graph edges interpreted by witnessed steps of an existing transition system. -/

namespace Minerva.Process.Scoped.CoordinationGraph

open MinervaOrder.Spine

universe u v

structure Interpretation {S : Type u} {A : Type v} {vertices edges : ℕ}
    (graph : Graph vertices edges) (semantics : LTS S A) where
  endpoint : Fin vertices → S
  event : Fin edges → A
  steps : ∀ edge, semantics.step (endpoint (graph.source edge)) (event edge)
    (endpoint (graph.target edge))

variable {S : Type u} {A : Type v} {vertices edges : ℕ}
  {graph : Graph vertices edges} {semantics : LTS S A}

theorem Interpretation.path_project (meaning : Interpretation graph semantics)
    {start finish : Fin vertices} {word : List (Fin edges)}
    (path : graph.system.Path word start finish) :
    semantics.Path (word.map meaning.event) (meaning.endpoint start) (meaning.endpoint finish) := by
  induction path with
  | nil => exact .nil _
  | cons step tail ih =>
      exact .cons (by simpa only [step.1, step.2] using meaning.steps _) ih

theorem Interpretation.run_project (meaning : Interpretation graph semantics)
    {word : List Scoped.Action} {next : Scoped.State}
    (path : Scoped.system.Path word (source graph).initial next) :
    ∃ after, next = state graph after ∧ Available graph after ∧
      semantics.Path ((word.flatMap observed).map meaning.event)
        (meaning.endpoint graph.initial) (meaning.endpoint (after.phase.vertex graph)) := by
  obtain ⟨after, same, available, run⟩ := CoordinationGraph.run_project graph path
  exact ⟨after, same, available, meaning.path_project run⟩

theorem Interpretation.realize (meaning : Interpretation graph semantics)
    {word : List (Fin edges)} {finish : Fin vertices}
    (path : graph.system.Path word graph.initial finish) :
    ∃ after, Scoped.system.Path (entryAction graph .initial :: word.flatMap (edgeWord graph))
      (source graph).initial (state graph after) ∧
      after.phase = opened graph finish ∧ Available graph after ∧
      semantics.Path (word.map meaning.event)
        (meaning.endpoint graph.initial) (meaning.endpoint finish) := by
  obtain ⟨after, run, phase, available⟩ := CoordinationGraph.realize graph path
  exact ⟨after, run, phase, available, meaning.path_project path⟩

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.path_project' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.path_project

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.run_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.run_project

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.realize
