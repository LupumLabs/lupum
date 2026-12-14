import Minerva.Process.Scoped.CoordinationInterpretation

/-!
# Outgoing completeness of ranked graph interpretations

An interpretation witnesses the graph's steps. Outgoing completeness additionally
requires every semantic step from every represented vertex to have a graph edge
with the exact event and target. It does not require injective endpoints or events.

The existing `Graph` is finite and acyclic by its decreasing rank. These laws do
not turn arbitrary quivers with loops or cycles into ranked coordination graphs.
Paths retain their ordered words; no observation quotient or native execution,
custody, settlement or liveness contract is introduced.
-/

namespace Minerva.Process.Scoped.CoordinationGraph

open MinervaOrder.Spine

universe u v

variable {S : Type u} {A : Type v} {vertices edges : ℕ}
  {graph : Graph vertices edges} {semantics : LTS S A}

namespace Interpretation

/-- Every outgoing semantic step is represented with its actual event and target. -/
def OutgoingComplete (meaning : Interpretation graph semantics) : Prop :=
  ∀ vertex event next, semantics.step (meaning.endpoint vertex) event next →
    ∃ edge, graph.source edge = vertex ∧ meaning.event edge = event ∧
      meaning.endpoint (graph.target edge) = next

variable (meaning : Interpretation graph semantics)

/-- Lift the complete semantic word without erasing, permuting or adding events. -/
theorem path_lift (complete : meaning.OutgoingComplete)
    {start : Fin vertices} {word : List A} {next : S}
    (path : semantics.Path word (meaning.endpoint start) next) :
    ∃ finish arrows, graph.system.Path arrows start finish ∧
      arrows.map meaning.event = word ∧ meaning.endpoint finish = next := by
  induction word generalizing start next with
  | nil => exact ⟨start, [], .nil _, rfl, (LTS.Path.nil_iff semantics).mp path⟩
  | cons event word ih =>
      obtain ⟨middle, first, rest⟩ := (LTS.Path.cons_iff semantics).mp path
      obtain ⟨edge, source, label, target⟩ := complete start event middle first
      obtain ⟨finish, arrows, lifted, mapped, represented⟩ := ih (target.symm ▸ rest)
      refine ⟨finish, edge :: arrows, .cons ⟨source.symm, rfl⟩ lifted, ?_, represented⟩
      simp only [List.map_cons, label, mapped]

/-- Graph terminality agrees with semantic terminality only under outgoing completeness. -/
theorem terminal_iff (complete : meaning.OutgoingComplete) (vertex : Fin vertices) :
    graph.system.Terminal vertex ↔ semantics.Terminal (meaning.endpoint vertex) := by
  constructor
  · intro terminal event next step
    obtain ⟨edge, source, _, _⟩ := complete vertex event next step
    exact terminal edge (graph.target edge) ⟨source.symm, rfl⟩
  · intro terminal edge next step
    apply terminal (meaning.event edge) (meaning.endpoint next)
    simpa only [step.1, step.2] using meaning.steps edge

/-- Sound interpretations project graph reachability without a completeness premise. -/
theorem reach_project {start finish : Fin vertices}
    (reach : graph.system.Reach start finish) :
    semantics.Reach (meaning.endpoint start) (meaning.endpoint finish) := by
  obtain ⟨word, path⟩ := (LTS.reach_iff_path graph.system).mp reach
  exact (meaning.path_project path).reach

/-- Every state reachable from a represented endpoint is represented by a reachable vertex. -/
theorem reach_lift (complete : meaning.OutgoingComplete) {start : Fin vertices} {next : S}
    (reach : semantics.Reach (meaning.endpoint start) next) :
    ∃ finish, graph.system.Reach start finish ∧ meaning.endpoint finish = next := by
  obtain ⟨word, path⟩ := (LTS.reach_iff_path semantics).mp reach
  obtain ⟨finish, _, lifted, _, represented⟩ := meaning.path_lift complete path
  exact ⟨finish, lifted.reach, represented⟩

/-- Endpoint aliases are retained: reflection selects a vertex rather than fixing one. -/
theorem reach_iff (complete : meaning.OutgoingComplete) {start : Fin vertices} {next : S} :
    semantics.Reach (meaning.endpoint start) next ↔
      ∃ finish, graph.system.Reach start finish ∧ meaning.endpoint finish = next := by
  constructor
  · exact meaning.reach_lift complete
  · rintro ⟨finish, reach, rfl⟩
    exact meaning.reach_project reach

/-- Semantic persistence pulls back along every sound interpretation. -/
theorem persistent_pullback {property : S → Prop} (persistent : semantics.Persistent property) :
    graph.system.Persistent (fun vertex => property (meaning.endpoint vertex)) := by
  intro start finish reach holds
  exact persistent (meaning.reach_project reach) holds

/-- Graph persistence transports to semantic runs starting at a represented endpoint. -/
theorem persistent_at (complete : meaning.OutgoingComplete) {property : S → Prop}
    (persistent : graph.system.Persistent (fun vertex => property (meaning.endpoint vertex)))
    {start : Fin vertices} {next : S}
    (reach : semantics.Reach (meaning.endpoint start) next)
    (holds : property (meaning.endpoint start)) : property next := by
  obtain ⟨finish, lifted, represented⟩ := meaning.reach_lift complete reach
  exact represented ▸ persistent lifted holds

/-- The semantic side is restricted to represented roots, not arbitrary states. -/
theorem persistent_iff (complete : meaning.OutgoingComplete) (property : S → Prop) :
    graph.system.Persistent (fun vertex => property (meaning.endpoint vertex)) ↔
      ∀ start next, semantics.Reach (meaning.endpoint start) next →
        property (meaning.endpoint start) → property next := by
  constructor
  · intro persistent start next reach holds
    exact meaning.persistent_at complete persistent reach holds
  · intro persistent start finish reach holds
    exact persistent start (meaning.endpoint finish) (meaning.reach_project reach) holds

end Interpretation

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.path_lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.path_lift

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.terminal_iff

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.reach_project' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.reach_project

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.reach_lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.reach_lift

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.reach_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.reach_iff

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.persistent_pullback' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.persistent_pullback

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.persistent_at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.persistent_at

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Interpretation.persistent_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Interpretation.persistent_iff
