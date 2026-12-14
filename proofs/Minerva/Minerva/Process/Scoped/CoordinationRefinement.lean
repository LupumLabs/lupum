import Minerva.Process.Scoped.CoordinationCorrespondence
import Minerva.Process.Scoped.CoordinationSource

/-!
# Graph paths and finite binary executions

Markers project to graph edges; rendezvous steps stutter. Every graph path has
a binary realization with one initial rendezvous and three steps per edge.
Terminality is an outcome designation, not a claim that dormant syntax vanished.
-/

namespace Minerva.Process.Scoped.CoordinationGraph

variable {vertices edges : ℕ} (graph : Graph vertices edges)

def observed : Action → List (Fin edges)
  | .silent id => if valid : id.index < edges then [⟨id.index, valid⟩] else []
  | .communicate _ _ => []

theorem Advance.project {before after : Configuration vertices edges} {action : Action}
    (step : Advance graph before action after) :
    graph.system.Path (observed action) (before.phase.vertex graph) (after.phase.vertex graph) := by
  cases step with
  | enter ticket rest =>
      change graph.system.Path [] (ticket.vertex graph) ((opened graph _).vertex graph)
      rw [opened_vertex]
      exact .nil _
  | race vertex edge rest source =>
      change graph.system.Path [] vertex (graph.source edge)
      rw [source]
      exact .nil _
  | mark edge rest =>
      change graph.system.Path (observed (markerAction edge)) (graph.source edge) (graph.target edge)
      simp only [observed, markerAction, dif_pos edge.isLt]
      exact .cons ⟨rfl, rfl⟩ (.nil _)

theorem path_project {before after : Configuration vertices edges} {word : List Action}
    (path : (machine graph).Path word before after) :
    graph.system.Path (word.flatMap observed) (before.phase.vertex graph) (after.phase.vertex graph) := by
  induction path with
  | nil => exact .nil _
  | cons step tail ih => exact (step.project graph).append ih

theorem run_project {word : List Action} {next : State}
    (path : Scoped.system.Path word (source graph).initial next) :
    ∃ after, next = state graph after ∧ Available graph after ∧
      graph.system.Path (word.flatMap observed) graph.initial (after.phase.vertex graph) := by
  obtain ⟨after, run, same⟩ := (run_iff graph word next).mp path
  exact ⟨after, same, path_available graph run, path_project graph run⟩

def edgeWord (edge : Fin edges) : List Action :=
  [raceAction (graph.source edge) edge, markerAction edge, entryAction graph (.edge edge)]

private theorem lift_edge {before : Configuration vertices edges} {vertex : Fin vertices}
    (available : Available graph before) (phase : before.phase = opened graph vertex)
    (edge : Fin edges) (source : graph.source edge = vertex) :
    ∃ after, (machine graph).Path (edgeWord graph edge) before after ∧
      after.phase = opened graph (graph.target edge) ∧ Available graph after := by
  have nonempty : graph.outgoing vertex ≠ [] := by
    intro empty
    have member := (graph.mem_outgoing vertex edge).mpr source
    simp [empty] at member
  have racing : before.phase = .race vertex := by simpa [opened, nonempty] using phase
  obtain ⟨rest, pool⟩ := Multiset.exists_cons_of_mem ((available.race vertex racing).2 edge source)
  have beforeEq : before = ⟨.race vertex, .race edge ::ₘ rest⟩ := by
    cases before
    simp_all
  subst before
  have choose := Advance.race (graph := graph) vertex edge rest source
  have mark := Advance.mark (graph := graph) edge rest
  have ready := mark.available graph (choose.available graph available)
  obtain ⟨remaining, server⟩ := Multiset.exists_cons_of_mem (ready.entry (.edge edge) rfl)
  have enter : Advance graph ⟨.enter (.edge edge), rest⟩ (entryAction graph (.edge edge))
      ⟨opened graph (graph.target edge), receivers graph (graph.target edge) + remaining⟩ := by
    dsimp only at server
    rw [server]
    exact .enter (.edge edge) remaining
  refine ⟨_, ?_, rfl, enter.available graph ready⟩
  simpa [edgeWord, source] using
    MinervaOrder.Spine.LTS.Path.cons choose (.cons mark (.cons enter (.nil _)))

private theorem lift_path {start finish : Fin vertices} {word : List (Fin edges)}
    (path : graph.system.Path word start finish) {before : Configuration vertices edges}
    (available : Available graph before) (phase : before.phase = opened graph start) :
    ∃ after, (machine graph).Path (word.flatMap (edgeWord graph)) before after ∧
      after.phase = opened graph finish ∧ Available graph after := by
  induction path generalizing before with
  | nil => exact ⟨before, .nil _, phase, available⟩
  | @cons edge first middle last word step tail ih =>
      obtain ⟨middleConfig, firstPath, phase', available'⟩ := lift_edge graph available phase edge step.1.symm
      obtain ⟨after, rest, final, available''⟩ := ih available' (by simpa [step.2] using phase')
      exact ⟨after, firstPath.append rest, final, available''⟩

theorem realize {word : List (Fin edges)} {finish : Fin vertices}
    (path : graph.system.Path word graph.initial finish) :
    ∃ after, Scoped.system.Path (entryAction graph .initial :: word.flatMap (edgeWord graph))
      (source graph).initial (state graph after) ∧ after.phase = opened graph finish ∧
      Available graph after := by
  have available := initial_available graph
  obtain ⟨rest, pool⟩ := Multiset.exists_cons_of_mem (available.entry .initial rfl)
  have enter : Advance graph (initial graph) (entryAction graph .initial)
      ⟨opened graph graph.initial, receivers graph graph.initial + rest⟩ := by
    have same : initial graph = ⟨.enter .initial, .entry graph.initial ::ₘ rest⟩ := by
      simp only [initial] at pool ⊢
      rw [pool]
      rfl
    rw [same]
    exact .enter .initial rest
  obtain ⟨after, remaining, phase, final⟩ := lift_path graph path (enter.available graph available) rfl
  refine ⟨after, ?_, phase, final⟩
  exact (run_iff graph _ _).mpr ⟨after, .cons enter remaining, rfl⟩

theorem realization_length (word : List (Fin edges)) :
    (entryAction graph .initial :: word.flatMap (edgeWord graph)).length = 1 + 3 * word.length := by
  suffices (word.flatMap (edgeWord graph)).length = 3 * word.length by simp [this, Nat.add_comm]
  induction word with
  | nil => rfl
  | cons edge rest ih =>
      simp [edgeWord, ih, Nat.mul_add, Nat.add_comm]
      omega

theorem terminal_iff (config : Configuration vertices edges) (available : Available graph config) :
    Scoped.system.Terminal (state graph config) ↔ ∃ vertex, config.phase = .done vertex := by
  rw [← available_terminal_iff graph config available]
  constructor
  · intro terminal action next step
    exact terminal action (state graph next) ((step_iff graph _ _ _).mpr ⟨next, step, rfl⟩)
  · intro terminal action next step
    obtain ⟨after, advance, _⟩ := (step_iff graph _ _ _).mp step
    exact terminal action after advance

theorem terminal_vertex {config : Configuration vertices edges}
    (available : Available graph config) (terminal : Scoped.system.Terminal (state graph config)) :
    graph.system.Terminal (config.phase.vertex graph) := by
  obtain ⟨vertex, phase⟩ := (terminal_iff graph config available).mp terminal
  have empty := available.done vertex phase
  intro edge next step
  have source : graph.source edge = vertex := by simpa [phase, Phase.vertex] using step.1.symm
  have member := (graph.mem_outgoing vertex edge).mpr source
  simp [empty] at member

theorem realize_terminal {word : List (Fin edges)} {finish : Fin vertices}
    (path : graph.system.Path word graph.initial finish) (terminal : graph.system.Terminal finish) :
    ∃ after, Scoped.system.Path (entryAction graph .initial :: word.flatMap (edgeWord graph))
      (source graph).initial (state graph after) ∧ Scoped.system.Terminal (state graph after) := by
  obtain ⟨after, run, phase, available⟩ := realize graph path
  refine ⟨after, run, (terminal_iff graph after available).mpr ⟨finish, ?_⟩⟩
  simpa [opened, (graph.terminal_iff_outgoing_nil finish).mp terminal] using phase

theorem path_rank_le {before after : Configuration vertices edges} {word : List Action}
    (path : (machine graph).Path word before after) :
    graph.rank (after.phase.vertex graph) ≤ graph.rank (before.phase.vertex graph) := by
  induction path with
  | nil => exact le_rfl
  | cons step tail ih => exact le_trans ih (step.rank_le graph)

/-- A retired race channel cannot consume another receiver. -/
theorem retired_race {before after : Configuration vertices edges} {word : List Action}
    (path : (machine graph).Path word before after) (edge : Fin edges)
    (retired : graph.rank (before.phase.vertex graph) < graph.rank (graph.source edge)) :
    Prefix.input ⟨vertices + edge.val⟩ ∉ Scoped.consumed word := by
  induction path with
  | nil => simp [Scoped.consumed]
  | @cons action first middle last word step tail ih =>
      have lower := lt_of_le_of_lt (step.rank_le graph) retired
      have remaining := ih lower
      simp only [Scoped.consumed, Multiset.mem_add, not_or]
      refine ⟨?_, remaining⟩
      cases step with
      | enter ticket rest =>
          simp [entryAction, Action.consumed, InputId.mk.injEq]
          omega
      | race vertex chosen rest source =>
          simp only [raceAction, Action.consumed]
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prefix.input.injEq,
            InputId.mk.injEq, reduceCtorEq, false_or]
          intro equal
          have same : edge = chosen := Fin.ext (by omega)
          simp [Phase.vertex, same, source] at retired
      | mark => simp [markerAction, Action.consumed]

theorem selected_race_quiet (chosen other : Fin edges)
    (sameSource : graph.source other = graph.source chosen)
    {pool : Multiset (Listener vertices edges)} {after : Configuration vertices edges}
    {word : List Action} (path : (machine graph).Path word ⟨.mark chosen, pool⟩ after) :
    Prefix.input ⟨vertices + other.val⟩ ∉ Scoped.consumed word := by
  cases path with
  | nil => simp [Scoped.consumed]
  | cons first tail =>
      cases first
      have lower : graph.rank (graph.target chosen) < graph.rank (graph.source other) := by
        rw [sameSource]
        exact graph.decreases chosen
      simpa [Scoped.consumed, markerAction, Action.consumed] using retired_race graph tail other lower

def Phase.administration : Phase vertices edges → ℕ
  | .enter _ => 2
  | .race _ => 1
  | .mark _ | .done _ => 0

theorem unmarked_length {before after : Configuration vertices edges} {word : List Action}
    (path : (machine graph).Path word before after) (unmarked : word.flatMap (observed (edges := edges)) = []) :
    word.length ≤ before.phase.administration := by
  induction path with
  | nil => exact Nat.zero_le _
  | cons first tail ih =>
      simp only [List.flatMap_cons, List.append_eq_nil_iff] at unmarked
      have remaining := ih unmarked.2
      cases first with
      | enter ticket rest =>
          simp only [opened] at remaining
          split at remaining <;> simp_all [Phase.administration]
      | race => simpa [Phase.administration] using Nat.succ_le_succ remaining
      | mark edge => simp [observed, markerAction, edge.isLt] at unmarked

theorem unmarked_process_length {config : Configuration vertices edges} {next : State}
    {word : List Action} (path : Scoped.system.Path word (state graph config) next)
    (unmarked : word.flatMap (observed (edges := edges)) = []) : word.length ≤ 2 := by
  obtain ⟨after, run, _⟩ := (path_iff graph config word next).mp path
  have bound := unmarked_length graph run unmarked
  cases phase : config.phase <;> simp_all [Phase.administration]; omega

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Advance.project' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Advance.project

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.path_project' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.path_project

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.run_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.run_project

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.realize

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.realization_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.realization_length

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.terminal_iff

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.terminal_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.terminal_vertex

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.realize_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.realize_terminal

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.path_rank_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.path_rank_le

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.retired_race' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.retired_race

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.selected_race_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.selected_race_quiet

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.unmarked_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.unmarked_length

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.unmarked_process_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.unmarked_process_length
