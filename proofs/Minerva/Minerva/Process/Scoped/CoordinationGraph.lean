import Minerva.Process.Scoped.InputFrame
import Mathlib.Data.List.FinRange

/-!
# Finite acyclic coordination graphs

Vertices describe complete closed coordination states. Edge identities survive
equal external labels. A decreasing rank rules out revisiting a one-shot server.
The token and receiver pool record the emitter's administrative stages; they do
not carry native resource authority.
-/

namespace Minerva.Process.Scoped.CoordinationGraph

structure Graph (vertices edges : ℕ) where
  initial : Fin vertices
  source : Fin edges → Fin vertices
  target : Fin edges → Fin vertices
  rank : Fin vertices → ℕ
  decreases : ∀ edge, rank (target edge) < rank (source edge)

variable {vertices edges : ℕ} (graph : Graph vertices edges)

def Graph.system : MinervaOrder.Spine.LTS (Fin vertices) (Fin edges) :=
  ⟨fun before edge after => before = graph.source edge ∧ after = graph.target edge⟩

def Graph.outgoing (vertex : Fin vertices) : List (Fin edges) :=
  (List.finRange edges).filter (fun edge => graph.source edge = vertex)

@[simp] theorem Graph.mem_outgoing (vertex : Fin vertices) (edge : Fin edges) :
    edge ∈ graph.outgoing vertex ↔ graph.source edge = vertex := by
  simp [Graph.outgoing]

theorem Graph.outgoing_nodup (vertex : Fin vertices) :
    (graph.outgoing vertex).Nodup := (List.nodup_finRange edges).filter _

theorem Graph.terminal_iff_outgoing_nil (vertex : Fin vertices) :
    graph.system.Terminal vertex ↔ graph.outgoing vertex = [] := by
  constructor
  · intro terminal
    by_contra nonempty
    obtain ⟨edge, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact terminal edge (graph.target edge) ⟨(graph.mem_outgoing vertex edge).mp member |>.symm, rfl⟩
  · intro empty edge next step
    have member := (graph.mem_outgoing vertex edge).mpr step.1.symm
    simp [empty] at member

inductive Listener (vertices edges : ℕ)
  | entry (vertex : Fin vertices)
  | race (edge : Fin edges)
  deriving DecidableEq

/-- Entry outputs come either from the initial token or a selected edge. -/
inductive Ticket (edges : ℕ)
  | initial
  | edge (edge : Fin edges)
  deriving DecidableEq

def Ticket.vertex : Ticket edges → Fin vertices
  | .initial => graph.initial
  | .edge e => graph.target e

def Ticket.output : Ticket edges → OutputId
  | .initial => ⟨0⟩
  | .edge e => ⟨1 + vertices + e.val⟩

inductive Phase (vertices edges : ℕ)
  | enter (ticket : Ticket edges)
  | race (vertex : Fin vertices)
  | mark (edge : Fin edges)
  | done (vertex : Fin vertices)
  deriving DecidableEq

def Phase.vertex : Phase vertices edges → Fin vertices
  | .enter ticket => ticket.vertex graph
  | .race vertex | .done vertex => vertex
  | .mark edge => graph.source edge

structure Configuration (vertices edges : ℕ) where
  phase : Phase vertices edges
  listeners : Multiset (Listener vertices edges)

def entryAction (ticket : Ticket edges) : Action :=
  .communicate (ticket.output (vertices := vertices)) ⟨(ticket.vertex graph).val⟩

def raceAction (vertex : Fin vertices) (edge : Fin edges) : Action :=
  .communicate ⟨1 + vertex.val⟩ ⟨vertices + edge.val⟩

def markerAction (edge : Fin edges) : Action := .silent ⟨edge.val⟩

def opened (vertex : Fin vertices) : Phase vertices edges :=
  if graph.outgoing vertex = [] then .done vertex else .race vertex

def receivers (vertex : Fin vertices) : Multiset (Listener vertices edges) :=
  ((graph.outgoing vertex).map Listener.race : List (Listener vertices edges))

def initial (_ : Graph vertices edges) : Configuration vertices edges :=
  ⟨.enter .initial, ((List.finRange vertices).map Listener.entry : List (Listener vertices edges))⟩

inductive Advance : Configuration vertices edges → Action → Configuration vertices edges → Prop
  | enter (ticket : Ticket edges) (rest : Multiset (Listener vertices edges)) :
      Advance ⟨.enter ticket, .entry (ticket.vertex graph) ::ₘ rest⟩ (entryAction graph ticket)
        ⟨opened graph (ticket.vertex graph), receivers graph (ticket.vertex graph) + rest⟩
  | race (vertex : Fin vertices) (edge : Fin edges) (rest : Multiset (Listener vertices edges))
      (source : graph.source edge = vertex) :
      Advance ⟨.race vertex, .race edge ::ₘ rest⟩ (raceAction vertex edge) ⟨.mark edge, rest⟩
  | mark (edge : Fin edges) (rest : Multiset (Listener vertices edges)) :
      Advance ⟨.mark edge, rest⟩ (markerAction edge) ⟨.enter (.edge edge), rest⟩

def machine : MinervaOrder.Spine.LTS (Configuration vertices edges) Action := ⟨Advance graph⟩

/-- Every lower-ranked entry server remains available. -/
structure Available (config : Configuration vertices edges) : Prop where
  future : ∀ vertex, graph.rank vertex < graph.rank (config.phase.vertex graph) →
    Listener.entry vertex ∈ config.listeners
  entry : ∀ ticket, config.phase = .enter ticket → .entry (ticket.vertex graph) ∈ config.listeners
  race : ∀ vertex, config.phase = .race vertex → graph.outgoing vertex ≠ [] ∧
    ∀ edge, graph.source edge = vertex → .race edge ∈ config.listeners
  done : ∀ vertex, config.phase = .done vertex → graph.outgoing vertex = []

theorem initial_available : Available graph (initial graph) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro vertex _; simp [initial]
  · intro ticket phase
    cases phase
    simp [initial, Ticket.vertex]
  · intro vertex phase; cases phase
  · intro vertex phase; cases phase

theorem opened_vertex (vertex : Fin vertices) : (opened graph vertex).vertex graph = vertex := by
  unfold opened
  split <;> rfl

theorem Advance.rank_le {before after : Configuration vertices edges} {action : Action}
    (step : Advance graph before action after) :
    graph.rank (after.phase.vertex graph) ≤ graph.rank (before.phase.vertex graph) := by
  cases step with
  | enter ticket rest =>
      change graph.rank ((opened graph (ticket.vertex graph)).vertex graph) ≤ _
      rw [opened_vertex]
      exact le_rfl
  | race vertex edge rest source => simp [Phase.vertex, source]
  | mark edge => exact Nat.le_of_lt (graph.decreases edge)

theorem Advance.available {before after : Configuration vertices edges} {action : Action}
    (step : Advance graph before action after) (available : Available graph before) :
    Available graph after := by
  cases step with
  | enter ticket rest =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro vertex lower
        change graph.rank vertex < graph.rank ((opened graph (ticket.vertex graph)).vertex graph) at lower
        rw [opened_vertex] at lower
        have member := available.future vertex lower
        have separate : vertex ≠ ticket.vertex graph := by
          intro same
          simp [same] at lower
        exact Multiset.mem_add.mpr (Or.inr (by simpa [separate] using member))
      · intro next phase
        unfold opened at phase
        split at phase <;> cases phase
      · intro vertex phase
        have same : vertex = ticket.vertex graph := by
          unfold opened at phase
          split at phase <;> simp_all
        subst vertex
        refine ⟨?_, ?_⟩
        · unfold opened at phase
          split at phase <;> simp_all
        · intro edge source
          exact Multiset.mem_add.mpr (Or.inl (by simp [receivers, source]))
      · intro vertex phase
        unfold opened at phase
        split at phase <;> simp_all
  | race vertex edge rest source =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro next lower
        have member := available.future next (by simpa [Phase.vertex, source] using lower)
        simpa using member
      · intro ticket phase; cases phase
      · intro next phase; cases phase
      · intro next phase; cases phase
  | mark edge rest =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro vertex lower
        exact available.future vertex (lt_trans lower (graph.decreases edge))
      · intro ticket phase
        cases phase
        exact available.future (graph.target edge) (graph.decreases edge)
      · intro vertex phase; cases phase
      · intro vertex phase; cases phase

theorem path_available {word : List Action} {config : Configuration vertices edges}
    (path : (machine graph).Path word (initial graph) config) : Available graph config := by
  have transfer : ∀ {start finish : Configuration vertices edges} {actions : List Action},
      (machine graph).Path actions start finish → Available graph start → Available graph finish := by
    intro start finish actions run
    induction run with
    | nil => exact id
    | cons step tail ih => exact fun available => ih (step.available graph available)
  exact transfer path (initial_available graph)

theorem available_terminal_iff (config : Configuration vertices edges)
    (available : Available graph config) :
    (machine graph).Terminal config ↔ ∃ vertex, config.phase = .done vertex := by
  constructor
  · intro terminal
    cases config with
    | mk phase listeners =>
      cases phase with
      | done vertex => exact ⟨vertex, rfl⟩
      | enter ticket =>
          obtain ⟨rest, equation⟩ := Multiset.exists_cons_of_mem (available.entry ticket rfl)
          exact False.elim (terminal _ _ (equation ▸ Advance.enter (graph := graph) ticket rest))
      | mark edge => exact False.elim (terminal _ _ (Advance.mark (graph := graph) edge listeners))
      | race vertex =>
          obtain ⟨nonempty, present⟩ := available.race vertex rfl
          obtain ⟨edge, member⟩ := List.exists_mem_of_ne_nil _ nonempty
          have source := (graph.mem_outgoing vertex edge).mp member
          obtain ⟨rest, equation⟩ := Multiset.exists_cons_of_mem (present edge source)
          exact False.elim (terminal _ _ (equation ▸ Advance.race (graph := graph) vertex edge rest source))
  · rintro ⟨vertex, phase⟩ action next step
    cases step <;> cases phase

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Graph.mem_outgoing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Graph.mem_outgoing

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Graph.outgoing_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Graph.outgoing_nodup

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Graph.terminal_iff_outgoing_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Graph.terminal_iff_outgoing_nil

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.initial_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.initial_available

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.opened_vertex' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.opened_vertex

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Advance.rank_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Advance.rank_le

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Advance.available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Advance.available

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.path_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.path_available

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.available_terminal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.available_terminal_iff
