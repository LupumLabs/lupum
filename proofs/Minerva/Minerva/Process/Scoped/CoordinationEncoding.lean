import Minerva.Process.Scoped.CoordinationGraph

/-!
# One-shot graph servers in the scoped calculus

Each vertex has an entry channel and a private race channel. The sole control
output selects one receiver. Losing receivers contain guarded syntax only;
they own no resources, callbacks or cleanup obligations.
-/

namespace Minerva.Process.Scoped.CoordinationGraph

variable {vertices edges : ℕ} (graph : Graph vertices edges)

structure Channels (vertices scope : ℕ) where
  entry : Fin vertices → Fin scope
  race : Fin vertices → Fin scope
  dummy : Fin scope

def Channels.shift {n : ℕ} (names : Channels vertices n) : Channels vertices (n + 1) :=
  ⟨Fin.succ ∘ names.entry, Fin.succ ∘ names.race, names.dummy.succ⟩

def successor {n : ℕ} (names : Channels vertices n) (edge : Fin edges) : Process n :=
  .output (Ticket.edge edge |>.output (vertices := vertices))
    (names.entry (graph.target edge)) names.dummy .zero

def branch {n : ℕ} (names : Channels vertices n) (edge : Fin edges) : Process n :=
  .input ⟨vertices + edge.val⟩ (names.race (graph.source edge))
    (.silent ⟨edge.val⟩ (successor graph names.shift edge))

def vertexBody {n : ℕ} (names : Channels vertices n) (vertex : Fin vertices) : Process n :=
  if graph.outgoing vertex = [] then .zero else
    .parallel (.output ⟨1 + vertex.val⟩ (names.race vertex) names.dummy .zero)
      (((graph.outgoing vertex).map (branch graph names)).foldr .parallel .zero)

def server {n : ℕ} (names : Channels vertices n) (vertex : Fin vertices) : Process n :=
  .input ⟨vertex.val⟩ (names.entry vertex) (vertexBody graph names.shift vertex)

def program {n : ℕ} (names : Channels vertices n) : Process n :=
  .parallel (.output ⟨0⟩ (names.entry graph.initial) names.dummy .zero)
    (((List.finRange vertices).map (server graph names)).foldr .parallel .zero)

def channels : Channels vertices (2 * vertices + 1) where
  entry vertex := (⟨vertex.val, by omega⟩ : Fin (2 * vertices + 1)).rev
  race vertex := (⟨vertices + vertex.val, by omega⟩ : Fin (2 * vertices + 1)).rev
  dummy := (⟨2 * vertices, by omega⟩ : Fin (2 * vertices + 1)).rev

def close : (n : ℕ) → Process n → Process 0
  | 0, body => body
  | n + 1, body => close n (.restrict ⟨n⟩ body)

def encoded : Process 0 := close (2 * vertices + 1) (program graph channels)

def environment (n : ℕ) : Environment n := fun index => ⟨index.rev.val⟩

def received : Environment (2 * vertices + 1 + 1) :=
  (environment (2 * vertices + 1)).extend ⟨2 * vertices⟩

def selected : Environment (2 * vertices + 1 + 1 + 1) :=
  received.extend ⟨2 * vertices⟩

def listener : Listener vertices edges → Closure
  | .entry vertex => .input ⟨vertex.val⟩ (channels.entry vertex)
      (vertexBody graph channels.shift vertex) (environment (2 * vertices + 1))
  | .race edge => .input ⟨vertices + edge.val⟩ (channels.shift.race (graph.source edge))
      (.silent ⟨edge.val⟩ (successor graph channels.shift.shift edge)) received

def token : Phase vertices edges → Multiset Closure
  | .enter .initial =>
      {.output ⟨0⟩ (channels.entry graph.initial) channels.dummy .zero
        (environment (2 * vertices + 1))}
  | .enter (.edge edge) =>
      {.output (Ticket.edge edge |>.output (vertices := vertices))
        (channels.shift.shift.entry (graph.target edge)) channels.shift.shift.dummy .zero selected}
  | .race vertex =>
      {.output ⟨1 + vertex.val⟩ (channels.shift.race vertex) channels.shift.dummy .zero received}
  | .mark edge => {.silent ⟨edge.val⟩ (successor graph channels.shift.shift edge) selected}
  | .done _ => 0

def allocation : Multiset Origin := ((List.range (2 * vertices + 1)).map Origin.mk : List Origin)

def state (config : Configuration vertices edges) : State :=
  ⟨token graph config.phase + config.listeners.map (listener graph), allocation (vertices := vertices)⟩

theorem listener_inputs (pool : Multiset (Listener vertices edges)) :
    InputsOnly (pool.map (listener graph)) := by
  intro closure member
  obtain ⟨receiver, _, rfl⟩ := Multiset.mem_map.mp member
  cases receiver <;> exact ⟨_, _, _, _, _, rfl⟩

private theorem expose_parallel {n : ℕ} (processes : List (Process n)) (env : Environment n) :
    expose (processes.foldr .parallel .zero) env =
      ⟨(processes.map (fun process => (expose process env).active)).sum,
        (processes.map (fun process => (expose process env).allocated)).sum⟩ := by
  induction processes with
  | nil => rfl
  | cons process rest ih => simp [expose, ih, State.merge]

private theorem sum_singletons {α β : Type*} (items : List α) (f : α → β) :
    (items.map (fun item => ({f item} : Multiset β))).sum = (items.map f : List β) := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp [ih]

theorem expose_body (vertex : Fin vertices) :
    expose (vertexBody graph channels.shift vertex) received =
      ⟨token graph (opened graph vertex) + (receivers graph vertex).map (listener graph), 0⟩ := by
  unfold vertexBody opened
  split
  · rename_i empty
    simp [token, receivers, empty, expose]
  · simp [expose, expose_parallel, token, receivers, branch, successor, listener,
      State.pending, State.merge, Multiset.map_coe, Function.comp_def, sum_singletons]

private theorem environment_extend (n : ℕ) :
    (environment n).extend ⟨n⟩ = environment (n + 1) := by
  funext index
  refine Fin.cases ?_ (fun index => ?_) index
  · simp [environment, Environment.extend]
  · simp only [environment, Environment.extend, Fin.cases_succ, Fin.val_rev, Fin.val_succ]
    congr 1
    omega

theorem expose_close (n : ℕ) (process : Process n) :
    expose (close n process) Fin.elim0 =
      ⟨(expose process (environment n)).active,
        ((List.range n).map Origin.mk : List Origin) + (expose process (environment n)).allocated⟩ := by
  induction n with
  | zero =>
      have env : (Fin.elim0 : Environment 0) = environment 0 := funext fun index => index.elim0
      simp [close, env]
  | succ n ih =>
      rw [close, ih, expose, environment_extend]
      simp [List.range_succ, List.map_append, ← Multiset.coe_add,
        ← Multiset.singleton_add, add_comm, add_left_comm]

theorem initial_state : expose (encoded graph) Fin.elim0 = state graph (initial graph) := by
  rw [encoded, expose_close]
  simp [program, expose, expose_parallel, initial, state, token, listener,
    server, State.merge, State.pending, allocation, Multiset.map_coe, Function.comp_def,
    sum_singletons]

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.listener_inputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.listener_inputs

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.expose_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.expose_body

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.expose_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.expose_close

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.initial_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.initial_state
