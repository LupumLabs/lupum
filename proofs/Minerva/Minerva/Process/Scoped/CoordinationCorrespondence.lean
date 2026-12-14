import Minerva.Process.Scoped.CoordinationEncoding

/-!
# Exact binary reductions of coordination servers

Every reduction is an entry rendezvous, a race rendezvous or an edge marker.
The receiver pool is retained exactly, including dormant losing branches.
-/

namespace Minerva.Process.Scoped.CoordinationGraph

variable {vertices edges : ℕ} (graph : Graph vertices edges)

private theorem map_receiver {pool : Multiset (Listener vertices edges)} {closure : Closure}
    {rest : Multiset Closure} (equation : pool.map (listener graph) = closure ::ₘ rest) :
    ∃ receiver remaining, pool = receiver ::ₘ remaining ∧
      closure = listener graph receiver ∧ rest = remaining.map (listener graph) := by
  have member : closure ∈ pool.map (listener graph) := by rw [equation]; simp
  obtain ⟨receiver, member, same⟩ := Multiset.mem_map.mp member
  obtain ⟨remaining, poolEq⟩ := Multiset.exists_cons_of_mem member
  refine ⟨receiver, remaining, poolEq, same.symm, ?_⟩
  rw [poolEq, Multiset.map_cons, same] at equation
  exact (Multiset.cons_inj_right _).mp equation.symm

private theorem entry_step_iff {n : ℕ} (vertex : Fin vertices) (output : OutputId)
    (subject payload : Fin n) (env : Environment n)
    (channel : env subject = ⟨vertex.val⟩) (value : env payload = ⟨2 * vertices⟩)
    (pool : Multiset (Listener vertices edges)) (action : Action) (next : State) :
    Step ⟨.output output subject payload .zero env ::ₘ pool.map (listener graph), allocation (vertices := vertices)⟩
      action next ↔
      ∃ rest, pool = .entry vertex ::ₘ rest ∧ action = .communicate output ⟨vertex.val⟩ ∧
        next = state graph ⟨opened graph vertex, receivers graph vertex + rest⟩ := by
  rw [(listener_inputs graph pool).output_step_iff]
  constructor
  · rintro ⟨m, input, receiver, body, recipient, rest, poolEq, compatible, rfl, rfl⟩
    obtain ⟨actor, remaining, samePool, sameClosure, sameRest⟩ := map_receiver graph poolEq
    cases actor with
    | entry other =>
        simp only [listener] at sameClosure
        cases sameClosure
        have same : vertex = other := by
          rw [channel] at compatible
          simpa [channels, environment, Origin.mk.injEq, Fin.ext_iff] using compatible
        subst other
        refine ⟨remaining, samePool, rfl, ?_⟩
        rw [value, sameRest]
        change (expose .zero env |>.merge
          (expose (vertexBody graph channels.shift vertex) received)).merge _ = _
        rw [expose_body]
        simp [expose, state, State.merge, add_assoc]
    | race edge =>
        simp only [listener] at sameClosure
        cases sameClosure
        rw [channel] at compatible
        have impossible : vertex.val = vertices + (graph.source edge).val := by
          simpa [received, environment, Channels.shift, channels, Environment.extend,
            Function.comp_def] using congrArg Origin.index compatible
        omega
  · rintro ⟨rest, rfl, rfl, rfl⟩
    refine ⟨_, ⟨vertex.val⟩, channels.entry vertex, vertexBody graph channels.shift vertex,
      environment (2 * vertices + 1), rest.map (listener graph), by simp [listener], ?_, rfl, ?_⟩
    · simpa [environment, channels] using channel
    · rw [value]
      change _ = (expose .zero env |>.merge
        (expose (vertexBody graph channels.shift vertex) received)).merge _
      rw [expose_body]
      simp [expose, state, State.merge, add_assoc]

private theorem race_step_iff (vertex : Fin vertices)
    (pool : Multiset (Listener vertices edges)) (action : Action) (next : State) :
    Step (state graph ⟨.race vertex, pool⟩) action next ↔
      ∃ edge rest, graph.source edge = vertex ∧ pool = .race edge ::ₘ rest ∧
        action = raceAction vertex edge ∧ next = state graph ⟨.mark edge, rest⟩ := by
  change Step ⟨.output ⟨1 + vertex.val⟩ (channels.shift.race vertex) channels.shift.dummy
    .zero received ::ₘ pool.map (listener graph), allocation (vertices := vertices)⟩ action next ↔ _
  rw [(listener_inputs graph pool).output_step_iff]
  constructor
  · rintro ⟨m, input, receiver, body, recipient, rest, poolEq, compatible, rfl, rfl⟩
    obtain ⟨actor, remaining, samePool, sameClosure, sameRest⟩ := map_receiver graph poolEq
    cases actor with
    | entry other =>
        simp only [listener] at sameClosure
        cases sameClosure
        have impossible : vertices + vertex.val = other.val := by
          simpa [received, environment, Channels.shift, channels, Environment.extend,
            Function.comp_def] using congrArg Origin.index compatible
        omega
    | race edge =>
        simp only [listener] at sameClosure
        cases sameClosure
        have same : graph.source edge = vertex := by
          apply Fin.ext
          have equality := congrArg Origin.index compatible
          simp [received, environment, Channels.shift, channels, Environment.extend,
            Function.comp_def] at equality
          omega
        refine ⟨edge, remaining, same, samePool, rfl, ?_⟩
        rw [sameRest]
        simp [state, token, expose, State.pending, State.merge, selected, received,
          environment, Channels.shift, channels, Environment.extend, Function.comp_def]
  · rintro ⟨edge, rest, source, rfl, rfl, rfl⟩
    refine ⟨_, ⟨vertices + edge.val⟩, channels.shift.race (graph.source edge),
      .silent ⟨edge.val⟩ (successor graph channels.shift.shift edge), received,
      rest.map (listener graph), by simp [listener], ?_, rfl, ?_⟩
    · rw [source]
    · simp [state, token, expose, State.pending, State.merge, selected, received,
        environment, Channels.shift, channels, Environment.extend, Function.comp_def]

private theorem mark_step_iff (edge : Fin edges)
    (pool : Multiset (Listener vertices edges)) (action : Action) (next : State) :
    Step (state graph ⟨.mark edge, pool⟩) action next ↔
      action = markerAction edge ∧ next = state graph ⟨.enter (.edge edge), pool⟩ := by
  change Step ⟨.silent ⟨edge.val⟩ (successor graph channels.shift.shift edge) selected ::ₘ
    pool.map (listener graph), allocation (vertices := vertices)⟩ action next ↔ _
  rw [(listener_inputs graph pool).silent_step_iff]
  rfl

private theorem enter_step_iff (ticket : Ticket edges)
    (pool : Multiset (Listener vertices edges)) (action : Action) (next : State) :
    Step (state graph ⟨.enter ticket, pool⟩) action next ↔
      ∃ rest, pool = .entry (ticket.vertex graph) ::ₘ rest ∧
        action = entryAction graph ticket ∧
        next = state graph ⟨opened graph (ticket.vertex graph),
          receivers graph (ticket.vertex graph) + rest⟩ := by
  cases ticket with
  | initial =>
      exact entry_step_iff graph graph.initial ⟨0⟩ _ _ _
        (by simp [environment, channels]) (by simp [environment, channels]) pool action next
  | edge edge =>
      exact entry_step_iff graph (graph.target edge) _ _ _ _
        (by simp [selected, received, environment, Channels.shift, channels, Environment.extend,
          Function.comp_def])
        (by simp [selected, received, environment, Channels.shift, channels, Environment.extend,
          Function.comp_def]) pool action next

theorem step_iff (config : Configuration vertices edges) (action : Action) (next : State) :
    Step (state graph config) action next ↔
      ∃ after, Advance graph config action after ∧ next = state graph after := by
  constructor
  · intro step
    cases config with
    | mk phase pool =>
      cases phase with
      | enter ticket =>
          obtain ⟨rest, rfl, rfl, rfl⟩ := (enter_step_iff graph ticket pool action next).mp step
          exact ⟨_, .enter ticket rest, rfl⟩
      | race vertex =>
          obtain ⟨edge, rest, source, rfl, rfl, rfl⟩ :=
            (race_step_iff graph vertex pool action next).mp step
          exact ⟨_, .race vertex edge rest source, rfl⟩
      | mark edge =>
          obtain ⟨rfl, rfl⟩ := (mark_step_iff graph edge pool action next).mp step
          exact ⟨_, .mark edge pool, rfl⟩
      | done vertex =>
          exact False.elim ((listener_inputs graph pool).terminal (allocation (vertices := vertices)) action next
            (by simpa [Scoped.system, state, token] using step))
  · rintro ⟨after, advance, rfl⟩
    cases advance with
    | enter ticket rest =>
        exact (enter_step_iff graph _ _ _ _).mpr ⟨rest, rfl, rfl, rfl⟩
    | race vertex edge rest source =>
        exact (race_step_iff graph _ _ _ _).mpr ⟨edge, rest, source, rfl, rfl, rfl⟩
    | mark edge rest => exact (mark_step_iff graph _ _ _ _).mpr ⟨rfl, rfl⟩

theorem path_iff (config : Configuration vertices edges) (word : List Action) (next : State) :
    Scoped.system.Path word (state graph config) next ↔
      ∃ after, (machine graph).Path word config after ∧ next = state graph after := by
  constructor
  · intro path
    generalize equation : state graph config = before at path
    induction path generalizing config with
    | nil => exact ⟨config, .nil _, equation.symm⟩
    | cons first tail ih =>
        rw [← equation] at first
        obtain ⟨middle, advance, represented⟩ := (step_iff graph _ _ _).mp first
        obtain ⟨after, rest, same⟩ := ih middle represented.symm
        exact ⟨after, .cons advance rest, same⟩
  · rintro ⟨after, path, rfl⟩
    induction path with
    | nil => exact .nil _
    | cons first tail ih => exact .cons ((step_iff graph _ _ _).mpr ⟨_, first, rfl⟩) ih

theorem run_iff (word : List Action) (next : State) :
    Scoped.system.Path word (expose (encoded graph) Fin.elim0) next ↔
      ∃ after, (machine graph).Path word (initial graph) after ∧ next = state graph after := by
  rw [initial_state, path_iff]

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.step_iff

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.path_iff

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.run_iff
