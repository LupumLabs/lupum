import Minerva.Verification.DependentPayload.WriterModel
import Minerva.Process.Scoped.CoordinationCompleteness

/-!
The closed writer phases interpret a complete ranked coordination graph. Physical
markers name its edges; the interpretation supplies retained logical packet data.
This is not a native trace, resource-authority, or open-context correspondence.
-/

namespace Minerva.Verification.DependentPayload.WriterCoordination

open Aeneas Aeneas.Std
open dependent_writer (Packet)
open MinervaOrder.Spine
open Minerva.Process.Scoped.CoordinationGraph

def system : LTS WriterModel.State WriterModel.Event := ⟨WriterModel.Step⟩

theorem run_iff_path {first last : WriterModel.State} {word : List WriterModel.Event} :
    WriterModel.Run first word last ↔ system.Path word first last := by
  constructor
  · intro run
    induction run with
    | nil _ => exact .nil _
    | cons step _ ih => exact .cons step ih
  · intro path
    induction path with
    | nil => exact .nil _
    | cons step _ ih => exact .cons step ih

def graph : Graph 3 2 where
  initial := 0
  source edge := ⟨edge.val, by omega⟩
  target edge := ⟨edge.val + 1, by omega⟩
  rank vertex := 2 - vertex.val
  decreases edge := by
    change 2 - (edge.val + 1) < 2 - edge.val
    have bound := edge.isLt
    omega

def endpoint (packet : Packet) (oldStore : U32) (vertex : Fin 3) : WriterModel.State :=
  if vertex.val = 0 then .pending packet oldStore
  else if vertex.val = 1 then .written packet else .released packet

def event (packet : Packet) (edge : Fin 2) : WriterModel.Event :=
  if edge.val = 0 then .write packet else .release packet

def meaning (packet : Packet) (oldStore : U32) : Interpretation graph system where
  endpoint := endpoint packet oldStore
  event := event packet
  steps edge := by
    fin_cases edge
    · exact WriterModel.Step.write packet oldStore
    · exact WriterModel.Step.release packet

/-- Completeness uses inversion of the independently defined phase steps. -/
theorem outgoing_complete (packet : Packet) (oldStore : U32) :
    (meaning packet oldStore).OutgoingComplete := by
  intro vertex label next step
  fin_cases vertex
  · change WriterModel.Step (.pending packet oldStore) label next at step
    cases step
    exact ⟨0, rfl, rfl, rfl⟩
  · change WriterModel.Step (.written packet) label next at step
    cases step
    exact ⟨1, rfl, rfl, rfl⟩
  · change WriterModel.Step (.released packet) label next at step
    cases step

theorem project_graph (packet : Packet) (oldStore : U32)
    {start finish : Fin 3} {arrows : List (Fin 2)}
    (path : graph.system.Path arrows start finish) :
    WriterModel.Run (endpoint packet oldStore start) (arrows.map (event packet))
      (endpoint packet oldStore finish) :=
  run_iff_path.mpr ((meaning packet oldStore).path_project path)

theorem lift_run (packet : Packet) (oldStore : U32)
    {word : List WriterModel.Event} {next : WriterModel.State}
    (run : WriterModel.Run (.pending packet oldStore) word next) :
    ∃ finish arrows, graph.system.Path arrows 0 finish ∧
      arrows.map (event packet) = word ∧ endpoint packet oldStore finish = next :=
  (meaning packet oldStore).path_lift (outgoing_complete packet oldStore)
    (run_iff_path.mp run)

def projected (packet : Packet) (word : List Minerva.Process.Scoped.Action) :
    List WriterModel.Event :=
  (word.flatMap (observed (edges := 2))).map (event packet)

/-- Projection preserves the exact word and packet, including administrative prefixes. -/
theorem project_run (packet : Packet) (oldStore : U32)
    {word : List Minerva.Process.Scoped.Action} {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path word (source graph).initial next) :
    ∃ after : Configuration 3 2, next = state graph after ∧ Available graph after ∧
      WriterModel.Run (.pending packet oldStore) (projected packet word)
        (endpoint packet oldStore (after.phase.vertex graph)) ∧
      (endpoint packet oldStore (after.phase.vertex graph)).packet = packet := by
  obtain ⟨after, same, available, semantic⟩ := (meaning packet oldStore).run_project path
  have run := run_iff_path.mpr semantic
  exact ⟨after, same, available, run, WriterModel.run_packet run⟩

def realizationWord (arrows : List (Fin 2)) : List Minerva.Process.Scoped.Action :=
  entryAction graph .initial :: arrows.flatMap (edgeWord graph)

private theorem observed_edge (edge : Fin 2) :
    (edgeWord graph edge).flatMap (observed (edges := 2)) = [edge] := by
  simp [edgeWord, raceAction, markerAction, entryAction, observed, edge.isLt]

theorem projected_realization (packet : Packet) (arrows : List (Fin 2)) :
    projected packet (realizationWord arrows) = arrows.map (event packet) := by
  unfold projected realizationWord
  simp only [List.flatMap_cons, observed, entryAction, List.nil_append]
  induction arrows with
  | nil => rfl
  | cons edge arrows ih =>
      simp only [List.flatMap_cons, List.flatMap_append, observed_edge,
        List.singleton_append, List.map_cons, ih]

/-- Every model history has a realization with precisely its ordered event word. -/
theorem realize_run (packet : Packet) (oldStore : U32)
    {word : List WriterModel.Event} {next : WriterModel.State}
    (run : WriterModel.Run (.pending packet oldStore) word next) :
    ∃ finish arrows after, graph.system.Path arrows 0 finish ∧
      arrows.map (event packet) = word ∧
      Minerva.Process.Scoped.system.Path (realizationWord arrows)
        (source graph).initial (state graph after) ∧
      after.phase = opened graph finish ∧ Available graph after ∧
      endpoint packet oldStore finish = next := by
  obtain ⟨finish, arrows, lifted, mapped, represented⟩ := lift_run packet oldStore run
  obtain ⟨after, physical, phase, available, _⟩ := (meaning packet oldStore).realize lifted
  exact ⟨finish, arrows, after, lifted, mapped, physical, phase, available, represented⟩

theorem written_retained (packet : Packet) (oldStore : U32) :
    (endpoint packet oldStore 1).packet = packet ∧
    (endpoint packet oldStore 1).store = WriterModel.numeral packet.completion ∧
    (endpoint packet oldStore 1).obligation = some (.release packet) :=
  ⟨rfl, rfl, rfl⟩

private theorem endpoint_final_iff (packet : Packet) (oldStore : U32) (vertex : Fin 3) :
    WriterModel.Final (endpoint packet oldStore vertex) ↔ vertex = 2 := by
  fin_cases vertex <;> simp [endpoint, WriterModel.Final]

/-- Terminal reflection uses outgoing completeness at every represented phase. -/
theorem terminal_iff_released (packet : Packet) (oldStore : U32) (vertex : Fin 3) :
    graph.system.Terminal vertex ↔ vertex = 2 :=
  ((meaning packet oldStore).terminal_iff (outgoing_complete packet oldStore) vertex).trans
    ((WriterModel.terminal_iff_final _).trans (endpoint_final_iff packet oldStore vertex))

/-- Administrative phases must finish before the physical process is terminal. -/
theorem process_terminal_iff (packet : Packet) (oldStore : U32)
    (config : Configuration 3 2) (available : Available graph config) :
    Minerva.Process.Scoped.system.Terminal (state graph config) ↔ config.phase = .done 2 := by
  constructor
  · intro terminal
    obtain ⟨vertex, phase⟩ :=
      (Minerva.Process.Scoped.CoordinationGraph.terminal_iff graph config available).mp terminal
    have semantic := terminal_vertex graph available terminal
    have represented : graph.system.Terminal vertex := by
      simpa [phase, Phase.vertex] using semantic
    have final := (terminal_iff_released packet oldStore vertex).mp represented
    simpa [final] using phase
  · intro phase
    exact (Minerva.Process.Scoped.CoordinationGraph.terminal_iff graph config available).mpr
      ⟨2, phase⟩

theorem full_path : graph.system.Path [0, 1] 0 2 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

/-- Completion is a finite realization, not a scheduler or native-custody promise. -/
theorem complete_realization (packet : Packet) (oldStore : U32) :
    ∃ after : Configuration 3 2,
      Minerva.Process.Scoped.system.Path (realizationWord [0, 1])
        (source graph).initial (state graph after) ∧
      after.phase = .done 2 ∧ Available graph after ∧
      Minerva.Process.Scoped.system.Terminal (state graph after) ∧
      projected packet (realizationWord [0, 1]) = [.write packet, .release packet] ∧
      endpoint packet oldStore (after.phase.vertex graph) = .released packet := by
  obtain ⟨after, physical, phase, available, _⟩ := (meaning packet oldStore).realize full_path
  have openedDone : opened graph 2 = .done 2 := by decide
  have done : after.phase = .done 2 := phase.trans openedDone
  refine ⟨after, physical, done, available,
    (process_terminal_iff packet oldStore after available).mpr done, ?_, ?_⟩
  · exact projected_realization packet [0, 1]
  · simp [done, Phase.vertex, endpoint]

end Minerva.Verification.DependentPayload.WriterCoordination

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.system' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.system

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.run_iff_path' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.run_iff_path

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.graph' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.graph

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.endpoint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.endpoint

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.event' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.event

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.meaning

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.outgoing_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.outgoing_complete

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.project_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.project_graph

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.lift_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.lift_run

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.projected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.projected

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.project_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.project_run

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.realizationWord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.realizationWord

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.projected_realization' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.projected_realization

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.realize_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.realize_run

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.written_retained' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.written_retained

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.terminal_iff_released' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.terminal_iff_released

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.process_terminal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.process_terminal_iff

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.full_path' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.full_path

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.complete_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.complete_realization
