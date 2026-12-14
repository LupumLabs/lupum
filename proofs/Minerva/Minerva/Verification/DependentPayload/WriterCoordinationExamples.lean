import Minerva.Verification.DependentPayload.WriterCoordination

/-! Completeness controls over the actual closed writer model and scoped source. -/

namespace Minerva.Verification.DependentPayload.WriterCoordination.Examples

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open dependent_writer (Packet)
open Minerva.Process.Scoped.CoordinationGraph

private def packet : Packet :=
  ⟨1#usize, ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩,
    .One true, .One .Two⟩⟩

private def swapped : Packet := { packet with index := 0#usize }

private theorem actual_producer : run .One 5#usize 1#usize 8#usize =
    ok (.Ok packet.completion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem checked : WriterModel.Checked .One packet :=
  _root_.DependentPayload.Continuation.formed actual_producer

private theorem write_path : graph.system.Path [0] 0 1 :=
  .cons ⟨rfl, rfl⟩ (.nil _)

/-- The represented written phase retains its store and enabled release obligation. -/
theorem written_vertex_live :
    (∃ edge next, graph.system.step 1 edge next) ∧
    ¬ graph.system.Terminal 1 ∧ WriterModel.Enabled (endpoint packet 9#u32 1) ∧
    (endpoint packet 9#u32 1).packet = packet ∧
    (endpoint packet 9#u32 1).store = 2#u32 ∧
    (endpoint packet 9#u32 1).obligation = some (.release packet) := by
  refine ⟨⟨1, 2, ⟨rfl, rfl⟩⟩, ?_, WriterModel.written_enabled packet, rfl, ?_, rfl⟩
  · intro terminal
    exact (by decide : (1 : Fin 3) ≠ 2)
      ((terminal_iff_released packet 9#u32 1).mp terminal)
  · apply UScalar.eq_of_val_eq
    rfl

/-- A real scoped prefix reaches the written phase with a release still enabled. -/
theorem written_process_live :
    ∃ after : Configuration 3 2,
      Minerva.Process.Scoped.system.Path (realizationWord [0])
        (source graph).initial (state graph after) ∧
      after.phase = .race 1 ∧ Available graph after ∧
      ¬ Minerva.Process.Scoped.system.Terminal (state graph after) ∧
      projected packet (realizationWord [0]) = [.write packet] := by
  obtain ⟨after, physical, phase, available, _⟩ := (meaning packet 9#u32).realize write_path
  have racing : after.phase = .race 1 :=
    phase.trans (by decide : opened graph 1 = .race 1)
  refine ⟨after, physical, racing, available, ?_, projected_realization packet [0]⟩
  intro terminal
  have done := (process_terminal_iff packet 9#u32 after available).mp terminal
  rw [racing] at done
  cases done

/-- The complete scoped realization preserves the full ordered packet events. -/
theorem complete_word_and_packet :
    ∃ after : Configuration 3 2,
      Minerva.Process.Scoped.system.Path (realizationWord [0, 1])
        (source graph).initial (state graph after) ∧
      Minerva.Process.Scoped.system.Terminal (state graph after) ∧
      projected packet (realizationWord [0, 1]) = [.write packet, .release packet] ∧
      endpoint packet 9#u32 (after.phase.vertex graph) = .released packet ∧
      (endpoint packet 9#u32 (after.phase.vertex graph)).store = 2#u32 ∧
      WriterModel.Checked .One (endpoint packet 9#u32 (after.phase.vertex graph)).packet ∧
      (realizationWord [0, 1]).length = 7 ∧
      WriterModel.Run (.pending packet 9#u32) [.write packet, .release packet]
        (.released packet) := by
  obtain ⟨after, physical, _, _, terminal, mapped, represented⟩ :=
    complete_realization packet 9#u32
  refine ⟨after, physical, terminal, mapped, represented, ?_, ?_, rfl,
    project_graph packet 9#u32 full_path⟩
  · rw [represented]
    apply UScalar.eq_of_val_eq
    rfl
  · rw [represented]
    exact checked

private def truncated : Graph 3 1 where
  initial := 0
  source _ := 0
  target _ := 1
  rank vertex := 2 - vertex.val
  decreases _ := by decide

private def truncatedMeaning : Interpretation truncated system where
  endpoint := endpoint packet 9#u32
  event _ := .write packet
  steps _ := WriterModel.Step.write packet 9#u32

/-- Deleting release leaves a sound graph that cannot reflect terminality. -/
theorem deleted_release_is_incomplete :
    (∀ edge, system.step (truncatedMeaning.endpoint (truncated.source edge))
      (truncatedMeaning.event edge) (truncatedMeaning.endpoint (truncated.target edge))) ∧
    truncated.system.Path [0] 0 1 ∧ truncated.system.Terminal 1 ∧
    WriterModel.Enabled (truncatedMeaning.endpoint 1) ∧
    ¬ system.Terminal (truncatedMeaning.endpoint 1) ∧
    ¬ truncatedMeaning.OutgoingComplete := by
  refine ⟨truncatedMeaning.steps, .cons ⟨rfl, rfl⟩ (.nil _), ?_,
    WriterModel.written_enabled packet, WriterModel.written_not_terminal packet, ?_⟩
  · intro edge next step
    have impossible := congrArg Fin.val step.1
    change (1 : Nat) = 0 at impossible
    omega
  · intro complete
    obtain ⟨edge, source, _, _⟩ :=
      complete 1 (.release packet) (.released packet) (WriterModel.Step.release packet)
    have impossible := congrArg Fin.val source
    change (0 : Nat) = 1 at impossible
    omega

/-- Equal numerals do not identify the interpreted packet, slot, or phase endpoint. -/
theorem equal_numeral_packet_swap_rejected :
    WriterModel.numeral packet.completion = WriterModel.numeral swapped.completion ∧
    (endpoint packet 9#u32 1).store = (endpoint swapped 9#u32 1).store ∧
    event packet 0 ≠ event swapped 0 ∧
    endpoint packet 9#u32 1 ≠ endpoint swapped 9#u32 1 ∧
    ¬ system.step (endpoint packet 9#u32 1) (event swapped 1) (endpoint packet 9#u32 2) ∧
    ¬ WriterModel.Checked .One swapped := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro same
    have slots := congrArg (fun label => label.packet.index.val) same
    change (1 : Nat) = 0 at slots
    omega
  · intro same
    have slots := congrArg (fun phase => phase.packet.index.val) same
    change (1 : Nat) = 0 at slots
    omega
  · intro step
    have slots := congrArg (fun retained => retained.index.val) (WriterModel.step_packet step).2
    change (0 : Nat) = 1 at slots
    omega
  · intro wrong
    have selected := WriterModel.checked_slot wrong
    change (some (.One false) : Option Payload) = some (.One true) at selected
    cases selected

end Minerva.Verification.DependentPayload.WriterCoordination.Examples

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.Examples.written_vertex_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.Examples.written_vertex_live

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.Examples.written_process_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.Examples.written_process_live

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.Examples.complete_word_and_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.Examples.complete_word_and_packet

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.Examples.deleted_release_is_incomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.Examples.deleted_release_is_incomplete

/--
info: 'Minerva.Verification.DependentPayload.WriterCoordination.Examples.equal_numeral_packet_swap_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCoordination.Examples.equal_numeral_packet_swap_rejected
