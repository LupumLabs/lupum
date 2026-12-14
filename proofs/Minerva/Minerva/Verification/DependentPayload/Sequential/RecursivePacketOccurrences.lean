import Minerva.Affect.DependentCode.NestedOccurrences
import Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation

/-! Source-relative logical occurrence witnesses start at the exact existing
generated-return Packet. The original Packet stays beside every witness and
retains its caller equation. Later logical occurrences are not native calls,
globally fresh invocation tokens, or grants; permission remains independently
revocable. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences

open Aeneas Aeneas.Std Result
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank

/-- The witness uses the original formation and the whole actual-return snapshot. -/
abbrev Witness (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet) :=
  Nested.Occurrence program.formed (CompletedPacketContext.snapshot packet)

/-- Augment the existing logical compiler with its structural source witness. -/
def run (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    Bank (ClosedContinuation.Packet × Witness program packet) :=
  Bank.map (Prod.mk packet) (Nested.occurrences program.formed (CompletedPacketContext.snapshot packet))

/-- Erase only logical position evidence, retaining the exact original Packet. -/
def erase {program : RecursivePacketContinuation.Program} {packet : ClosedContinuation.Packet}
    (row : ClosedContinuation.Packet × Witness program packet) :
    ClosedContinuation.Packet × LawfulPackets (program.raw.finalContext PacketContinuation.context) :=
  (row.1, row.2.final)

/-- Before any endpoint filtering, erasure is the existing actual-packet continuation bank. -/
theorem erase_run (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    Bank.map erase (run program packet) = RecursivePacketContinuation.run program packet := by
  have same := Nested.erase_occurrences program.formed (CompletedPacketContext.snapshot packet)
  simpa only [run, erase, RecursivePacketContinuation.run, Bank.map, List.map_map, Function.comp_def]
    using congrArg (Bank.map (Prod.mk packet)) same

/-- Every ordered whole-snapshot query agrees with the accepted existing adapter. -/
theorem query_run (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (endpoint : Nat) :
    ((run program packet).query endpoint).map erase =
      (RecursivePacketContinuation.run program packet).query endpoint := by
  rw [← Bank.query_map, erase_run]

/-- Ordered witness erasure also agrees with the original direct source denotation. -/
theorem query_den (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (endpoint : Nat) :
    ((run program packet).query endpoint).map erase =
      (Nested.queryDen program.formed (CompletedPacketContext.snapshot packet) endpoint).map (Prod.mk packet) := by
  rw [query_run, RecursivePacketContinuation.query_run]

/-- Source witnesses retain the supplied Packet rather than reconstructing a return. -/
theorem run_packet (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    {event : Event (ClosedContinuation.Packet × Witness program packet)}
    (member : event ∈ run program packet) : event.value.1 = packet := by
  obtain ⟨original, _, same⟩ := List.mem_map.mp member
  exact (congrArg (fun event => event.value.1) same).symm

/-- The retained receipt is exactly the original generated caller equation. -/
theorem run_actual_return (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    {event : Event (ClosedContinuation.Packet × Witness program packet)}
    (member : event ∈ run program packet) :
    dependent_sequential.Program.run event.value.1.call.program event.value.1.call.head event.value.1.call.before =
      ok (.Ok packet.completion, packet.after) := by
  rw [run_packet program packet member]
  exact packet.program_return

/-- Filtering the logical clock does not replace the original generated return. -/
theorem query_actual_return (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (endpoint : Nat) {row : ClosedContinuation.Packet × Witness program packet}
    (member : row ∈ (run program packet).query endpoint) :
    row.1 = packet ∧ dependent_sequential.Program.run row.1.call.program row.1.call.head row.1.call.before =
      ok (.Ok packet.completion, packet.after) := by
  obtain ⟨event, retained, _, rfl⟩ := Bank.mem_query.mp member
  exact ⟨run_packet program packet retained, run_actual_return program packet retained⟩

/-- The whole initial context, including the actual ordinal, is retained at cut zero. -/
theorem initial_prefix (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : Witness program packet) :
    cast (congrArg LawfulPackets (program.raw.prefixContext_zero PacketContinuation.context))
      (witness.prefix 0) = CompletedPacketContext.snapshot packet :=
  Nested.prefix_zero program.formed (CompletedPacketContext.snapshot packet) witness.trace

/-- Every intermediate whole prefix retains the same initial actual-return root. -/
theorem prefix_root (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : Witness program packet) (depth : Nat) :
    (witness.prefix depth).root = (CompletedPacketContext.snapshot packet).root :=
  witness.trace.prefix_root program.formed (CompletedPacketContext.snapshot packet) depth

/-- Prefix values come from the selected source path, with the exact lexical context. -/
theorem prefix_source (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : Witness program packet) (depth : Nat) :
    cast (congrArg LawfulPackets (program.raw.prefix_finalContext PacketContinuation.context depth))
      (Nested.Trace.final (program.formed.prefix depth) (CompletedPacketContext.snapshot packet)
        (witness.trace.prefix depth)) = witness.prefix depth :=
  witness.trace.prefix_final program.formed (CompletedPacketContext.snapshot packet) depth

/-- The first lexical prefix stores the whole packet evaluated at its selected
source site, over the original actual-return snapshot. -/
theorem first_prefix_packet {family : Family} {origin : Expr} {source : Scheduled.Code}
    {continuation : Nested.Code}
    (annotation : Has PacketContinuation.context origin (.read family.domain))
    (producer : Scheduled.Formed PacketContinuation.context family origin source)
    (body : Nested.Formed (PacketContinuation.context ++ [⟨family, origin⟩]) continuation)
    (packet : ClosedContinuation.Packet)
    (witness : Nested.Occurrence (.call annotation producer body) (CompletedPacketContext.snapshot packet))
    (found : (PacketContinuation.context ++ [⟨family, origin⟩])[PacketContinuation.context.length]? =
      some ⟨family, origin⟩) :
    (cast (congrArg LawfulPackets
      (continuation.prefixContext_zero (PacketContinuation.context ++ [⟨family, origin⟩])))
      (witness.prefix 1)).lookup family PacketContinuation.context.length origin found =
      Scheduled.evalSite producer (CompletedPacketContext.snapshot packet).env () witness.trace.1 := by
  cases body <;>
    exact Nested.extendAt_packet annotation producer (CompletedPacketContext.snapshot packet) witness.trace.1 found

/-- Every admitted source trace is a real logical row at its static path release. -/
theorem query_at_release (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : Witness program packet) :
    (packet, witness) ∈ (run program packet).query witness.trace.release := by
  rw [run, Bank.query_map]
  apply List.mem_map.mpr
  refine ⟨witness, ?_, rfl⟩
  change witness ∈ (Bank.map Nested.Occurrence.mk (Nested.traceBank program.raw)).query witness.trace.release
  rw [Bank.query_map]
  exact List.mem_map.mpr ⟨witness.trace, Nested.mem_query_traceBank witness.trace, by cases witness; rfl⟩

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.Witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.Witness

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.erase

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.erase_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.erase_run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_den' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_den

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.run_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.run_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.run_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.run_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.initial_prefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.prefix_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.prefix_root

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.prefix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.prefix_source

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.first_prefix_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.first_prefix_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_at_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences.query_at_release
