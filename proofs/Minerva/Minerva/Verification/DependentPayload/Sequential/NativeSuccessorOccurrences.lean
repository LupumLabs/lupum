import Minerva.Verification.DependentPayload.Sequential.NativeSuccessorSource
import Minerva.Verification.DependentPayload.Sequential.NativePairReturns
import Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences

/-! An actual native successor realizes the predetermined first-packet source.
The whole native packets remain external to its logical source occurrence. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open NativeSuccessorSource

def occurrence (first : ClosedContinuation.Packet) (release : Nat) :
    RecursivePacketOccurrences.Witness (program first release) first := ⟨(.emit, ())⟩

theorem bank_eq (first : ClosedContinuation.Packet) (release : Nat) :
    RecursivePacketOccurrences.run (program first release) first =
      [⟨release, (first, occurrence first release)⟩] := by
  simp [RecursivePacketOccurrences.run, program, source, Nested.occurrences, Nested.traceBank,
    Nested.traces, Scheduled.sites, Bank.map, Nested.Trace.release, Scheduled.Site.release, occurrence]

theorem query_eq (first : ClosedContinuation.Packet) (release endpoint : Nat) :
    (RecursivePacketOccurrences.run (program first release) first).query endpoint =
      if release ≤ endpoint then [(first, occurrence first release)] else [] := by
  rw [bank_eq]
  by_cases released : release ≤ endpoint <;> simp [Bank.query, _root_.List.filterMap, released]

theorem initial_prefix (first : ClosedContinuation.Packet) (release : Nat) :
    (occurrence first release).prefix 0 = CompletedPacketContext.snapshot first := rfl

theorem prefix_root (first : ClosedContinuation.Packet) (release : Nat) :
    ((occurrence first release).prefix 1).root = PacketContinuation.descriptor first := rfl

theorem prefix_data (first : ClosedContinuation.Packet) (release : Nat) :
    HEq (((occurrence first release).prefix 1).take PacketContinuation.context.length).packets
      (CompletedPacketContext.snapshot first).packets :=
  (CompletedPacketContext.snapshot first).packets_take_snoc
    (.tri (prediction first).1) _ rfl

theorem old_ordinal (first : ClosedContinuation.Packet) (release : Nat) :
    ((occurrence first release).prefix 1).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal first :=
  ((CompletedPacketContext.snapshot first).lookup_snoc_old
    (.tri (prediction first).1) _ rfl rfl).trans (CompletedPacketContext.snapshot_ordinal first)

/-- The selected source child is exactly the second native return's whole ordinal. -/
theorem native_child (first second : ClosedContinuation.Packet) (release : Nat)
    (linked : second.call = ActualPacketContext.nextCall first.completion first.after) :
    ((occurrence first release).prefix 1).lookup .ordinal 1 (origin first) rfl =
      PacketContinuation.actualOrdinal second := by
  change (Nested.extendAt (.tri (prediction first).1) (producer first release)
    (CompletedPacketContext.snapshot first) .emit).lookup .ordinal 1 (origin first) rfl = _
  have evaluated := Nested.extendAt_packet (.tri (prediction first).1) (producer first release)
    (CompletedPacketContext.snapshot first) .emit rfl
  exact evaluated.trans ((literal_value first).trans (actual_next first second linked).symm)

/-- Success constructs the occurrence from the first packet, then derives its
association with the actual second completion and exact native remainder. -/
theorem run_pair_realizes {call : ClosedContinuation.Call} {completed secondCompleted : Completion}
    {after : Usize}
    (returned : dependent_sequential.Program.run_pair call.program call.head call.before =
      ok (.Ok (completed, .Ok secondCompleted), after)) (release : Nat) :
    ∃ first second : ClosedContinuation.Packet,
      first.call = call ∧ first.completion = completed ∧
      second.call = ActualPacketContext.nextCall first.completion first.after ∧
      second.completion = secondCompleted ∧ second.after = after ∧
      second.call.before = first.after ∧ second.after.val + 6 = first.after.val ∧
      (occurrence first release).prefix 0 = CompletedPacketContext.snapshot first ∧
      ((occurrence first release).prefix 1).root = PacketContinuation.descriptor first ∧
      HEq (((occurrence first release).prefix 1).take PacketContinuation.context.length).packets
        (CompletedPacketContext.snapshot first).packets ∧
      ((occurrence first release).prefix 1).lookup .ordinal 0 .root rfl =
        PacketContinuation.actualOrdinal first ∧
      ((occurrence first release).prefix 1).lookup .ordinal 1 (origin first) rfl =
        PacketContinuation.actualOrdinal second ∧
      ∀ endpoint, (RecursivePacketOccurrences.run (program first release) first).query endpoint =
        if release ≤ endpoint then [(first, occurrence first release)] else [] := by
  obtain ⟨first, second, firstCall, firstCompletion, linked, secondCompletion, final⟩ :=
    NativePairReturns.run_pair_packets returned
  exact ⟨first, second, firstCall, firstCompletion, linked, secondCompletion, final,
    (allowance first second linked).1, (allowance first second linked).2,
    initial_prefix first release, prefix_root first release, prefix_data first release,
    old_ordinal first release, native_child first second release linked, query_eq first release⟩

/-- A refused native tail retains its original first packet and cannot supply a
successful second packet for the occurrence association. -/
theorem run_pair_tail_refusal {call : ClosedContinuation.Call} {completed : Completion}
    {error : dependent_sequential.ExecutionError} {after : Usize}
    (returned : dependent_sequential.Program.run_pair call.program call.head call.before =
      ok (.Ok (completed, .Err error), after)) :
    ∃ first : ClosedContinuation.Packet,
      first.call = call ∧ first.completion = completed ∧
      dependent_sequential.Program.run (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before = ok (.Err error, after) ∧
      ¬∃ second : ClosedContinuation.Packet,
        second.call = ActualPacketContext.nextCall first.completion first.after := by
  obtain ⟨first, firstCall, firstCompletion, refused⟩ := NativePairReturns.run_pair_first_packet returned
  exact ⟨first, firstCall, firstCompletion, refused, ClosedContinuation.no_packet_of_refusal refused⟩

end Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.occurrence
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.bank_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.bank_eq
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.query_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.query_eq
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.initial_prefix
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.prefix_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.prefix_root
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.prefix_data
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.old_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.old_ordinal
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.native_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.native_child
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.run_pair_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.run_pair_realizes
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.run_pair_tail_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences.run_pair_tail_refusal
