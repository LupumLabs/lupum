import DependentPayload.OccurrenceShared.Funs
import Minerva.Verification.DependentPayload.OccurrenceSharedMaps
import Minerva.Verification.DependentPayload.OccurrenceSharedSeedMaps
import Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext

/-! The actual generated adapter decodes the same complete existing return.
Raw Completion records are decoded totally, but only existing return evidence
supplies seed coherence and the canonical lawful bootstrap. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Seed

open Aeneas Aeneas.Std Result
open Minerva.Affect.DependentCode
open Minerva.Verification.DependentPayload.Sequential

set_option backward.isDefEq.respectTransparency false

theorem from_completion_data
    (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion) :
    ∃ native : dependent_occurrence_shared.seed_adapter.NativeSeed,
      dependent_occurrence_shared.seed_adapter.from_completion raw = ok native ∧
      native.original = raw ∧
      (Maps.tri native.seed.root).interpret =
        (_root_.DependentPayload.Collection.decode (SeedMaps.payload raw.selected)).1 ∧
      Maps.ordinalPacket native.seed.ordinal = some
        (_root_.DependentPayload.Continuation.decode (SeedMaps.advanced raw.advanced)) := by
  rcases raw with ⟨collected, selected, advanced⟩
  rcases selected with _ | bit | trit
  all_goals try cases bit
  all_goals try cases trit
  all_goals rcases advanced with bit | trit | quart
  all_goals first
    | (cases bit <;> exact ⟨_, rfl, rfl, rfl, rfl⟩)
    | (cases trit <;> exact ⟨_, rfl, rfl, rfl, rfl⟩)
    | (cases quart <;> exact ⟨_, rfl, rfl, rfl, rfl⟩)

theorem from_completion_observes
    (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion)
    (native : dependent_occurrence_shared.seed_adapter.NativeSeed)
    (returned : dependent_occurrence_shared.seed_adapter.from_completion raw = ok native) :
    native.original = raw ∧
      (Maps.tri native.seed.root).interpret =
        (_root_.DependentPayload.Collection.decode (SeedMaps.payload raw.selected)).1 ∧
      Maps.ordinalPacket native.seed.ordinal = some
        (_root_.DependentPayload.Continuation.decode (SeedMaps.advanced raw.advanced)) := by
  obtain ⟨actual, executed, original, root, ordinal⟩ := from_completion_data raw
  have same : native = actual := by
    simpa only [returned, Result.ok.injEq] using executed
  cases same
  exact ⟨original, root, ordinal⟩

private theorem ordinal_decoded (raw : dependent_occurrence_shared.shared_seed.Ordinal)
    (value : Packet .ordinal) (decoded : Maps.ordinalPacket raw = some value) :
    ∃ valid : (Maps.ordinal raw).Valid, (Maps.ordinal raw).packet valid = value := by
  unfold Maps.ordinalPacket at decoded
  split at decoded
  · rename_i valid
    exact ⟨valid, Option.some.inj decoded⟩
  · contradiction

private theorem tri_interpret_injective {first second : Tri}
    (same : first.interpret = second.interpret) : first = second := by
  cases first <;> cases second <;> simp_all [Tri.interpret]

theorem packet_observes (packet : ClosedContinuation.Packet)
    (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion)
    (native : dependent_occurrence_shared.seed_adapter.NativeSeed)
    (associated : SeedMaps.completion raw = packet.completion)
    (returned : dependent_occurrence_shared.seed_adapter.from_completion raw = ok native) :
    native.original = raw ∧
      (Maps.tri native.seed.root).interpret = PacketContinuation.descriptor packet ∧
      Maps.ordinalPacket native.seed.ordinal = some (PacketContinuation.actualOrdinal packet) := by
  obtain ⟨original, root, ordinal⟩ := from_completion_observes raw native returned
  have selected : SeedMaps.payload raw.selected = packet.completion.selected :=
    congrArg dependent_payload.continuation.Completion.selected associated
  have advanced : SeedMaps.advanced raw.advanced = packet.completion.advanced :=
    congrArg dependent_payload.continuation.Completion.advanced associated
  exact ⟨original,
    by simpa only [selected, PacketContinuation.descriptor] using root,
    by simpa only [advanced, PacketContinuation.actualOrdinal] using ordinal⟩

theorem packet_seed_valid (packet : ClosedContinuation.Packet)
    (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion)
    (native : dependent_occurrence_shared.seed_adapter.NativeSeed)
    (associated : SeedMaps.completion raw = packet.completion)
    (returned : dependent_occurrence_shared.seed_adapter.from_completion raw = ok native) :
    (Maps.seed native.seed).Valid := by
  obtain ⟨_, root, ordinal⟩ := packet_observes packet raw native associated returned
  obtain ⟨valid, retained⟩ := ordinal_decoded native.seed.ordinal _ ordinal
  have descriptor : (Maps.tri native.seed.ordinal.descriptor).interpret =
      (Maps.tri native.seed.root).interpret :=
    (congrArg Sigma.fst retained).trans
      ((PacketContinuation.actualOrdinal_origin packet).trans root.symm)
  have same := tri_interpret_injective descriptor
  change Maps.tri native.seed.ordinal.descriptor = Maps.tri native.seed.root ∧
    native.seed.ordinal.child.val < (Maps.tri native.seed.root).width
  exact ⟨same, by simpa only [SharedSource.Ordinal.Valid, Maps.ordinal, same] using valid⟩

private theorem lawful_ext {ctx : Context} (first second : LawfulPackets ctx)
    (root : first.root = second.root) (data : first.packets = second.packets)
    (formed : first.formed = second.formed) :
    first = second := by
  rcases first with ⟨firstRoot, firstPackets, firstFormed, firstLaws⟩
  rcases second with ⟨secondRoot, secondPackets, secondFormed, secondLaws⟩
  cases root
  cases data
  cases formed
  rfl

theorem packet_snapshot (packet : ClosedContinuation.Packet)
    (raw : dependent_occurrence_shared.seed_adapter.continuation.Completion)
    (native : dependent_occurrence_shared.seed_adapter.NativeSeed)
    (associated : SeedMaps.completion raw = packet.completion)
    (returned : dependent_occurrence_shared.seed_adapter.from_completion raw = ok native) :
    (Maps.seed native.seed).snapshot (packet_seed_valid packet raw native associated returned) =
      CompletedPacketContext.snapshot packet := by
  obtain ⟨_, root, ordinal⟩ := packet_observes packet raw native associated returned
  obtain ⟨valid, retained⟩ := ordinal_decoded native.seed.ordinal _ ordinal
  apply lawful_ext
  · exact root
  · change ((Maps.seed native.seed).packet _, ()) = (PacketContinuation.actualOrdinal packet, ())
    have same : (Maps.seed native.seed).packet
        (packet_seed_valid packet raw native associated returned) =
          PacketContinuation.actualOrdinal packet := by
      simpa only [SharedSource.Seed.packet, Maps.seed] using retained
    rw [same]
  · rfl

/-- The original packet and its existing native return supply the bootstrap.
The explicit whole-record maps carry data between the two generated copies. -/
theorem packet_bootstrap (packet : ClosedContinuation.Packet) :
    ∃ native : dependent_occurrence_shared.seed_adapter.NativeSeed,
      dependent_occurrence_shared.seed_adapter.from_completion
          (SeedMaps.completionBack packet.completion) = ok native ∧
      native.original = SeedMaps.completionBack packet.completion ∧
      SeedMaps.completion native.original = packet.completion ∧
      dependent_payload.continuation.run packet.call.input packet.call.capacity packet.index
          packet.call.before = ok (.Ok (SeedMaps.completion native.original), packet.after) ∧
      ∃ valid : (Maps.seed native.seed).Valid,
        (Maps.seed native.seed).snapshot valid = CompletedPacketContext.snapshot packet := by
  obtain ⟨native, returned, original, _, _⟩ :=
    from_completion_data (SeedMaps.completionBack packet.completion)
  have associated := SeedMaps.completion_roundtrip packet.completion
  have retained : SeedMaps.completion native.original = packet.completion := by
    rw [original]
    exact associated
  refine ⟨native, returned, original, retained, ?_,
    packet_seed_valid packet _ native associated returned,
    packet_snapshot packet _ native associated returned⟩
  rw [retained]
  exact packet.continuation_return

end Minerva.Verification.DependentPayload.OccurrenceShared.Seed

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Seed.from_completion_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Seed.from_completion_data

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Seed.from_completion_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Seed.from_completion_observes

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_observes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_observes

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_seed_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_seed_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_snapshot

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_bootstrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Seed.packet_bootstrap
