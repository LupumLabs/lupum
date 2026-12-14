/- Source-derived producer structure around the explicit atomic boundary. -/
import Producer.Atomic
import Producer.Funs
import VersionVector.Preservation

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Producer

abbrev OwnedClock := minerva.kairos.clock.Clock
  minerva.metis.producer.ExtractionTimeSource

abbrev OwnedProducer := minerva.metis.producer.Producer OwnedClock

abbrev UnitEvent := minerva.metis.event.Event Unit
  minerva.metis.version_vector.VersionVector

/-- Normal-return obligations for one opaque owned clock. -/
structure ClockConformance (clock : OwnedClock)
    (before : Atomic.Snapshot) (reading : Std.U64) (station : Std.U32) : Prop where
  stationId : minerva.kairos.clock.Clock.station_id
    minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
    clock = ok station
  mint : ∀ kairotic stamp,
    minerva.kairos.clock.Clock.now
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp →
    ∃ after, Atomic.MintRel before after reading station kairotic stamp

/-- Normal-return receipt obligation for one opaque owned clock. -/
structure ObservationConformance (clock : OwnedClock)
    (before : Atomic.Snapshot) (reading : Std.U64) : Prop where
  observe : ∀ stamp remote,
    Atomic.StampPosition stamp remote →
    minerva.kairos.clock.Clock.observe
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      clock stamp = ok () →
    ∃ after, Atomic.ObserveRel before after reading remote

private theorem produce_evidence (producer producer' : OwnedProducer)
    (kairotic : Std.U16) (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      producer kairotic = ok (producer', event)) :
    minerva.kairos.clock.Clock.now
        minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
        minerva.U16.Insts.MinervaKairosStampToU16 producer.clock kairotic =
        ok event.stamp ∧
      producer'.clock = producer.clock ∧ event.deps = producer'.knowledge := by
  simp only [minerva.metis.producer.producer_clock_produce_extraction_root,
    minerva.metis.producer.Producer.produce,
    minerva.kairos.clock.Clock.Insts.MinervaMetisProducerClockCarrier.clock,
    Bind.bind, Aeneas.Std.bind] at returned
  cases hstation : minerva.kairos.clock.Clock.station_id
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      producer.clock with
  | ok station =>
      simp only [hstation] at returned
      cases hincrement : producer.knowledge.increment station with
      | ok increment =>
          rcases increment with ⟨counter, knowledge⟩
          simp only [hincrement] at returned
          have hclone :
              minerva.metis.version_vector.VersionVector.Insts.CoreCloneClone.clone
                knowledge = ok knowledge := by
            simpa [minerva.metis.version_vector.version_vector_clone_extraction_root] using
              VersionVector.Wire.clone_exact knowledge
          simp [hclone] at returned
          cases hstamp : minerva.kairos.clock.Clock.now
              minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
              minerva.U16.Insts.MinervaKairosStampToU16 producer.clock kairotic with
          | ok stamp =>
              simp only [hstamp] at returned
              cases returned
              exact ⟨rfl, rfl, rfl⟩
          | fail error => simp_all
          | div => simp_all
      | fail error => simp_all
      | div => simp_all
  | fail error => simp_all
  | div => simp_all

/-- The generated send transition returns the same owned clock value. -/
theorem produce_preserves_clock (producer producer' : OwnedProducer)
    (kairotic : Std.U16) (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      producer kairotic = ok (producer', event)) :
    producer'.clock = producer.clock :=
  (produce_evidence producer producer' kairotic event returned).2.1

/-- The emitted dependency snapshot is the returned producer knowledge. -/
theorem produce_snapshots_returned_knowledge
    (producer producer' : OwnedProducer) (kairotic : Std.U16)
    (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      producer kairotic = ok (producer', event)) :
    event.deps = producer'.knowledge :=
  (produce_evidence producer producer' kairotic event returned).2.2

/-- Clock conformance transfers a successful generated mint to the atomic relation. -/
theorem produce_stamp_mintRel (producer producer' : OwnedProducer)
    (before : Atomic.Snapshot) (reading : Std.U64) (station : Std.U32)
    (laws : ClockConformance producer.clock before reading station)
    (kairotic : Std.U16) (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      producer kairotic = ok (producer', event)) :
    ∃ after,
      Atomic.MintRel before after reading station kairotic event.stamp :=
  laws.mint kairotic event.stamp
    (produce_evidence producer producer' kairotic event returned).1

/-- A successful generated send requires a successful opaque mint call. -/
theorem produce_returns (producer producer' : OwnedProducer)
    (kairotic : Std.U16) (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      producer kairotic = ok (producer', event)) :
    minerva.kairos.clock.Clock.now
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      minerva.U16.Insts.MinervaKairosStampToU16 producer.clock kairotic =
      ok event.stamp :=
  (produce_evidence producer producer' kairotic event returned).1

private theorem observe_evidence (producer producer' : OwnedProducer)
    (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_observe_extraction_root
      producer event = ok (producer', event)) :
    producer'.clock = producer.clock ∧
      minerva.metis.version_vector.lattice.VersionVector.merge
        producer.knowledge event.deps = ok producer'.knowledge ∧
      minerva.kairos.clock.Clock.observe
        minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
        producer.clock event.stamp = ok () := by
  simp only [minerva.metis.producer.producer_clock_observe_extraction_root,
    minerva.metis.producer.Producer.observe,
    minerva.kairos.clock.Clock.Insts.MinervaMetisProducerClockCarrier.clock,
    Bind.bind, Aeneas.Std.bind] at returned
  cases hmerge : minerva.metis.version_vector.lattice.VersionVector.merge
      producer.knowledge event.deps with
  | ok knowledge =>
      simp only [hmerge] at returned
      cases hobserve : minerva.kairos.clock.Clock.observe
          minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
          producer.clock event.stamp with
      | ok _ =>
          simp only [hobserve] at returned
          cases returned
          exact ⟨rfl, rfl, rfl⟩
      | fail error => simp_all
      | div => simp_all
  | fail error => simp_all
  | div => simp_all

/-- Receipt mutates knowledge and hidden atomic state, not clock ownership. -/
theorem observe_preserves_clock (producer producer' : OwnedProducer)
    (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_observe_extraction_root
      producer event = ok (producer', event)) :
    producer'.clock = producer.clock :=
  (observe_evidence producer producer' event returned).1

/-- Receipt knowledge is exactly the generated merge with event dependencies. -/
theorem observe_merges_knowledge (producer producer' : OwnedProducer)
    (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_observe_extraction_root
      producer event = ok (producer', event)) :
    minerva.metis.version_vector.lattice.VersionVector.merge
      producer.knowledge event.deps = ok producer'.knowledge :=
  (observe_evidence producer producer' event returned).2.1

/-- Clock conformance transfers receipt to a state-indexed atomic transition. -/
theorem observe_stamp_observeRel (producer producer' : OwnedProducer)
    (before : Atomic.Snapshot) (reading : Std.U64)
    (laws : ObservationConformance producer.clock before reading)
    (event : UnitEvent) (remote : Std.U64 × Std.U16)
    (packed : Atomic.StampPosition event.stamp remote)
    (returned : minerva.metis.producer.producer_clock_observe_extraction_root
      producer event = ok (producer', event)) :
    ∃ after, Atomic.ObserveRel before after reading remote :=
  laws.observe event.stamp remote packed
    (observe_evidence producer producer' event returned).2.2

/-- A successful generated receipt requires a successful opaque observe call. -/
theorem observe_returns (producer producer' : OwnedProducer)
    (event : UnitEvent)
    (returned : minerva.metis.producer.producer_clock_observe_extraction_root
      producer event = ok (producer', event)) :
    minerva.kairos.clock.Clock.observe
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      producer.clock event.stamp = ok () :=
  (observe_evidence producer producer' event returned).2.2

/-! Minting and receipt retain disjoint opaque Clock capabilities. -/

/-- info: 'Producer.produce_preserves_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms produce_preserves_clock

/-- info: 'Producer.produce_snapshots_returned_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms produce_snapshots_returned_knowledge

/-- info: 'Producer.produce_stamp_mintRel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms produce_stamp_mintRel

/-- info: 'Producer.produce_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms produce_returns

/-- info: 'Producer.observe_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms observe_returns

/-- info: 'Producer.observe_preserves_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms observe_preserves_clock

/-- info: 'Producer.observe_merges_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms observe_merges_knowledge

/-- info: 'Producer.observe_stamp_observeRel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms observe_stamp_observeRel

end Producer
