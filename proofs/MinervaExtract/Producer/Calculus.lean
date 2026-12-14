/- Premise calculus over the exclusive conformance bridges (R-182).

   These theorems classify and guard the R-181 bridge premises; they
   discharge none of them. The mint bridge is proved equivalent, below one
   admissible reading, to its packed return link: the run and window
   conjuncts are kernel-constructed routing, and the packing equality is
   the one contentful clause because `Hlc.StampWord.new_inj` makes the
   observable injective in the reading. The receive bridge is proved
   constructible from one successful model fold, so its proposition
   carries no return-binding content; its role is architectural routing,
   and the extra-logical receive reading lives in the recorded
   execution-envelope assumption, not in the proposition. Both bridges
   transport across snapshots that share one position, which is the exact
   admissibility fact for the snapshot families the chain consumes. The
   countermodel pair pins the asymmetry: a mint capability quantified
   over readings refutes every successful opaque return, while the same
   receive capability is derivable. An edit that adds a contentful
   receive conjunct breaks the routing proof here and forces a
   classification review. -/
import Producer.Exclusive
import Hlc.StampWord

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Producer.Atomic

/-- The packed clock coordinates of one stamp word are unique. -/
theorem StampPosition.unique {stamp : Std.U128}
    {left right : Std.U64 × Std.U16}
    (leftPacked : StampPosition stamp left)
    (rightPacked : StampPosition stamp right) : left = right := by
  obtain ⟨leftStation, leftKairotic, leftPack⟩ := leftPacked
  obtain ⟨rightStation, rightKairotic, rightPack⟩ := rightPacked
  obtain ⟨physicals, logicals, -, -⟩ := Hlc.StampWord.new_inj leftPack rightPack
  exact Prod.ext physicals logicals

end Producer.Atomic

namespace Producer.Frontier

/-- From the empty committed position, the generated fold refuses no
reading and no remote pair. Support for the receive-capability exhibit. -/
theorem fold_fresh_total (reading : Std.U64) (remote : Std.U64 × Std.U16) :
    ∃ advance,
      minerva.kairos.clock.fold.advance none reading (some remote) =
        ok advance := by
  rcases remote with ⟨remotePhysical, remoteLogical⟩
  have sub_ok : ∀ (x y : Std.U64), y.val ≤ x.val → ∃ z, x - y = ok z := by
    intro x y bound
    cases heq : x - y with
    | ok z => exact ⟨z, rfl⟩
    | fail e =>
        have equiv := UScalar.sub_equiv x y
        rw [heq] at equiv
        omega
    | div =>
        have equiv := UScalar.sub_equiv x y
        rw [heq] at equiv
        exact equiv.elim
  simp [minerva.kairos.clock.fold.advance, lift]
  split
  next hgt =>
    obtain ⟨z, hsub⟩ := sub_ok remotePhysical reading (le_of_lt hgt)
    simp [hsub]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  next hle =>
    obtain ⟨z, hsub⟩ := sub_ok reading reading (le_refl _)
    simp [hsub]
    repeat' split
    all_goals try simp only [bind_tc_ok]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- The receive bridge is constructible from one successful model fold at
its own observation point. The proposition therefore carries no
return-binding content; it is derived routing in the R-182 accounting,
and this filler proof is the drift guard: a future contentful receive
conjunct breaks it. -/
theorem ExclusiveObservationConformance.ofFold (clock : OwnedClock)
    {before : Atomic.Snapshot} {reading : Std.U64}
    {remote : Std.U64 × Std.U16}
    {advance : minerva.kairos.clock.fold.Advance}
    (folded : minerva.kairos.clock.fold.advance before.position reading
      (some remote) = ok advance) :
    ExclusiveObservationConformance clock before reading remote where
  observe _ _ _ :=
    ⟨[[]], _, _, (Atomic.commitWindowedTrace 1#u32 folded).1,
      (Atomic.commitWindowedTrace 1#u32 folded).2⟩

/-- The standing receive capability over all readings is derivable at a
fresh clock: the unit return constrains nothing, so the quantifier that
is fatal for mints is conservative here. -/
theorem observation_capability_derivable (clock : OwnedClock)
    {before : Atomic.Snapshot} (fresh : before.position = none)
    (remote : Std.U64 × Std.U16) :
    ∀ reading, ExclusiveObservationConformance clock before reading remote := by
  intro reading
  obtain ⟨advance, folded⟩ := fold_fresh_total reading remote
  rw [← fresh] at folded
  exact .ofFold clock folded

/-- The mint bridge yields its packed return link at the normalized
output: every successful opaque return packs `(reading, 0)` with the
bridge's station and its own kairotic tag. -/
theorem ExclusiveClockConformance.returnLink {clock : OwnedClock}
    {before : Atomic.Snapshot} {reading : Std.U64} {station : Std.U32}
    (laws : ExclusiveClockConformance clock before reading station)
    (below : Hlc.BelowReading before.position reading) :
    ∀ kairotic stamp,
      minerva.kairos.clock.Clock.now
        minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
        minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp →
      minerva.kairos.stamp.Kairos.new
        minerva.U16.Insts.MinervaKairosStampToU16
        reading 0#u16 station kairotic = ok stamp := by
  intro kairotic stamp returned
  obtain ⟨windows, after, output, run, exclusive, packed⟩ :=
    laws.mint kairotic stamp returned
  obtain ⟨advance, folded, outputEq, -⟩ := run.spec_of_exclusive exclusive
  have normalized := folded.symm.trans
    ((⟨reading, none, below, True.intro⟩ :
      Hlc.SequentialTrace.FreshStep before.position).fold_eq_normalized)
  simp only [Result.ok.injEq] at normalized
  rw [outputEq, normalized] at packed
  exact packed

/-- The packed return link rebuilds the mint bridge: the run and window
conjuncts are kernel-constructed routing around the one contentful
clause. -/
theorem ExclusiveClockConformance.ofReturnLink {clock : OwnedClock}
    {before : Atomic.Snapshot} {reading : Std.U64} {station : Std.U32}
    (below : Hlc.BelowReading before.position reading)
    (link : ∀ kairotic stamp,
      minerva.kairos.clock.Clock.now
        minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
        minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp →
      minerva.kairos.stamp.Kairos.new
        minerva.U16.Insts.MinervaKairosStampToU16
        reading 0#u16 station kairotic = ok stamp) :
    ExclusiveClockConformance clock before reading station where
  mint kairotic stamp returned :=
    ⟨[[]], _, _,
      (Atomic.commitWindowedTrace 1#u32
        ((⟨reading, none, below, True.intro⟩ :
          Hlc.SequentialTrace.FreshStep before.position).fold_eq_normalized)).1,
      (Atomic.commitWindowedTrace 1#u32
        ((⟨reading, none, below, True.intro⟩ :
          Hlc.SequentialTrace.FreshStep before.position).fold_eq_normalized)).2,
      link kairotic stamp returned⟩

/-- Content accounting for the mint bridge: below one admissible reading
it is exactly its packed return link. -/
theorem ExclusiveClockConformance.returnLink_iff {clock : OwnedClock}
    {before : Atomic.Snapshot} {reading : Std.U64} {station : Std.U32}
    (below : Hlc.BelowReading before.position reading) :
    ExclusiveClockConformance clock before reading station ↔
      (∀ kairotic stamp,
        minerva.kairos.clock.Clock.now
          minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
          minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp →
        minerva.kairos.stamp.Kairos.new
          minerva.U16.Insts.MinervaKairosStampToU16
          reading 0#u16 station kairotic = ok stamp) :=
  ⟨fun laws => laws.returnLink below, ExclusiveClockConformance.ofReturnLink below⟩

/-- The mint bridge depends on its snapshot only through the position:
the metric components never reach the return-constrained observable. -/
theorem ExclusiveClockConformance.transport {clock : OwnedClock}
    {before other : Atomic.Snapshot} {reading : Std.U64} {station : Std.U32}
    (laws : ExclusiveClockConformance clock before reading station)
    (positions : other.position = before.position) :
    ExclusiveClockConformance clock other reading station where
  mint kairotic stamp returned := by
    obtain ⟨windows, after, output, run, exclusive, packed⟩ :=
      laws.mint kairotic stamp returned
    obtain ⟨advance, folded, outputEq, -⟩ := run.spec_of_exclusive exclusive
    rw [← positions] at folded
    rw [outputEq] at packed
    exact ⟨[[]], _, _, (Atomic.commitWindowedTrace 1#u32 folded).1,
      (Atomic.commitWindowedTrace 1#u32 folded).2, packed⟩

/-- The receive bridge transports across snapshots sharing one position. -/
theorem ExclusiveObservationConformance.transport {clock : OwnedClock}
    {before other : Atomic.Snapshot} {reading : Std.U64}
    {remote : Std.U64 × Std.U16}
    (laws : ExclusiveObservationConformance clock before reading remote)
    (positions : other.position = before.position) :
    ExclusiveObservationConformance clock other reading remote where
  observe stamp packed returned := by
    obtain ⟨windows, after, output, run, exclusive⟩ :=
      laws.observe stamp packed returned
    obtain ⟨advance, folded, -, -⟩ := run.spec_of_exclusive exclusive
    rw [← positions] at folded
    exact ⟨[[]], _, _, (Atomic.commitWindowedTrace 1#u32 folded).1,
      (Atomic.commitWindowedTrace 1#u32 folded).2⟩

/-- One representative bridge generates the snapshot family the chain
consumes: the R-181 family quantifier is admissible because the
observable is invariant along the metric fiber. -/
theorem ExclusiveClockConformance.family {clock : OwnedClock}
    {representative : Atomic.Snapshot} {reading : Std.U64}
    {station : Std.U32}
    (laws : ExclusiveClockConformance clock representative reading station) :
    ∀ other : Atomic.Snapshot,
      other.position = representative.position →
      ExclusiveClockConformance clock other reading station :=
  fun _ positions => laws.transport positions

/-- The receive twin of `ExclusiveClockConformance.family`. -/
theorem ExclusiveObservationConformance.family {clock : OwnedClock}
    {representative : Atomic.Snapshot} {reading : Std.U64}
    {remote : Std.U64 × Std.U16}
    (laws :
      ExclusiveObservationConformance clock representative reading remote) :
    ∀ other : Atomic.Snapshot,
      other.position = representative.position →
      ExclusiveObservationConformance clock other reading remote :=
  fun _ positions => laws.transport positions

/-- A standing mint capability quantified over readings refutes every
successful opaque return: two enabled readings force one pure stamp to
pack two distinct physical fields, and the packer is injective there.
This is the S623 review finding as a kernel theorem, and the negative
compatibility guard of R-182. -/
theorem mint_capability_refutes_return {clock : OwnedClock}
    {before : Atomic.Snapshot} (fresh : before.position = none)
    {station : Std.U32} {kairotic : Std.U16} {stamp : Std.U128}
    (returned : minerva.kairos.clock.Clock.now
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp)
    (capability :
      ∀ reading, ExclusiveClockConformance clock before reading station) :
    False := by
  have below : ∀ reading, Hlc.BelowReading before.position reading := by
    intro reading
    rw [fresh]
    exact trivial
  have linkOne := (capability 1#u64).returnLink (below 1#u64)
    kairotic stamp returned
  have linkTwo := (capability 2#u64).returnLink (below 2#u64)
    kairotic stamp returned
  have same := (Hlc.StampWord.new_inj linkOne linkTwo).1
  exact absurd same (by decide)

end Producer.Frontier

namespace Producer

/-! The calculus layer proves facts about the bridge propositions; it
admits no assumption. The receive theorems carry only the receipt
capability footprint, the mint theorems only the mint footprint, and the
layout and totality supports reach no opaque Clock axiom. -/

/-- info: 'Producer.Atomic.StampPosition.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.StampPosition.unique

/-- info: 'Producer.Frontier.fold_fresh_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frontier.fold_fresh_total

/-- info: 'Producer.Frontier.ExclusiveObservationConformance.ofFold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.ExclusiveObservationConformance.ofFold

/-- info: 'Producer.Frontier.observation_capability_derivable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.observation_capability_derivable

/-- info: 'Producer.Frontier.ExclusiveClockConformance.returnLink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.ExclusiveClockConformance.returnLink

/-- info: 'Producer.Frontier.ExclusiveClockConformance.ofReturnLink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.ExclusiveClockConformance.ofReturnLink

/-- info: 'Producer.Frontier.ExclusiveClockConformance.returnLink_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.ExclusiveClockConformance.returnLink_iff

/-- info: 'Producer.Frontier.ExclusiveClockConformance.transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.ExclusiveClockConformance.transport

/-- info: 'Producer.Frontier.ExclusiveObservationConformance.transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.ExclusiveObservationConformance.transport

/-- info: 'Producer.Frontier.ExclusiveClockConformance.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.ExclusiveClockConformance.family

/-- info: 'Producer.Frontier.ExclusiveObservationConformance.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.ExclusiveObservationConformance.family

/-- info: 'Producer.Frontier.mint_capability_refutes_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.mint_capability_refutes_return

end Producer
