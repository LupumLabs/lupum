/- Admission keeps the checked seal, shadow, and exact coverage context together. -/
import EpochBasis.Protocol
import VersionVector.Bounds

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.Coverage

abbrev Shadow := metis.epoch.shadow.EpochShadow
abbrev Seal := metis.epoch.record.SealedEpoch
abbrev Address := metis.epoch.gate.EpochAddress
abbrev Covered := metis.epoch.shadow.consignment.CoveredShadow
abbrev Error := metis.epoch.shadow.error.EpochConsignmentError
abbrev Outcome := core.result.Result Covered (Shadow × Error)
abbrev Vector := metis.version_vector.VersionVector
abbrev Excess := VersionVector.Bounds.Excess

private def sameAddress (left right : Address) : Bool :=
  decide (left.generation.val.val = right.generation.val.val) &&
    decide (left.declaration.station = right.declaration.station) &&
    decide (left.declaration.counter.val.val = right.declaration.counter.val.val)

private theorem address_eq (left right : Address) :
    metis.epoch.gate.EpochAddress.Insts.CoreCmpPartialEqEpochAddress.eq left right =
      ok (sameAddress left right) := by
  simp [metis.epoch.gate.EpochAddress.Insts.CoreCmpPartialEqEpochAddress.eq,
    metis.dot.Dot.Insts.CoreCmpPartialEqDot.eq, sameAddress,
    core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq,
    MinervaExtract.NonZeroModel.beq]
  by_cases generation : left.generation.val.val = right.generation.val.val <;>
    by_cases station : left.declaration.station = right.declaration.station <;>
      simp [generation, station]

private theorem sameAddress_iff (left right : Address) :
    sameAddress left right = true ↔ left = right := by
  constructor
  · intro h
    simp [sameAddress] at h
    rcases h with ⟨generation, station, counter⟩
    cases left with
    | mk leftGeneration leftDeclaration =>
      cases right with
      | mk rightGeneration rightDeclaration =>
        simp only at generation station counter
        congr
        · apply Subtype.ext
          exact UScalar.eq_of_val_eq generation
        · cases leftDeclaration with
          | mk leftStation leftCounter =>
            cases rightDeclaration with
            | mk rightStation rightCounter =>
              simp only at station counter
              congr
              apply Subtype.ext
              exact UScalar.eq_of_val_eq counter
  · rintro rfl
    simp [sameAddress]


/-- The exact ordered entry schedule returned by the generated floor. -/
def floor (context : Station.WholeState) : Vector :=
  ⟨⟨Station.observeRows (fun row => row.floor) context.stations.entries []⟩⟩

/-- The actual text/move high-water merge excludes seal protocol support. -/
def highWater (shadow : Shadow) : Vector :=
  ⟨⟨VersionVector.foldMax
    (Station.observeRows Station.highWaterWord shadow.text.context.stations.entries [])
    (Station.observeRows Station.highWaterWord shadow.moves.context.stations.entries [])⟩⟩

/-- The context is the actual canonical union of text, moves, and seal protocol. -/
structure CheckedContext (shadow : Shadow) (sealed : Seal)
    (context : Station.WholeState) : Prop where
  canonical : Station.WholeCanonical context
  meaning : Station.denoteWhole context = pure.FrameSupport.merge
    (pure.FrameSupport.merge (Station.denoteWhole shadow.text.context)
      (Station.denoteWhole shadow.moves.context)) (Protocol.support sealed.protocol.entries)
  computed : ∃ protocol joined,
    metis.epoch.shadow.consignment.EpochShadow.cover_loop
      { remaining := sealed.protocol.entries } { stations := { entries := [] } } = ok protocol ∧
    metis.dot_set.algebra.DotSet.merge shadow.text.context shadow.moves.context = ok joined ∧
    metis.dot_set.algebra.DotSet.merge joined protocol = ok context

/-- Constructors encode refusal priority and retain every owned shadow field. -/
inductive Decision (shadow : Shadow) (sealed : Seal) : Outcome → Prop
  | foreign (different : sealed.declaration ≠ shadow.epoch) :
      Decision shadow sealed (.Err (shadow, .ForeignSeal sealed.declaration shadow.epoch))
  | incomplete (context : Station.WholeState) (excess : Excess) (counter : Std.U64)
      (same : sealed.declaration = shadow.epoch)
      (checked : CheckedContext shadow sealed context)
      (selected : VersionVector.Bounds.first (floor context)
        sealed.sealed_join.counters.entries = some excess)
      (successor : counter.val = excess.bound.val + 1) :
      Decision shadow sealed (.Err (shadow, .Incomplete ⟨excess.station, counter⟩))
  | beyond (context : Station.WholeState) (excess : Excess)
      (same : sealed.declaration = shadow.epoch)
      (checked : CheckedContext shadow sealed context)
      (complete : VersionVector.Bounds.first (floor context)
        sealed.sealed_join.counters.entries = none)
      (selected : VersionVector.Bounds.first sealed.sealed_join
        (highWater shadow).counters.entries = some excess) :
      Decision shadow sealed (.Err (shadow, .BeyondSeal ⟨excess.station, excess.observed⟩))
  | accepted (context : Station.WholeState)
      (same : sealed.declaration = shadow.epoch)
      (checked : CheckedContext shadow sealed context)
      (complete : VersionVector.Bounds.first (floor context)
        sealed.sealed_join.counters.entries = none)
      (bounded : VersionVector.Bounds.first sealed.sealed_join
        (highWater shadow).counters.entries = none) :
      Decision shadow sealed (.Ok { shadow, context, sealed })

private theorem high_water_merge (shadow : Shadow) :
    metis.version_vector.lattice.VersionVector.merge
      ⟨⟨Station.observeRows Station.highWaterWord shadow.text.context.stations.entries []⟩⟩
      ⟨⟨Station.observeRows Station.highWaterWord shadow.moves.context.stations.entries []⟩⟩ =
        ok (highWater shadow) := by
  obtain ⟨result, returned, entries⟩ := WP.spec_imp_exists (VersionVector.merge_fold
    ⟨⟨Station.observeRows Station.highWaterWord shadow.text.context.stations.entries []⟩⟩
    ⟨⟨Station.observeRows Station.highWaterWord shadow.moves.context.stations.entries []⟩⟩)
  rcases result with ⟨⟨actual⟩⟩
  cases entries
  exact returned

/-- Every canonical shadow reaches one ordered admission/refusal outcome. -/
theorem cover_spec (shadow : Shadow) (sealed : Seal)
    (textCanonical : Station.WholeCanonical shadow.text.context)
    (movesCanonical : Station.WholeCanonical shadow.moves.context) :
    metis.epoch.shadow.consignment.epoch_consignment_coverage_extraction_root shadow sealed
      ⦃ result => Decision shadow sealed result ⦄ := by
  unfold metis.epoch.shadow.consignment.epoch_consignment_coverage_extraction_root
    metis.epoch.shadow.consignment.EpochShadow.cover
    metis.epoch.record.SealedEpoch.impl.declaration
    core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [bind_tc_ok]
  rw [address_eq]
  simp only [bind_tc_ok]
  by_cases same : sameAddress sealed.declaration shadow.epoch = true
  · have equal := (sameAddress_iff _ _).mp same
    simp only [same]
    simp only [not_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨protocol, collected, protocolCanonical, protocolMeaning⟩ :=
      WP.spec_imp_exists (Protocol.empty_start_spec sealed.protocol.entries)
    obtain ⟨joined, joinedRun, joinedCanonical, joinedMeaning⟩ := WP.spec_imp_exists
      (Station.dot_set_merge_spec shadow.text.context shadow.moves.context
        textCanonical movesCanonical)
    obtain ⟨context, contextRun, contextCanonical, contextMeaning⟩ := WP.spec_imp_exists
      (Station.dot_set_merge_spec joined protocol joinedCanonical protocolCanonical)
    change metis.dot_set.algebra.DotSet.merge _ _ = ok joined at joinedRun
    change metis.dot_set.algebra.DotSet.merge _ _ = ok context at contextRun
    have checked : CheckedContext shadow sealed context :=
      ⟨contextCanonical, by rw [contextMeaning, joinedMeaning, protocolMeaning],
        protocol, joined, collected, joinedRun, contextRun⟩
    simp only [metis.epoch.record.SealedEpoch.impl.sealed_join,
      metis.dot_set.DotSet.new, alloc.collections.btree.map.BTreeMapKVGlobal.new,
      SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      metis.causal_store.pair.Dotted.impl.context, bind_tc_ok,
      collected, joinedRun, contextRun]
    simp only [Station.dot_set_floor_entries, bind_tc_ok]
    rw [VersionVector.Bounds.first_excess_exact]
    rw [← floor]
    simp only [bind_tc_ok]
    cases selected : VersionVector.Bounds.first (floor context)
        sealed.sealed_join.counters.entries with
    | none =>
        simp only [Station.dot_set_high_water_entries, bind_tc_ok, high_water_merge]
        rw [VersionVector.Bounds.first_excess_exact]
        cases bounded : VersionVector.Bounds.first sealed.sealed_join
            (highWater shadow).counters.entries with
        | none => exact Decision.accepted context equal checked selected bounded
        | some excess =>
            simp only [bind_tc_ok, metis.version_vector.bounds.Excess.impl.station,
              metis.version_vector.bounds.Excess.impl.observed, metis.dot.RawDot.new]
            exact Decision.beyond context excess equal checked selected bounded
    | some excess =>
        obtain ⟨_, _, _, _, _, strict⟩ :=
          VersionVector.Bounds.first_some_prefix (floor context) _ excess selected
        obtain ⟨counter, returned, successor, _, _⟩ := WP.spec_imp_exists
          (VersionVector.Bounds.first_above_bound_spec excess strict)
        simp only [bind_tc_ok, metis.version_vector.bounds.Excess.impl.station,
          returned, metis.dot.RawDot.new]
        exact Decision.incomplete context excess counter equal checked selected successor
  · have different : sealed.declaration ≠ shadow.epoch := by
      intro equal
      exact same ((sameAddress_iff _ _).mpr equal)
    have unequal : sameAddress sealed.declaration shadow.epoch = false := Bool.eq_false_iff.mpr same
    simp only [unequal, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte]
    exact Decision.foreign different


/-- Coverage cannot replace the shadow or seal, or produce a materialization refusal. -/
def Retained (shadow : Shadow) (sealed : Seal) : Outcome → Prop
  | .Ok covered => covered.shadow = shadow ∧ covered.sealed = sealed
  | .Err (retained, error) => retained = shadow ∧
      match error with
      | .Unfoldable _ => False
      | _ => True

/-- Ownership preservation holds for every normal return, without canonicality premises. -/
theorem cover_retains (shadow : Shadow) (sealed : Seal) (result : Outcome)
    (returned : metis.epoch.shadow.consignment.epoch_consignment_coverage_extraction_root
      shadow sealed = ok result) : Retained shadow sealed result := by
  unfold metis.epoch.shadow.consignment.epoch_consignment_coverage_extraction_root
    metis.epoch.shadow.consignment.EpochShadow.cover at returned
  simp only [Bind.bind, Std.bind] at returned
  repeat' split at returned
  all_goals cases returned <;> simp [Retained]

/-- Accepted coverage bounds the delivered prefix and the text/move high water. -/
theorem accepted_bounds (shadow : Shadow) (sealed : Seal) (covered : Covered)
    (decision : Decision shadow sealed (.Ok covered))
    (joinOrdered : VersionVector.Ordered sealed.sealed_join.counters.entries) :
    covered.shadow = shadow ∧ covered.sealed = sealed ∧
      CheckedContext shadow sealed covered.context ∧
      VersionVector.EntriesLE sealed.sealed_join.counters.entries
        (floor covered.context).counters.entries ∧
      VersionVector.EntriesLE (highWater shadow).counters.entries
        sealed.sealed_join.counters.entries := by
  cases decision with
  | accepted context same checked complete bounded =>
      have floorOrdered : VersionVector.Ordered (floor context).counters.entries :=
        Station.observeRows_ordered _ _ [] (by simp [VersionVector.Ordered])
      exact ⟨rfl, rfl, checked,
        (VersionVector.Bounds.first_excess_none_iff _ _ floorOrdered).mp
          (by rw [VersionVector.Bounds.first_excess_exact, complete]),
        (VersionVector.Bounds.first_excess_none_iff _ _ joinOrdered).mp
          (by rw [VersionVector.Bounds.first_excess_exact, bounded])⟩


private theorem floor_lookup (context : Station.WholeState)
    (canonical : Station.WholeCanonical context) (station : Std.U32) :
    (VersionVector.getValue station (floor context).counters.entries).val =
      match Station.lookupRow station context.stations.entries with
      | none => 0
      | some row => row.floor.val := by
  have ordered : VersionVector.Ordered (floor context).counters.entries :=
    Station.observeRows_ordered _ _ [] (by simp [VersionVector.Ordered])
  rw [← VersionVector.denote_getValue _ ordered]
  change VersionVector.denoteNat
    (Station.observeRows (fun row => row.floor) context.stations.entries []) station = _
  rw [Station.denote_observeRows _ _ [] (by simp [VersionVector.Ordered])]
  simp only [VersionVector.denoteNat, Nat.zero_max]
  exact Station.observedAt_lookupRow _ _ canonical.1 station

/-- An incomplete refusal names a positive missing dot inside the sealed prefix. -/
theorem incomplete_missing (shadow : Shadow) (sealed : Seal) (dot : metis.dot.RawDot)
    (decision : Decision shadow sealed (.Err (shadow, .Incomplete dot))) :
    ∃ context, CheckedContext shadow sealed context ∧
      0 < dot.counter.val ∧
      dot.counter.val ≤ VersionVector.denoteNat sealed.sealed_join.counters.entries dot.station ∧
      (dot.station.val, dot.counter.val) ∉ (Station.denoteWhole context).dots := by
  cases decision with
  | incomplete context excess counter same checked selected successor =>
      obtain ⟨before, after, shape, _, bound, strict⟩ :=
        VersionVector.Bounds.first_some_prefix (floor context) _ excess selected
      have member : (excess.station, excess.observed) ∈ sealed.sealed_join.counters.entries := by
        rw [shape]
        simp
      have ceiling := VersionVector.value_le_denote_of_mem _ _ member
      have positive : 0 < counter.val := by rw [successor]; omega
      have within : counter.val ≤ excess.observed.val := by rw [successor]; omega
      refine ⟨context, checked, positive, within.trans ceiling, ?_⟩
      intro present
      obtain ⟨station, row, rowMember, stationEqual, counterMember⟩ :=
        Station.mem_denoteRows_iff.mp present
      have equal : excess.station = station := UScalar.eq_of_val_eq stationEqual
      subst station
      have lookup := Station.lookupRow_eq_some_of_mem excess.station row
        context.stations.entries checked.canonical.1 rowMember
      have boundExact : excess.bound.val = row.floor.val := by
        rw [bound, floor_lookup context checked.canonical, lookup]
      have belowCeiling : row.floor.val < Std.U64.max := by scalar_tac
      have absent := Station.first_beyond_floor_absent row
        (checked.canonical.2 _ rowMember).1 belowCeiling
      apply absent
      simpa only [successor, boundExact] using counterMember

/-- A beyond-seal refusal names a counter strictly above the sealed coordinate. -/
theorem beyond_exceeds (shadow : Shadow) (sealed : Seal) (dot : metis.dot.RawDot)
    (decision : Decision shadow sealed (.Err (shadow, .BeyondSeal dot)))
    (joinOrdered : VersionVector.Ordered sealed.sealed_join.counters.entries) :
    VersionVector.denoteNat sealed.sealed_join.counters.entries dot.station < dot.counter.val := by
  cases decision with
  | beyond context excess same checked complete selected =>
      obtain ⟨_, _, _, _, bound, strict⟩ :=
        VersionVector.Bounds.first_some_prefix sealed.sealed_join _ excess selected
      rw [VersionVector.denote_getValue _ joinOrdered, ← bound]
      exact strict

end EpochBasis.Coverage

/-- info: 'EpochBasis.Coverage.cover_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Coverage.cover_spec

/-- info: 'EpochBasis.Coverage.cover_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Coverage.cover_retains

/-- info: 'EpochBasis.Coverage.accepted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Coverage.accepted_bounds

/-- info: 'EpochBasis.Coverage.incomplete_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Coverage.incomplete_missing

/-- info: 'EpochBasis.Coverage.beyond_exceeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Coverage.beyond_exceeds
