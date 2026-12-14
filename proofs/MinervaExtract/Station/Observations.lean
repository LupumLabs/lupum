/- Exact whole-set observations over the generated production contacts. -/
import Station.Normalize
import VersionVector.Denotation
import Minerva.Order.FiniteSupportMembership

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Station

attribute [local simp] Minerva.Order.FiniteSupportConstructors.mem_unionNat
  Minerva.Order.FiniteSupportConstructors.mem_interval Minerva.Order.FiniteSupportConstructors.mem_ofNatList
  Minerva.Order.FiniteSupportConstructors.ofNatList_nil Minerva.Order.FiniteSupportConstructors.unionNat_empty

/-- A station lookup characterizes membership at that station exactly. -/
theorem mem_denoteRows_at_iff {entries : List (Std.U32 × State)}
    (ordered : RowsOrdered entries) (dot : minerva.metis.dot.Dot) :
    taggedDot dot ∈ (denoteRows entries).dots ↔
      ∃ row, lookupRow dot.station entries = some row ∧
        dot.counter.val.val ∈ denote row := by
  rw [mem_denoteRows_iff]
  constructor
  · rintro ⟨station, row, member, sameStation, counterMember⟩
    have stationEq : dot.station = station :=
      UScalar.eq_of_val_eq sameStation
    subst station
    exact ⟨row, lookupRow_eq_some_of_mem dot.station row entries ordered member,
      counterMember⟩
  · rintro ⟨row, found, counterMember⟩
    exact ⟨dot.station, row, lookupRow_eq_some_mem dot.station row entries found,
      rfl, counterMember⟩

/-- The generated station read is exact for every representable counter. -/
theorem station_contains_exact (station : State) (dot : NonzeroCounter) :
    minerva.metis.dot_set.station.StationDots.contains station dot.val =
      ok (decide (dot.val.val ∈ denote station)) := by
  unfold minerva.metis.dot_set.station.StationDots.contains
  by_cases inPrefix : dot.val.val ≤ station.floor.val
  · have scalarPrefix : dot.val ≤ station.floor := by scalar_tac
    have positive : 1 ≤ dot.val.val :=
      Nat.one_le_iff_ne_zero.mpr dot.property
    simp [scalarPrefix, counter_mem_denote, positive, inPrefix]
  · have scalarAbove : ¬dot.val ≤ station.floor := by scalar_tac
    rw [if_neg scalarAbove, contains_eq_mem]
    have positive : 1 ≤ dot.val.val :=
      Nat.one_le_iff_ne_zero.mpr dot.property
    simp [counter_mem_denote, positive, inPrefix]

/-- `DotSet::contains` preserves its owned receiver and decides denotation. -/
theorem dot_set_contains_exact (dots : WholeState)
    (canonical : WholeCanonical dots) (dot : minerva.metis.dot.Dot) :
    minerva.metis.dot_set.dot_set_contains_extraction_root dots dot =
      ok (dots, decide (taggedDot dot ∈ (denoteWhole dots).dots)) := by
  unfold minerva.metis.dot_set.dot_set_contains_extraction_root
    minerva.metis.dot_set.DotSet.contains
    minerva.metis.dot.Dot.impl.station
  simp only [bind_tc_ok]
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases found : lookupRow dot.station dots.stations.entries with
  | none =>
      have absent : taggedDot dot ∉ (denoteWhole dots).dots := by
        intro member
        have atStation :=
          (mem_denoteRows_at_iff canonical.1 dot).mp member
        obtain ⟨row, rowFound, _⟩ := atStation
        rw [found] at rowFound
        contradiction
      simp [absent]
  | some row =>
      have presentIff :
          taggedDot dot ∈ (denoteWhole dots).dots ↔
            dot.counter.val.val ∈ denote row := by
        change taggedDot dot ∈ (denoteRows dots.stations.entries).dots ↔ _
        rw [mem_denoteRows_at_iff canonical.1 dot]
        constructor
        · rintro ⟨foundRow, foundEq, member⟩
          rw [found] at foundEq
          cases foundEq
          exact member
        · intro member
          exact ⟨row, found, member⟩
      simp only [minerva.metis.dot.Dot.impl.counter,
        core.num.nonzero.NonZero.get, bind_tc_ok]
      change (do
        let contains ←
          minerva.metis.dot_set.station.StationDots.contains row dot.counter.val
        ok (dots, contains)) = _
      rw [station_contains_exact]
      simp only [bind_tc_ok, presentIff]

/-! ## Vector observations -/

/-- Pure fold shared by floor and high-water observations. -/
def observeRows (read : State → Std.U64) :
    List (Std.U32 × State) → List (Std.U32 × Std.U64) →
      List (Std.U32 × Std.U64)
  | [], observed => observed
  | (station, row) :: rest, observed =>
      observeRows read rest
        (VersionVector.observePure station (read row) observed)

/-- Pointwise meaning of a row observation. -/
def observedAt (read : State → Std.U64) :
    List (Std.U32 × State) → Std.U32 → Nat
  | [], _ => 0
  | (station, row) :: rest, query =>
      if station.val = query.val then
        Nat.max (read row).val (observedAt read rest query)
      else observedAt read rest query

theorem observeRows_ordered (read : State → Std.U64)
    (rows : List (Std.U32 × State)) (observed : List (Std.U32 × Std.U64))
    (ordered : VersionVector.Ordered observed) :
    VersionVector.Ordered (observeRows read rows observed) := by
  induction rows generalizing observed with
  | nil => exact ordered
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      exact ih _ (VersionVector.ordered_observePure station (read row)
        observed ordered)

/-- The shared observation fold is pointwise exact. -/
theorem denote_observeRows (read : State → Std.U64)
    (rows : List (Std.U32 × State)) (observed : List (Std.U32 × Std.U64))
    (ordered : VersionVector.Ordered observed) (query : Std.U32) :
    VersionVector.denoteNat (observeRows read rows observed) query =
      Nat.max (VersionVector.denoteNat observed query)
        (observedAt read rows query) := by
  induction rows generalizing observed with
  | nil => simp [observeRows, observedAt]
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      rw [observeRows, ih _ (VersionVector.ordered_observePure station
        (read row) observed ordered)]
      rw [VersionVector.denote_observePure station (read row) observed ordered]
      by_cases same : station.val = query.val
      · simp [observedAt, same, Nat.max_assoc]
      · simp [observedAt, same]

private theorem observedAt_zero_before (read : State → Std.U64)
    (rows : List (Std.U32 × State)) (query : Std.U32)
    (before : ∀ entry ∈ rows, query.val < entry.1.val) :
    observedAt read rows query = 0 := by
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      have stationAfter : query.val < station.val :=
        before (station, row) (by simp)
      have restAfter : ∀ following ∈ rest,
          query.val < following.1.val := by
        intro following member
        exact before following (by simp [member])
      have different : station.val ≠ query.val := by omega
      simp [observedAt, different, ih restAfter]

/-- Ordered map lookup gives the exact pointwise row observation. -/
theorem observedAt_lookupRow (read : State → Std.U64)
    (rows : List (Std.U32 × State)) (ordered : RowsOrdered rows)
    (query : Std.U32) :
    observedAt read rows query =
      match lookupRow query rows with
      | none => 0
      | some row => (read row).val := by
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      simp only [RowsOrdered, List.map_cons, List.pairwise_cons] at ordered
      rcases ordered with ⟨stationBefore, restOrdered⟩
      rcases lt_trichotomy query.val station.val with less | equal | greater
      · have restAfter : ∀ following ∈ rest,
            query.val < following.1.val := by
          intro following member
          have stationLess := stationBefore following.1.val
            (List.mem_map.mpr ⟨following, member, rfl⟩)
          omega
        have different : station.val ≠ query.val := by omega
        simp [lookupRow, observedAt, less, different,
          observedAt_zero_before read rest query restAfter]
      · have same : query = station := UScalar.eq_of_val_eq equal
        subst station
        have restAfter : ∀ following ∈ rest,
            query.val < following.1.val := by
          intro following member
          exact stationBefore following.1.val
            (List.mem_map.mpr ⟨following, member, rfl⟩)
        simp [lookupRow, observedAt,
          observedAt_zero_before read rest query restAfter]
      · have notLess : ¬query.val < station.val := by omega
        have different : station.val ≠ query.val := by omega
        have different' : query.val ≠ station.val := by omega
        simp [lookupRow, observedAt, notLess, different, different',
          ih restOrdered]

private theorem floor_loop_exact
    (iter : alloc.collections.btree.map.Iter Std.U32 State)
    (cut : minerva.metis.version_vector.VersionVector) :
    minerva.metis.dot_set.DotSet.floor_loop iter cut
      ⦃ result => result.counters.entries =
        observeRows (fun row => row.floor) iter.remaining
          cut.counters.entries ⦄ := by
  unfold minerva.metis.dot_set.DotSet.floor_loop
  let target := observeRows (fun row => row.floor) iter.remaining
    cut.counters.entries
  apply loop.spec_decr_nat
    (measure := fun state :
      alloc.collections.btree.map.Iter Std.U32 State ×
        minerva.metis.version_vector.VersionVector =>
      state.1.remaining.length)
    (inv := fun state =>
      observeRows (fun row => row.floor) state.1.remaining
        state.2.counters.entries = target)
    (post := fun result => result.counters.entries = target)
    (body := fun state =>
      minerva.metis.dot_set.DotSet.floor_loop.body state.1 state.2)
    (x := (iter, cut))
  · rintro ⟨⟨remaining⟩, current⟩ invariant
    cases remaining with
    | nil =>
        simp [minerva.metis.dot_set.DotSet.floor_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          observeRows, WP.spec_ok] at invariant ⊢
        exact invariant
    | cons entry rest =>
        rcases entry with ⟨station, row⟩
        simp [minerva.metis.dot_set.DotSet.floor_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          bind_tc_ok]
        rw [VersionVector.observe_eq_pure]
        simp only [bind_tc_ok]
        constructor
        · simpa [observeRows] using invariant
        · simp
  · rfl

/-- The actual floor rebuilds an ordered vector from the observation schedule. -/
theorem dot_set_floor_entries (dots : WholeState) :
    minerva.metis.dot_set.DotSet.floor dots =
      ok ⟨⟨observeRows (fun row => row.floor) dots.stations.entries []⟩⟩ := by
  unfold minerva.metis.dot_set.DotSet.floor
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
  simp only [bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  obtain ⟨result, returned, entries⟩ := WP.spec_imp_exists
    (floor_loop_exact { remaining := dots.stations.entries }
      { counters := { entries := [] } })
  rcases result with ⟨⟨actual⟩⟩
  cases entries
  exact returned

/-- `DotSet::floor` preserves its receiver and returns exact row floors. -/
theorem dot_set_floor_exact (dots : WholeState) :
    minerva.metis.dot_set.dot_set_floor_extraction_root dots
      ⦃ result => result.1 = dots ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            observedAt (fun row => row.floor) dots.stations.entries station ⦄ := by
  unfold minerva.metis.dot_set.dot_set_floor_extraction_root
    minerva.metis.dot_set.DotSet.floor
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
  simp only [bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  step with (floor_loop_exact
    ({ remaining := dots.stations.entries } :
      alloc.collections.btree.map.Iter Std.U32 State)
    ({ counters := { entries := [] } } :
      minerva.metis.version_vector.VersionVector))
  intro station
  rw [floor_post, denote_observeRows]
  · simp [VersionVector.denoteNat]
  · simp [VersionVector.Ordered]

/-- Floor coordinates are the stored row floor, with zero for a missing row. -/
theorem dot_set_floor_lookup_exact (dots : WholeState)
    (canonical : WholeCanonical dots) :
    minerva.metis.dot_set.dot_set_floor_extraction_root dots
      ⦃ result => result.1 = dots ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            match lookupRow station dots.stations.entries with
            | none => 0
            | some row => row.floor.val ⦄ := by
  apply WP.spec_mono (dot_set_floor_exact dots)
  intro result exact
  refine ⟨exact.1, fun station => ?_⟩
  rw [exact.2 station, observedAt_lookupRow _ _ canonical.1]

/-- The stored floor covers every positive counter at or below it. -/
theorem present_at_or_below_floor (row : State) (counter : Nat)
    (positive : 1 ≤ counter) (below : counter ≤ row.floor.val) :
    counter ∈ denote row := by
  simp [denote, positive, below]

/-- Canonical rows omit the first counter beyond their floor. -/
theorem first_beyond_floor_absent (row : State) (canonical : Canonical row)
    (_belowCeiling : row.floor.val < Std.U64.max) :
    row.floor.val + 1 ∉ denote row := by
  intro member
  simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Minerva.Order.FiniteSupportConstructors.mem_interval,
    exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at member
  rcases member with floorMember | ⟨counter, counterMember, counterEq⟩
  · omega
  · have above := canonical.1 counter counterMember
    omega

/-- Pure spelling of the generated station high-water read. -/
def highWaterWord (row : State) : Std.U64 :=
  row.above.entries.getLast?.getD row.floor

private theorem Ordered.member_le_getLast {entries : List Counter}
    (ordered : Ordered entries) (nonempty : entries ≠ [])
    {counter : Counter} (member : counter ∈ entries) :
    counter.val ≤ (entries.getLast nonempty).val := by
  induction entries generalizing counter with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest ih =>
      cases rest with
      | nil =>
          cases List.mem_cons.mp member with
          | inl same => cases same; exact Nat.le_refl _
          | inr impossible => exact False.elim (List.not_mem_nil impossible)
      | cons second tail =>
          have parts := List.pairwise_cons.mp ordered
          have restNonempty : second::tail ≠ [] := List.cons_ne_nil _ _
          change counter.val ≤ ((second::tail).getLast restNonempty).val
          cases List.mem_cons.mp member with
          | inl same =>
              cases same
              exact Nat.le_of_lt (parts.1 _ (List.getLast_mem restNonempty))
          | inr inRest => exact ih parts.2 restNonempty inRest

/-- High water is the greatest represented counter, or zero for an empty row. -/
theorem highWaterWord_spec (row : State) (canonical : Canonical row) :
    (∀ counter ∈ denote row, counter ≤ (highWaterWord row).val) ∧
      ((highWaterWord row).val = 0 ∨
        (highWaterWord row).val ∈ denote row) := by
  cases entriesEq : row.above.entries with
  | nil =>
      simp only [highWaterWord, entriesEq, List.getLast?_nil, Option.getD_none]
      constructor
      · intro counter member
        simp [denote, exceptionDots, entriesEq] at member
        omega
      · by_cases floorZero : row.floor.val = 0
        · exact Or.inl floorZero
        · exact Or.inr ((counter_mem_denote row.floor row (by omega)).mpr
            (Or.inl (by omega)))
  | cons first rest =>
      have nonempty : row.above.entries ≠ [] := by simp [entriesEq]
      let last := row.above.entries.getLast nonempty
      have lastOption : row.above.entries.getLast? = some last :=
        List.getLast?_eq_some_getLast nonempty
      have highWaterEq : highWaterWord row = last := by
        simp [highWaterWord, lastOption]
      have lastMember : last ∈ row.above.entries := by
        exact List.getLast_mem _
      have lastAbove := canonical.1 last lastMember
      rw [highWaterEq]
      constructor
      · intro counter member
        simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Minerva.Order.FiniteSupportConstructors.mem_interval,
          exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at member
        rcases member with floorMember | ⟨held, heldMember, heldEq⟩
        · omega
        · rw [← heldEq]
          exact Ordered.member_le_getLast canonical.2 nonempty heldMember
      · exact Or.inr ((counter_mem_denote last row (by omega)).mpr
          (Or.inr lastMember))

/-- A canonical row's floor cannot exceed its high water. -/
theorem floor_le_highWaterWord (row : State) (canonical : Canonical row) :
    row.floor.val ≤ (highWaterWord row).val := by
  by_cases floorZero : row.floor.val = 0
  · omega
  · exact (highWaterWord_spec row canonical).1 row.floor.val
      (present_at_or_below_floor row row.floor.val (by omega) (by omega))

theorem station_high_water_exact (row : State) :
    minerva.metis.dot_set.station.StationDots.high_water row =
      ok (highWaterWord row) := by
  unfold minerva.metis.dot_set.station.StationDots.high_water
  rw [alloc.collections.btree.set.BTreeSet.last]
  simp only [bind_tc_ok, core.option.OptionShared0T.copied,
    core.option.Option.unwrap_or]
  unfold highWaterWord
  cases row.above.entries.getLast? <;> rfl

private theorem high_water_loop_exact
    (iter : alloc.collections.btree.map.Iter Std.U32 State)
    (bound : minerva.metis.version_vector.VersionVector) :
    minerva.metis.dot_set.DotSet.high_water_loop iter bound
      ⦃ result => result.counters.entries =
        observeRows highWaterWord iter.remaining bound.counters.entries ⦄ := by
  unfold minerva.metis.dot_set.DotSet.high_water_loop
  let target := observeRows highWaterWord iter.remaining bound.counters.entries
  apply loop.spec_decr_nat
    (measure := fun state :
      alloc.collections.btree.map.Iter Std.U32 State ×
        minerva.metis.version_vector.VersionVector =>
      state.1.remaining.length)
    (inv := fun state =>
      observeRows highWaterWord state.1.remaining
        state.2.counters.entries = target)
    (post := fun result => result.counters.entries = target)
    (body := fun state =>
      minerva.metis.dot_set.DotSet.high_water_loop.body state.1 state.2)
    (x := (iter, bound))
  · rintro ⟨⟨remaining⟩, current⟩ invariant
    cases remaining with
    | nil =>
        simp [minerva.metis.dot_set.DotSet.high_water_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          observeRows, WP.spec_ok] at invariant ⊢
        exact invariant
    | cons entry rest =>
        rcases entry with ⟨station, row⟩
        simp [minerva.metis.dot_set.DotSet.high_water_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          station_high_water_exact, bind_tc_ok]
        rw [VersionVector.observe_eq_pure]
        simp only [bind_tc_ok]
        constructor
        · simpa [observeRows] using invariant
        · simp
  · rfl

/-- High water uses the same ordered observation fold with row maxima. -/
theorem dot_set_high_water_entries (dots : WholeState) :
    minerva.metis.dot_set.DotSet.high_water dots =
      ok ⟨⟨observeRows highWaterWord dots.stations.entries []⟩⟩ := by
  unfold minerva.metis.dot_set.DotSet.high_water
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
  simp only [bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  obtain ⟨result, returned, entries⟩ := WP.spec_imp_exists
    (high_water_loop_exact { remaining := dots.stations.entries }
      { counters := { entries := [] } })
  rcases result with ⟨⟨actual⟩⟩
  cases entries
  exact returned

/-- `DotSet::high_water` preserves its receiver and returns exact row maxima. -/
theorem dot_set_high_water_exact (dots : WholeState) :
    minerva.metis.dot_set.dot_set_high_water_extraction_root dots
      ⦃ result => result.1 = dots ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            observedAt highWaterWord dots.stations.entries station ⦄ := by
  unfold minerva.metis.dot_set.dot_set_high_water_extraction_root
    minerva.metis.dot_set.DotSet.high_water
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
  simp only [bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  step with (high_water_loop_exact
    ({ remaining := dots.stations.entries } :
      alloc.collections.btree.map.Iter Std.U32 State)
    ({ counters := { entries := [] } } :
      minerva.metis.version_vector.VersionVector))
  intro station
  rw [high_water_post, denote_observeRows]
  · simp [VersionVector.denoteNat]
  · simp [VersionVector.Ordered]

/-- High-water coordinates are row maxima, with zero for a missing row. -/
theorem dot_set_high_water_lookup_exact (dots : WholeState)
    (canonical : WholeCanonical dots) :
    minerva.metis.dot_set.dot_set_high_water_extraction_root dots
      ⦃ result => result.1 = dots ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            match lookupRow station dots.stations.entries with
            | none => 0
            | some row => (highWaterWord row).val ⦄ := by
  apply WP.spec_mono (dot_set_high_water_exact dots)
  intro result exact
  refine ⟨exact.1, fun station => ?_⟩
  rw [exact.2 station, observedAt_lookupRow _ _ canonical.1]

end Station

/-! Observation exactness adds no axioms beyond executable collection models. -/

/-- info: 'Station.mem_denoteRows_at_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.mem_denoteRows_at_iff

/-- info: 'Station.station_contains_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.station_contains_exact

/-- info: 'Station.denote_observeRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.denote_observeRows

/-- info: 'Station.observedAt_lookupRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.observedAt_lookupRow

/-- info: 'Station.present_at_or_below_floor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.present_at_or_below_floor

/-- info: 'Station.first_beyond_floor_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.first_beyond_floor_absent

/-- info: 'Station.floor_le_highWaterWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.floor_le_highWaterWord

/-- info: 'Station.station_high_water_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.station_high_water_exact

/-- info: 'Station.dot_set_contains_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_contains_exact

/-- info: 'Station.dot_set_floor_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_floor_exact

/-- info: 'Station.dot_set_floor_lookup_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_floor_lookup_exact

/-- info: 'Station.highWaterWord_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.highWaterWord_spec

/-- info: 'Station.dot_set_high_water_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_high_water_exact

/-- info: 'Station.dot_set_high_water_lookup_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_high_water_lookup_exact

/-- info: 'Station.observeRows_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.observeRows_ordered

/-- info: 'Station.dot_set_floor_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_floor_entries

/-- info: 'Station.dot_set_high_water_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_high_water_entries
