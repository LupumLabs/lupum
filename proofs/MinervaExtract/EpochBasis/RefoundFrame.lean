/- Canonical frame traversal over certified sparse station rows. -/
import EpochBasis.RefoundEncode

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

namespace EpochBasis.RefoundFrame

abbrev Certified := RefoundDecode.Certified
abbrev Rows := List (Std.U32 × Std.U64)
abbrev RowIter := alloc.collections.btree.map.Iter Std.U32 Std.U64

private abbrev countClosure :=
  metis.rhapsody.refound.wire.RefoundMap.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32U64Usize

private theorem count_loop (iter : RowIter) (count : Std.Usize)
    (within : count.val + iter.remaining.length ≤ Usize.max) :
    metis.version_vector.VersionVector.fold_observed_loop countClosure iter count ()
      ⦃ result => result.val = count.val + iter.remaining.length ⦄ := by
  unfold metis.version_vector.VersionVector.fold_observed_loop
  let target := count.val + iter.remaining.length
  apply loop.spec_decr_nat
    (measure := fun state : RowIter × Std.Usize × Unit => state.1.remaining.length)
    (inv := fun state => state.2.1.val + state.1.remaining.length = target)
    (post := fun result : Std.Usize => result.val = target)
    (body := fun state => metis.version_vector.VersionVector.fold_observed_loop.body
      countClosure state.1 state.2.1 state.2.2)
    (x := (iter, count, ()))
  · rintro ⟨⟨rows⟩, current, ⟨⟩⟩ invariant
    change current.val + rows.length = target at invariant
    cases rows with
    | nil =>
        simpa [metis.version_vector.VersionVector.fold_observed_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
          using invariant
    | cons row rest =>
        rcases row with ⟨station, ceiling⟩
        obtain ⟨next, added, exact⟩ := WP.spec_imp_exists
          (Std.Usize.add_spec (x := current) (y := 1#usize) (by simp_all [target]; omega))
        simp [metis.version_vector.VersionVector.fold_observed_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          metis.rhapsody.refound.wire.RefoundMap.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32U64Usize.call_mut,
          added]
        simp only [List.length_cons] at invariant
        scalar_tac
  · rfl

/-- The generated header fold counts each stored ceiling row once. -/
theorem observed_count_spec (ceilings : metis.version_vector.VersionVector)
    (within : ceilings.counters.entries.length ≤ Usize.max) :
    metis.version_vector.VersionVector.fold_observed
      metis.rhapsody.refound.wire.RefoundMap.to_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32U64Usize
      ceilings 0#usize ()
      ⦃ result => result.val = ceilings.counters.entries.length ⦄ := by
  unfold metis.version_vector.VersionVector.fold_observed
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  simpa using count_loop ⟨ceilings.counters.entries⟩ 0#usize (by simpa using within)

def rowsBytes (map : Refound.Map) (rows : Rows) : List Std.U8 :=
  rows.flatMap (fun row => RefoundEncode.stationBytes map row.1 row.2)

def entriesCount (map : Refound.Map) (rows : Rows) : Nat :=
  (rows.map (fun row => (VersionVector.getValue row.1 map.live.entries).val)).sum

@[simp]
theorem rowsBytes_length (map : Certified) (rows : Rows) :
    (rowsBytes map.val rows).length = 20 * rows.length + 8 * entriesCount map.val rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simp only [rowsBytes, List.flatMap_cons, List.length_append,
        RefoundEncode.stationBytes_length, List.length_cons, entriesCount, List.map_cons,
        List.sum_cons] at *
      omega

private abbrev rowClosure :=
  metis.rhapsody.refound.wire.RefoundMap.to_bytes.closure_1.Insts.CoreOpsFunctionFnMutTuplePairVecU8UsizeU32U64PairVecU8Usize

private theorem rows_loop (map : Certified) (iter : RowIter)
    (out : alloc.vec.Vec Std.U8) (emitted : Std.Usize)
    (bytesWithin : out.val.length + (rowsBytes map.val iter.remaining).length ≤ Usize.max)
    (countWithin : emitted.val + entriesCount map.val iter.remaining ≤ Usize.max) :
    metis.version_vector.VersionVector.fold_observed_loop rowClosure iter (out, emitted) map.val
      ⦃ result => result.1.val = out.val ++ rowsBytes map.val iter.remaining ∧
        result.2.val = emitted.val + entriesCount map.val iter.remaining ⦄ := by
  unfold metis.version_vector.VersionVector.fold_observed_loop
  let bytes := out.val ++ rowsBytes map.val iter.remaining
  let count := emitted.val + entriesCount map.val iter.remaining
  have bytesBound : bytes.length ≤ Usize.max := by simpa [bytes] using bytesWithin
  apply loop.spec_decr_nat
    (measure := fun state : RowIter × (alloc.vec.Vec Std.U8 × Std.Usize) × Refound.Map =>
      state.1.remaining.length)
    (inv := fun state => state.2.2 = map.val ∧
      state.2.1.1.val ++ rowsBytes map.val state.1.remaining = bytes ∧
      state.2.1.2.val + entriesCount map.val state.1.remaining = count)
    (post := fun result : alloc.vec.Vec Std.U8 × Std.Usize =>
      result.1.val = bytes ∧ result.2.val = count)
    (body := fun state => metis.version_vector.VersionVector.fold_observed_loop.body
      rowClosure state.1 state.2.1 state.2.2)
    (x := (iter, (out, emitted), map.val))
  · rintro ⟨⟨rows⟩, ⟨buffer, current⟩, held⟩ ⟨same, byteExact, countExact⟩
    change held = map.val at same
    subst held
    change buffer.val ++ rowsBytes map.val rows = bytes at byteExact
    change current.val + entriesCount map.val rows = count at countExact
    cases rows with
    | nil =>
        simpa [metis.version_vector.VersionVector.fold_observed_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          rowsBytes, entriesCount] using And.intro byteExact countExact
    | cons row rest =>
        rcases row with ⟨station, ceiling⟩
        have bufferBound := congrArg List.length byteExact
        simp only [List.length_append, rowsBytes_length, List.length_cons,
          entriesCount, List.map_cons, List.sum_cons] at bufferBound
        obtain ⟨⟨nextBuffer, rowCount⟩, rowReturned, rowExact⟩ := WP.spec_imp_exists
          (RefoundEncode.encode_station_spec map station ceiling buffer (by omega))
        dsimp only at rowExact
        have sumBound : current.val + rowCount.val ≤ Usize.max := by
          simp only [entriesCount, List.map_cons, List.sum_cons] at countExact
          dsimp [count] at countExact
          omega
        obtain ⟨nextCount, added, addedExact⟩ := WP.spec_imp_exists
          (Std.Usize.add_spec (x := current) (y := rowCount) sumBound)
        simp [metis.version_vector.VersionVector.fold_observed_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          metis.rhapsody.refound.wire.RefoundMap.to_bytes.closure_1.Insts.CoreOpsFunctionFnMutTuplePairVecU8UsizeU32U64PairVecU8Usize.call_mut,
          rowReturned, added]
        constructor
        · rw [rowExact.1]
          simpa only [rowsBytes, List.flatMap_cons, List.append_assoc] using byteExact
        · simp only [entriesCount, List.map_cons, List.sum_cons] at countExact
          unfold entriesCount
          scalar_tac
  · exact ⟨rfl, rfl, rfl⟩

/-- The generated row fold appends exact row bytes and accumulates their live counts. -/
theorem encode_rows_spec (map : Certified) (out : alloc.vec.Vec Std.U8) (emitted : Std.Usize)
    (bytesWithin : out.val.length + (rowsBytes map.val map.val.ceilings.counters.entries).length ≤ Usize.max)
    (countWithin : emitted.val + entriesCount map.val map.val.ceilings.counters.entries ≤ Usize.max) :
    metis.version_vector.VersionVector.fold_observed
      metis.rhapsody.refound.wire.RefoundMap.to_bytes.closure_1.Insts.CoreOpsFunctionFnMutTuplePairVecU8UsizeU32U64PairVecU8Usize
      map.val.ceilings (out, emitted) map.val
      ⦃ result => result.1.val = out.val ++ rowsBytes map.val map.val.ceilings.counters.entries ∧
        result.2.val = emitted.val + entriesCount map.val map.val.ceilings.counters.entries ⦄ := by
  unfold metis.version_vector.VersionVector.fold_observed
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  simpa using rows_loop map ⟨map.val.ceilings.counters.entries⟩ out emitted bytesWithin countWithin

private theorem indicator_sum {K : Type} [DecidableEq K] (keys : List K) (key : K) :
    (keys.map (fun held => if key = held then 1 else 0)).sum = keys.count key := by
  induction keys with
  | nil => simp
  | cons held rest ih =>
      by_cases same : key = held <;> simp_all [eq_comm, Nat.add_comm]

private theorem partition_count {A K : Type} [DecidableEq K] (key : A → K)
    (entries : List A) (keys : List K) (unique : keys.Nodup)
    (covered : ∀ entry ∈ entries, key entry ∈ keys) :
    (keys.map (fun station => (entries.filter (fun entry => decide (key entry = station))).length)).sum =
      entries.length := by
  induction entries with
  | nil => simp
  | cons entry rest ih =>
      have countRow (station : K) :
          (((entry :: rest).filter (fun item => decide (key item = station))).length) =
            (if key entry = station then 1 else 0) +
              (rest.filter (fun item => decide (key item = station))).length := by
        by_cases same : key entry = station <;> simp [same, Nat.add_comm]
      simp only [countRow, List.sum_map_add, indicator_sum,
        List.count_eq_one_of_mem unique (covered entry (by simp)),
        ih (by intro item member; exact covered item (by simp [member])), List.length_cons]
      omega

private theorem station_entries_length (map : Certified) (station : Std.U32) :
    (RefoundImages.stationEntries map.val station).length =
      (VersionVector.getValue station map.val.live.entries).val := by
  simpa [RefoundImages.sortedImages] using
    congrArg List.length (RefoundImages.image_counters_prefix map station)

/-- Canonical ceiling keys partition the complete compacted domain without repetition. -/
theorem entriesCount_eq_compacted_length (map : Certified) :
    entriesCount map.val map.val.ceilings.counters.entries = map.val.compacted.entries.length := by
  have covered : ∀ pair ∈ map.val.compacted.entries,
      pair.1.station ∈ map.val.ceilings.counters.entries.map Prod.fst := by
    rintro ⟨old, image⟩ member
    have found := (map.property.domain.ordered.lookup_iff old image).mpr member
    have bounded := map.property.domain.source old image found
    have positive := old.counter.property
    apply MinervaExtract.OrderedEntries.key_mem_of_get_positive
    dsimp only [Refound.ceiling, VersionVector.getValue] at bounded
    scalar_tac
  have partition := partition_count (fun pair : Refound.Dot × Refound.Dot => pair.1.station)
    map.val.compacted.entries (map.val.ceilings.counters.entries.map Prod.fst)
    (MinervaExtract.OrderedEntries.ordered_keys_nodup _ map.property.ceilings_canonical.2) covered
  simp only [List.map_map] at partition
  have counts (row : Std.U32 × Std.U64) :
      (map.val.compacted.entries.filter (fun pair => decide (pair.1.station = row.1))).length =
        (VersionVector.getValue row.1 map.val.live.entries).val := by
    have same : (fun pair : Refound.Dot × Refound.Dot => decide (pair.1.station = row.1)) =
        (fun pair => pair.1.station == row.1) := by
      funext pair
      by_cases equal : pair.1.station = row.1 <;> simp [equal]
    rw [same]
    exact station_entries_length map row.1
  simpa only [Function.comp_def, counts, entriesCount] using partition

/-- Bounded certified maps emit the exact V1 frame, including the final count assertion. -/
theorem to_bytes_spec (map : Certified)
    (within : 9 + 20 * map.val.ceilings.counters.entries.length +
      8 * map.val.compacted.entries.length ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.to_bytes map.val ⦃ out =>
      ∃ count : Std.U64, count.val = map.val.ceilings.counters.entries.length ∧
        out.val = 1#u8 :: (core.num.U64.to_be_bytes count).val ++
          rowsBytes map.val map.val.ceilings.counters.entries ⦄ := by
  obtain ⟨count, counted, countExact⟩ := WP.spec_imp_exists
    (observed_count_spec map.val.ceilings (by omega))
  have countWordBound : count.val ≤ UScalar.max .U64 := by
    norm_num [UScalar.max, UScalarTy.numBits, U64.max, U64.numBits]
    have platform := Usize.bounds_eq
    simp only [U32.max_eq, U64.max_eq] at platform
    omega
  have castExact : (UScalar.cast .U64 count).val = count.val :=
    UScalar.cast_inBounds_spec .U64 count countWordBound
  obtain ⟨rowSpace, rowsSized, rowSpaceExact⟩ := WP.spec_imp_exists
    (Std.Usize.mul_spec (x := count) (y := 20#usize) (by scalar_tac))
  obtain ⟨headerSpace, headerSized, headerSpaceExact⟩ := WP.spec_imp_exists
    (Std.Usize.add_spec (x := 9#usize) (y := rowSpace) (by scalar_tac))
  have liveSpec : metis.rhapsody.refound.RefoundMap.live_len map.val
      ⦃ result => result.val = map.val.compacted.entries.length ⦄ := by
    have bound : map.val.compacted.entries.length ≤ Usize.max := by omega
    simp [metis.rhapsody.refound.RefoundMap.live_len, alloc.collections.btree.map.BTreeMap.len, bound]
  obtain ⟨liveCount, liveCounted, liveExact⟩ := WP.spec_imp_exists liveSpec
  obtain ⟨entrySpace, entriesSized, entrySpaceExact⟩ := WP.spec_imp_exists
    (Std.Usize.mul_spec (x := liveCount) (y := 8#usize) (by scalar_tac))
  obtain ⟨capacity, frameSized, capacityExact⟩ := WP.spec_imp_exists
    (Std.Usize.add_spec (x := headerSpace) (y := entrySpace) (by scalar_tac))
  obtain ⟨version, pushed, versionExact⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity Std.U8 capacity) 1#u8
      (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]; omega))
  have versionBytes : version.val = [1#u8] := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using versionExact
  obtain ⟨header, headerReturned, headerExact⟩ := WP.spec_imp_exists
    (MinervaExtract.ByteVec.extendFromSlice_exact version
      (Array.to_slice (core.num.U64.to_be_bytes (UScalar.cast .U64 count)))
      (by simp [versionBytes, Array.to_slice]; omega))
  have headerLength : header.val.length = 9 := by simp [headerExact, versionBytes, Array.to_slice]
  obtain ⟨⟨out, emitted⟩, rowsReturned, rowsExact⟩ := WP.spec_imp_exists
    (encode_rows_spec map header 0#usize
      (by rw [headerLength, rowsBytes_length, entriesCount_eq_compacted_length]; omega)
      (by rw [entriesCount_eq_compacted_length]
          simpa using (show map.val.compacted.entries.length ≤ Usize.max by omega)))
  dsimp only at rowsExact
  have countMatches : emitted = liveCount := by
    apply UScalar.eq_of_val_eq
    have exact := rowsExact.2
    rw [entriesCount_eq_compacted_length] at exact
    have zero : (0#usize).val = 0 := by simp
    rw [zero, Nat.zero_add] at exact
    exact exact.trans liveExact.symm
  simp only [metis.rhapsody.refound.wire.RefoundMap.to_bytes, counted,
    metis.rhapsody.refound.wire.REFOUND_MAP_WIRE_ROW_PREFIX_LEN,
    metis.rhapsody.refound.wire.REFOUND_MAP_WIRE_HEADER_LEN,
    metis.rhapsody.refound.wire.REFOUND_MAP_WIRE_ENTRY_LEN,
    metis.rhapsody.refound.wire.REFOUND_MAP_WIRE_V1,
    rowsSized, headerSized, liveCounted, entriesSized, frameSized, pushed,
    lift, headerReturned, rowsReturned, countMatches, bind_tc_ok]
  dsimp! only
  simp only [↓reduceIte, WP.spec_ok]
  refine ⟨UScalar.cast .U64 count, castExact.trans countExact, ?_⟩
  rw [rowsExact.1, headerExact, versionBytes]
  simp [Array.to_slice]

/-- The constructed frame has exactly the byte length used by the checked capacity calculation. -/
theorem to_bytes_length_spec (map : Certified)
    (within : 9 + 20 * map.val.ceilings.counters.entries.length +
      8 * map.val.compacted.entries.length ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.to_bytes map.val ⦃ out =>
      out.val.length = 9 + 20 * map.val.ceilings.counters.entries.length +
        8 * map.val.compacted.entries.length ⦄ := by
  obtain ⟨out, returned, count, _, bytes⟩ := WP.spec_imp_exists (to_bytes_spec map within)
  rw [returned]
  simp only [WP.spec_ok, bytes, List.length_cons, List.length_append, Array.length_eq,
    rowsBytes_length, entriesCount_eq_compacted_length]
  scalar_tac

end EpochBasis.RefoundFrame

/-- info: 'EpochBasis.RefoundFrame.observed_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundFrame.observed_count_spec

/-- info: 'EpochBasis.RefoundFrame.rowsBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundFrame.rowsBytes_length

/-- info: 'EpochBasis.RefoundFrame.encode_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundFrame.encode_rows_spec

/-- info: 'EpochBasis.RefoundFrame.entriesCount_eq_compacted_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundFrame.entriesCount_eq_compacted_length

/-- info: 'EpochBasis.RefoundFrame.to_bytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundFrame.to_bytes_spec

/-- info: 'EpochBasis.RefoundFrame.to_bytes_length_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundFrame.to_bytes_length_spec
