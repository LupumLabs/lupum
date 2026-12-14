/- Exact station-row emission for certified compacted maps. -/
import EpochBasis.RefoundImages
import ByteVec

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

namespace EpochBasis.RefoundEncode

abbrev Counters := RefoundImages.Counters
abbrev Certified := RefoundDecode.Certified
abbrev ImageIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Counters)

private theorem contiguous_step (images : Slice Counters)
    (complete : ∀ index (inside : index < images.val.length), images.val[index].1.val = index + 1)
    (iter : ImageIter) (slice : iter.iter.slice = images) (aligned : iter.iter.i = iter.count.val)
    (within : iter.iter.i ≤ images.val.length) :
    metis.rhapsody.refound.wire.images_are_contiguous_loop.body iter ⦃ result =>
      match result with
      | .done value => value = true
      | .cont next => next.iter.slice = images ∧ next.iter.i = next.count.val ∧
          next.iter.i ≤ images.val.length ∧ images.val.length - next.iter.i < images.val.length - iter.iter.i ⦄ := by
  by_cases available : iter.iter.i < images.val.length
  · have capacity := images.property
    obtain ⟨nextCount, added, countValue⟩ := WP.spec_imp_exists
      (Std.Usize.add_spec (x := iter.count) (y := 1#usize) (by scalar_tac))
    have expected := complete iter.iter.i available
    have counterBound := images.val[iter.iter.i].1.hmax
    have castValue : (UScalar.cast .U64 iter.count).val = iter.count.val :=
      UScalar.cast_inBounds_spec .U64 iter.count (by scalar_tac)
    obtain ⟨nextCounter, incremented, counterValue⟩ := WP.spec_imp_exists
      (Std.U64.add_spec (x := UScalar.cast .U64 iter.count) (y := 1#u64) (by scalar_tac))
    have same : images.val[iter.iter.i].1 = nextCounter := UScalar.eq_of_val_eq (by scalar_tac)
    simp [metis.rhapsody.refound.wire.images_are_contiguous_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next,
      slice, available, added]
    rcases pairEq : images.val[iter.iter.i] with ⟨new, old⟩
    have equal : new = nextCounter := by simpa only [pairEq] using same
    simp [equal, lift, incremented]
    scalar_tac
  · have exhausted : images.val.length ≤ iter.iter.i := by omega
    simp [metis.rhapsody.refound.wire.images_are_contiguous_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next,
      slice, available]

/-- A complete image prefix discharges the generated predicate and its checked arithmetic. -/
theorem contiguous_spec (images : Slice Counters)
    (complete : ∀ index (inside : index < images.val.length), images.val[index].1.val = index + 1) :
    metis.rhapsody.refound.wire.images_are_contiguous images ⦃ result => result = true ⦄ := by
  unfold metis.rhapsody.refound.wire.images_are_contiguous
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  unfold metis.rhapsody.refound.wire.images_are_contiguous_loop
  apply loop.spec_decr_nat
    (measure := fun iter : ImageIter => images.val.length - iter.iter.i)
    (inv := fun iter => iter.iter.slice = images ∧ iter.iter.i = iter.count.val ∧
      iter.iter.i ≤ images.val.length)
    (post := fun result => result = true)
  · intro iter invariant
    obtain ⟨result, returned, post⟩ := WP.spec_imp_exists
      (contiguous_step images complete iter invariant.1 invariant.2.1 invariant.2.2)
    rw [returned]
    cases result <;> simpa only [WP.spec_ok, and_assoc] using post
  · simp

def entryBytes : List Counters → List Std.U8
  | [] => []
  | pair :: rest => (core.num.U64.to_be_bytes pair.2).val ++ entryBytes rest

@[simp]
theorem entryBytes_length (images : List Counters) : (entryBytes images).length = 8 * images.length := by
  induction images with
  | nil => rfl
  | cons pair rest ih => simp [entryBytes, ih]; omega

private theorem emit_step (new old : Std.U64) (rest : List Counters)
    (bounded : ((new, old) :: rest).length ≤ Usize.max) (out : alloc.vec.Vec Std.U8)
    (within : out.val.length + 8 ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.encode_station_loop.body ⟨(new, old) :: rest, bounded⟩ out
      ⦃ flow => ∃ next, flow = cont (⟨rest, by simp only [List.length_cons] at bounded; omega⟩, next) ∧
        next.val = out.val ++ (core.num.U64.to_be_bytes old).val ⦄ := by
  obtain ⟨next, returned, exact⟩ := WP.spec_imp_exists
    (MinervaExtract.ByteVec.extendFromSlice_exact out
      (Array.to_slice (core.num.U64.to_be_bytes old)) (by simpa [Array.to_slice] using within))
  simp [metis.rhapsody.refound.wire.RefoundMap.encode_station_loop.body,
    alloc.vec.into_iter.IteratorIntoIter.next, lift, returned]
  exact exact

/-- The owned iterator emits old counters in the supplied image order. -/
theorem encode_entries_spec (images : alloc.vec.into_iter.IntoIter Counters) (out : alloc.vec.Vec Std.U8)
    (within : out.val.length + (entryBytes images.val).length ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.encode_station_loop images out
      ⦃ result => result.val = out.val ++ entryBytes images.val ⦄ := by
  unfold metis.rhapsody.refound.wire.RefoundMap.encode_station_loop
  let target := out.val ++ entryBytes images.val
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.into_iter.IntoIter Counters × alloc.vec.Vec Std.U8 => state.1.val.length)
    (inv := fun state => state.2.val ++ entryBytes state.1.val = target ∧
      state.2.val.length + (entryBytes state.1.val).length ≤ Usize.max)
    (post := fun result : alloc.vec.Vec Std.U8 => result.val = target)
    (body := fun state => metis.rhapsody.refound.wire.RefoundMap.encode_station_loop.body state.1 state.2)
    (x := (images, out))
  · intro state invariant
    rcases state with ⟨iter, buffer⟩
    rcases iter with ⟨schedule, bounded⟩
    cases schedule with
    | nil =>
        simpa [metis.rhapsody.refound.wire.RefoundMap.encode_station_loop.body,
          alloc.vec.into_iter.IteratorIntoIter.next, entryBytes] using invariant.1
    | cons pair rest =>
        rcases pair with ⟨new, old⟩
        have room : buffer.val.length + 8 ≤ Usize.max := by
          have capacity := invariant.2
          simp only [entryBytes_length, List.length_cons] at capacity
          omega
        obtain ⟨flow, returned, next, same, bytes⟩ := WP.spec_imp_exists (emit_step new old rest bounded buffer room)
        rw [returned, same]
        simp only [WP.spec_ok]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [bytes]
          simpa only [entryBytes, List.append_assoc] using invariant.1
        · rw [bytes]
          have capacity := invariant.2
          simp only [entryBytes_length, List.length_append, Array.length_eq, List.length_cons] at capacity ⊢
          scalar_tac
        · simp
  · exact ⟨rfl, within⟩

def stationBytes (map : Refound.Map) (station : Std.U32) (ceiling : Std.U64) : List Std.U8 :=
  (core.num.U32.to_be_bytes station).val ++ (core.num.U64.to_be_bytes ceiling).val ++
    (core.num.U64.to_be_bytes (VersionVector.getValue station map.live.entries)).val ++
    entryBytes (RefoundImages.sortedImages map station)

private theorem live_exact (map : Refound.Map) (station : Std.U32) :
    metis.rhapsody.refound.RefoundMap.live_of map station =
      ok (VersionVector.getValue station map.live.entries) := by
  simp only [metis.rhapsody.refound.RefoundMap.live_of, alloc.collections.btree.map.BTreeMap.get,
    VersionVector.lookup_eq_pure, bind_tc_ok, core.option.OptionShared0T.copied,
    core.option.Option.unwrap_or, VersionVector.getValue, MinervaExtract.OrderedEntries.get]
  cases found : VersionVector.lookupPure station map.live.entries <;> simp_all [VersionVector.lookupPure]

@[simp]
theorem stationBytes_length (map : Certified) (station : Std.U32) (ceiling : Std.U64) :
    (stationBytes map.val station ceiling).length =
      20 + 8 * (VersionVector.getValue station map.val.live.entries).val := by
  have count := congrArg List.length (RefoundImages.image_counters_prefix map station)
  simp only [List.length_map, List.length_range'] at count
  simp [stationBytes, count]
  omega

/-- A certified row emits its V1 header and old counters, preserving the preceding buffer. -/
theorem encode_station_spec (map : Certified) (station : Std.U32) (ceiling : Std.U64)
    (out : alloc.vec.Vec Std.U8)
    (within : out.val.length + 20 +
      8 * (VersionVector.getValue station map.val.live.entries).val ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.encode_station map.val out station ceiling ⦃ result =>
      result.1.val = out.val ++ stationBytes map.val station ceiling ∧
      result.2.val = (VersionVector.getValue station map.val.live.entries).val ⦄ := by
  let live := VersionVector.getValue station map.val.live.entries
  have count := congrArg List.length (RefoundImages.image_counters_prefix map station)
  have selectedLength : (RefoundImages.stationEntries map.val station).length = live.val := by
    simpa [RefoundImages.sortedImages] using count
  obtain ⟨images, collected, imagesExact⟩ := WP.spec_imp_exists
    (RefoundImages.station_images_spec map station (by dsimp [live] at selectedLength; omega))
  have imageLength : images.val.length = live.val := by
    simpa [imagesExact] using count
  have imagePrefix := RefoundImages.image_counters_prefix map station
  rw [← imagesExact] at imagePrefix
  have complete : ∀ index (inside : index < images.val.length), images.val[index].1.val = index + 1 := by
    intro index inside
    have inRange : index < (VersionVector.getValue station map.val.live.entries).val := by
      change index < live.val
      omega
    have atIndex := congrArg (fun values : List Nat => values[index]!) imagePrefix
    simp [inside, inRange] at atIndex
    omega
  obtain ⟨checked, checkReturned, passed⟩ := WP.spec_imp_exists (contiguous_spec (alloc.vec.Vec.deref images) complete)
  subst checked
  have countCast : UScalar.cast .U64 (alloc.vec.Vec.len images) = live := by
    apply UScalar.eq_of_val_eq
    have cast := UScalar.cast_inBounds_spec .U64 (alloc.vec.Vec.len images) (by
      have bounded := live.hmax
      scalar_tac)
    simpa using cast.trans imageLength
  obtain ⟨out1, firstReturned, firstBytes⟩ := WP.spec_imp_exists
    (MinervaExtract.ByteVec.extendFromSlice_exact out (Array.to_slice (core.num.U32.to_be_bytes station))
      (by simp [Array.to_slice]; omega))
  have firstLength : out1.val.length = out.val.length + 4 := by simp [firstBytes, Array.to_slice]
  obtain ⟨out2, secondReturned, secondBytes⟩ := WP.spec_imp_exists
    (MinervaExtract.ByteVec.extendFromSlice_exact out1 (Array.to_slice (core.num.U64.to_be_bytes ceiling))
      (by simp [Array.to_slice]; omega))
  have secondLength : out2.val.length = out.val.length + 12 := by
    simp [secondBytes, Array.to_slice, firstLength]
  obtain ⟨out3, thirdReturned, thirdBytes⟩ := WP.spec_imp_exists
    (MinervaExtract.ByteVec.extendFromSlice_exact out2 (Array.to_slice (core.num.U64.to_be_bytes live))
      (by simp [Array.to_slice]; omega))
  have thirdLength : out3.val.length = out.val.length + 20 := by
    simp [thirdBytes, Array.to_slice, secondLength]
  obtain ⟨result, emitted, exact⟩ := WP.spec_imp_exists
    (encode_entries_spec images out3 (by simp only [entryBytes_length, imageLength, thirdLength]; exact within))
  simp only [metis.rhapsody.refound.wire.RefoundMap.encode_station, collected, bind_tc_ok,
    checkReturned, ↓reduceIte, lift, countCast, live_exact]
  change (do
    massert (live = live)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (core.num.U32.to_be_bytes station))
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 (Array.to_slice (core.num.U64.to_be_bytes ceiling))
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 (Array.to_slice (core.num.U64.to_be_bytes live))
    let result ← metis.rhapsody.refound.wire.RefoundMap.encode_station_loop images out3
    ok (result, alloc.vec.Vec.len images)) ⦃ result =>
      result.1.val = out.val ++ stationBytes map.val station ceiling ∧ result.2.val = live.val ⦄
  simp only [massert, ↓reduceIte, bind_tc_ok, firstReturned, secondReturned, thirdReturned, emitted, WP.spec_ok]
  simp [exact, thirdBytes, secondBytes, firstBytes, Array.to_slice, stationBytes,
    imagesExact, live, List.append_assoc]
  simpa using count

end EpochBasis.RefoundEncode

example (station : Std.U32) :
    core.fmt.rt.Argument.new_display minerva.U32.Insts.CoreFmtDisplay station = ok () := rfl

example {T : Type} (partialEq : core.cmp.PartialEq T T) (value : T) :
    core.cmp.Eq.assert_fields_are_eq.default ⟨partialEq, fun _ => ok ()⟩ value = ok () := rfl

/-- info: 'minerva.metis.rhapsody.refound.wire.images_are_contiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minerva.metis.rhapsody.refound.wire.images_are_contiguous

/-- info: 'minerva.metis.rhapsody.refound.wire.RefoundMap.station_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minerva.metis.rhapsody.refound.wire.RefoundMap.station_images

/-- info: 'minerva.metis.rhapsody.refound.wire.RefoundMap.encode_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minerva.metis.rhapsody.refound.wire.RefoundMap.encode_station

/-- info: 'minerva.metis.rhapsody.refound.wire.RefoundMap.to_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minerva.metis.rhapsody.refound.wire.RefoundMap.to_bytes

/-- info: 'minerva.metis.rhapsody.refound.wire.refound_map_to_bytes_extraction_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minerva.metis.rhapsody.refound.wire.refound_map_to_bytes_extraction_root

/-- info: 'EpochBasis.RefoundEncode.contiguous_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundEncode.contiguous_spec

/-- info: 'EpochBasis.RefoundEncode.entryBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundEncode.entryBytes_length

/-- info: 'EpochBasis.RefoundEncode.encode_entries_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundEncode.encode_entries_spec

/-- info: 'EpochBasis.RefoundEncode.stationBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundEncode.stationBytes_length

/-- info: 'EpochBasis.RefoundEncode.encode_station_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundEncode.encode_station_spec
