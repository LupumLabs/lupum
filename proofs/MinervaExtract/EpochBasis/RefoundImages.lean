/- Exact station-image collection over the certified compacted domain. -/
import EpochBasis.RefoundDecode

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

namespace EpochBasis.RefoundImages

abbrev Dot := Refound.Dot
abbrev Certified := RefoundDecode.Certified
abbrev Counters := Std.U64 × Std.U64

def stationEntries (map : Refound.Map) (station : Std.U32) : List (Dot × Dot) :=
  map.compacted.entries.filter (fun pair => pair.1.station == station)

def counters (pair : Dot × Dot) : Counters := (pair.2.counter.val, pair.1.counter.val)

def compareCounters (left right : Counters) : Ordering :=
  match compare left.1.val right.1.val with
  | .eq => compare left.2.val right.2.val
  | other => other

def sortedImages (map : Refound.Map) (station : Std.U32) : List Counters :=
  ((stationEntries map station).map counters).insertionSort
    (fun left right => compareCounters left right ≠ .gt)

private def firstDot (station : Std.U32) : Dot := ⟨station, ⟨1#u64, by decide⟩⟩

private def lastDot (station : Std.U32) : Dot :=
  ⟨station, ⟨18446744073709551615#u64, by decide⟩⟩

private def keyBorrow : core.borrow.Borrow (Dot × Dot) Dot :=
  { borrow := fun pair => ok pair.1 }

private theorem lower_exact (station : Std.U32) (pair : Dot × Dot) :
    Station.CollectionModel.aboveLowerBound metis.dot.Dot.Insts.CoreCmpOrd keyBorrow
      (.Included (firstDot station)) pair = ok (decide (station.val ≤ pair.1.station.val)) := by
  simp only [Station.CollectionModel.aboveLowerBound, keyBorrow, bind_tc_ok, Refound.cmp_exact]
  have positive := pair.1.counter.property
  simp only [Refound.compareDot, firstDot]
  cases order : compare pair.1.station.val station.val <;>
    simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt]
  all_goals try omega
  by_cases one : pair.1.counter.val.val = 1 <;> simp [one]

private theorem upper_exact (station : Std.U32) (pair : Dot × Dot) :
    Station.CollectionModel.belowUpperBound metis.dot.Dot.Insts.CoreCmpOrd keyBorrow
      (.Included (lastDot station)) pair = ok (decide (pair.1.station.val ≤ station.val)) := by
  simp only [Station.CollectionModel.belowUpperBound, keyBorrow, bind_tc_ok, Refound.cmp_exact]
  have bounded := pair.1.counter.val.hmax
  simp only [Refound.compareDot, lastDot]
  cases order : compare pair.1.station.val station.val <;>
    simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt]
  all_goals try omega
  by_cases below : pair.1.counter.val.val < 18446744073709551615
  · simp [below]
  · have last : pair.1.counter.val.val = 18446744073709551615 := by omega
    simp [last]

private theorem range_exact (entries : List (Dot × Dot)) (station : Std.U32) :
    Station.CollectionModel.selectRange metis.dot.Dot.Insts.CoreCmpOrd keyBorrow
      (.Included (firstDot station)) (.Included (lastDot station)) entries =
      ok (entries.filter (fun pair => pair.1.station == station)) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      simp only [Station.CollectionModel.selectRange, lower_exact, upper_exact, ih, bind_tc_ok,
        List.filter_cons]
      by_cases same : pair.1.station = station
      · simp [same]
      · have different : pair.1.station.val ≠ station.val := fun h => same (UScalar.eq_of_val_eq h)
        by_cases lower : station.val ≤ pair.1.station.val <;>
          by_cases upper : pair.1.station.val ≤ station.val <;> simp_all
        omega

private theorem body_next (old image : Dot) (rest : List (Dot × Dot)) (station : Std.U32)
    (same : image.station = station) (images next : alloc.vec.Vec Counters)
    (pushed : alloc.vec.Vec.push images (counters (old, image)) = ok next) :
    metis.rhapsody.refound.wire.RefoundMap.station_images_loop.body
      station ⟨(old, image) :: rest⟩ images = ok (cont (⟨rest⟩, next)) := by
  simp [metis.rhapsody.refound.wire.RefoundMap.station_images_loop.body,
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    metis.dot.Dot.impl.station, metis.dot.Dot.impl.counter, core.num.nonzero.NonZero.get,
    same]
  change (do
    let next ← alloc.vec.Vec.push images (counters (old, image))
    ok (cont ((⟨rest⟩ : alloc.collections.btree.map.Range Dot Dot), next))) = _
  rw [pushed]
  rfl

private theorem collect_exact (entries : List (Dot × Dot)) (station : Std.U32)
    (preserved : ∀ pair ∈ entries, pair.2.station = station) (images : alloc.vec.Vec Counters)
    (fits : images.val.length + entries.length ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.station_images_loop ⟨entries⟩ station images
      ⦃ out => out.val = images.val ++ entries.map counters ⦄ := by
  induction entries generalizing images with
  | nil =>
      unfold metis.rhapsody.refound.wire.RefoundMap.station_images_loop
      rw [loop]
      simp [metis.rhapsody.refound.wire.RefoundMap.station_images_loop.body,
        alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons pair rest ih =>
      rcases pair with ⟨old, image⟩
      have same := preserved (old, image) (by simp)
      obtain ⟨next, pushed, exact⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec images (counters (old, image)) (by simp only [List.length_cons] at fits; omega))
      have room : next.val.length + rest.length ≤ Usize.max := by
        simp only [exact, List.length_append, List.length_cons, List.length_nil] at *
        omega
      obtain ⟨out, returned, result⟩ := WP.spec_imp_exists
        (ih (fun pair member => preserved pair (by simp [member])) next room)
      unfold metis.rhapsody.refound.wire.RefoundMap.station_images_loop
      rw [loop]
      dsimp only
      rw [body_next old image rest station same images next pushed]
      change metis.rhapsody.refound.wire.RefoundMap.station_images_loop ⟨rest⟩ station next
        ⦃ out => out.val = images.val ++ ((old, image) :: rest).map counters ⦄
      simp [returned, result, exact, List.append_assoc]

private theorem counters_cmp_exact (left right : Counters) :
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64).cmp left right =
      ok (compareCounters left right) := by
  simp [Pair.Insts.CoreCmpOrd.cmp, compareCounters]
  cases compare left.1.val right.1.val <;> rfl

/-- The generated collector returns the exact sorted station row when its buffer fits. -/
theorem station_images_spec (map : Certified) (station : Std.U32)
    (fits : (stationEntries map.val station).length ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.station_images map.val station
      ⦃ out => out.val = sortedImages map.val station ⦄ := by
  have preserved : ∀ pair ∈ stationEntries map.val station, pair.2.station = station := by
    intro pair member
    obtain ⟨stored, same⟩ := List.mem_filter.mp member
    have found := map.property.domain.ordered.lookup_iff pair.1 pair.2 |>.mpr stored
    exact (map.property.compacted.range pair.1 pair.2 found).1.trans (by simpa using same)
  obtain ⟨images, collected, exact⟩ := WP.spec_imp_exists
    (collect_exact (stationEntries map.val station) station preserved
      (alloc.vec.Vec.new Counters) (by simpa [alloc.vec.Vec.new] using fits))
  obtain ⟨sorted, returned, result⟩ := WP.spec_imp_exists
    (MinervaExtract.SliceSort.sort_unstable_exact
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) compareCounters
      counters_cmp_exact (alloc.vec.Vec.deref_mut images).1)
  unfold metis.rhapsody.refound.wire.RefoundMap.station_images
  simp only [core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN,
    core.num.nonzero.NonZeroU64NonZeroU64Inner.MAX, metis.dot.Dot.new,
    core.ops.range.RangeInclusive.new, bind_tc_ok,
    alloc.collections.btree.map.BTreeMap.range,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    bind_assoc_eq, lift, alloc.vec.Vec.deref_mut]
  change (do
    let entries ← Station.CollectionModel.selectRange metis.dot.Dot.Insts.CoreCmpOrd keyBorrow
      (.Included (firstDot station)) (.Included (lastDot station)) map.val.compacted.entries
    let images ← metis.rhapsody.refound.wire.RefoundMap.station_images_loop ⟨entries⟩ station
      (alloc.vec.Vec.new Counters)
    let sorted ← core.slice.Slice.sort_unstable
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) (alloc.vec.Vec.deref_mut images).1
    ok ((alloc.vec.Vec.deref_mut images).2 sorted)) ⦃ out => out.val = sortedImages map.val station ⦄
  rw [range_exact]
  change (do
    let images ← metis.rhapsody.refound.wire.RefoundMap.station_images_loop
      ⟨stationEntries map.val station⟩ station (alloc.vec.Vec.new Counters)
    let sorted ← core.slice.Slice.sort_unstable
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) (alloc.vec.Vec.deref_mut images).1
    ok ((alloc.vec.Vec.deref_mut images).2 sorted)) ⦃ out => out.val = sortedImages map.val station ⦄
  change core.slice.Slice.sort_unstable
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) images = ok sorted at returned
  simp only [alloc.vec.Vec.deref_mut] at result
  simp [collected, returned, alloc.vec.Vec.deref_mut, result, exact,
    alloc.vec.Vec.new, sortedImages]

theorem mem_sortedImages_iff (map : Certified) (station : Std.U32) (pair : Counters) :
    pair ∈ sortedImages map.val station ↔ ∃ old image : Dot,
      Refound.lookupDot old map.val.compacted.entries = some image ∧
      old.station = station ∧ counters (old, image) = pair := by
  simp only [sortedImages, List.mem_insertionSort, List.mem_map, stationEntries, List.mem_filter]
  constructor
  · rintro ⟨⟨old, image⟩, ⟨stored, same⟩, equal⟩
    exact ⟨old, image, (map.property.domain.ordered.lookup_iff old image).mpr stored,
      by simpa using same, equal⟩
  · rintro ⟨old, image, stored, same, equal⟩
    exact ⟨(old, image), ⟨Refound.lookupDot_mem stored, by simp [same]⟩, equal⟩

theorem mem_image_counters_iff (map : Certified) (station : Std.U32) (counter : Nat) :
    counter ∈ (sortedImages map.val station).map (fun pair => pair.1.val) ↔
      0 < counter ∧ counter ≤ (VersionVector.getValue station map.val.live.entries).val := by
  constructor
  · intro member
    obtain ⟨pair, member, same⟩ := List.mem_map.mp member
    obtain ⟨old, image, stored, atStation, equal⟩ := (mem_sortedImages_iff map station pair).mp member
    have bound := (map.property.compacted.range old image stored).2
    have positive := image.counter.property
    have value : image.counter.val.val = counter := (congrArg (fun pair => pair.1.val) equal).trans same
    simp only [Refound.live, atStation] at bound
    omega
  · rintro ⟨positive, bounded⟩
    let image : Dot := ⟨station, ⟨⟨counter, by
      have := (VersionVector.getValue station map.val.live.entries).hmax
      omega⟩, by change counter ≠ 0; omega⟩⟩
    obtain ⟨old, stored⟩ := map.property.domain.complete image bounded
    have same : old.station = station := (map.property.compacted.range old image stored).1.symm
    apply List.mem_map.mpr
    exact ⟨counters (old, image), (mem_sortedImages_iff map station _).mpr
      ⟨old, image, stored, same, rfl⟩, rfl⟩

private theorem compareCounters_le (left right : Counters) :
    compareCounters left right ≠ .gt ↔
      left.1.val < right.1.val ∨ left.1.val = right.1.val ∧ left.2.val ≤ right.2.val := by
  unfold compareCounters
  cases order : compare left.1.val right.1.val <;>
    simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt]
  omega

private instance : Std.Total (fun left right : Counters => compareCounters left right ≠ .gt) := by
  constructor
  intro left right
  simp only [compareCounters_le]
  omega

private instance : IsTrans Counters (fun left right => compareCounters left right ≠ .gt) := by
  constructor
  intro left middle right first second
  simp only [compareCounters_le] at *
  omega

private theorem image_counters_ordered (map : Refound.Map) (station : Std.U32) :
    ((sortedImages map station).map (fun pair => pair.1.val)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  apply (List.pairwise_insertionSort
    (fun left right => compareCounters left right ≠ .gt) _).imp
  intro left right order
  have := (compareCounters_le left right).mp order
  omega

private theorem dot_eq {left right : Dot} (station : left.station = right.station)
    (counter : left.counter.val.val = right.counter.val.val) : left = right := by
  have counters : left.counter = right.counter := Subtype.ext (UScalar.eq_of_val_eq counter)
  cases left
  cases right
  simp_all

private theorem image_counters_nodup (map : Certified) (station : Std.U32) :
    ((sortedImages map.val station).map (fun pair => pair.1.val)).Nodup := by
  apply ((List.perm_insertionSort
    (fun left right => compareCounters left right ≠ .gt) _).map (fun pair => pair.1.val)).nodup_iff.mpr
  rw [List.map_map]
  have ordered := map.property.domain.ordered.filter (fun pair => pair.1.station == station)
  have unique : (stationEntries map.val station).Nodup := ordered.imp (by
    intro left right before same
    cases same
    simp [Refound.Before] at before)
  apply unique.map_on
  intro left leftMember right rightMember same
  obtain ⟨leftStored, leftStation⟩ := List.mem_filter.mp leftMember
  obtain ⟨rightStored, rightStation⟩ := List.mem_filter.mp rightMember
  have leftFound := (map.property.domain.ordered.lookup_iff left.1 left.2).mpr leftStored
  have rightFound := (map.property.domain.ordered.lookup_iff right.1 right.2).mpr rightStored
  have leftImage := (map.property.compacted.range left.1 left.2 leftFound).1
  have rightImage := (map.property.compacted.range right.1 right.2 rightFound).1
  have images : left.2 = right.2 := dot_eq (by simp_all) same
  have sources := map.property.compacted.injective left.1 right.1 left.2 leftFound (images ▸ rightFound)
  exact Prod.ext sources images

/-- Every live image appears once, in counter order. -/
theorem image_counters_prefix (map : Certified) (station : Std.U32) :
    (sortedImages map.val station).map (fun pair => pair.1.val) =
      List.range' 1 (VersionVector.getValue station map.val.live.entries).val := by
  have strict : ((sortedImages map.val station).map (fun pair => pair.1.val)).Pairwise (· < ·) :=
    ((image_counters_ordered map.val station).and (image_counters_nodup map station)).imp
      (by intro left right order; omega)
  apply strict.eq_of_mem_iff (List.pairwise_lt_range' _ _)
  · intro counter
    rw [mem_image_counters_iff]
    simp only [List.mem_range', Nat.one_mul]
    constructor
    · intro bounded
      exact ⟨counter - 1, by omega, by omega⟩
    · rintro ⟨index, bounded, rfl⟩
      omega
  · decide

/-- Capacity is measured against the certified live count, including empty station rows. -/
theorem station_images_prefix_spec (map : Certified) (station : Std.U32)
    (fits : (VersionVector.getValue station map.val.live.entries).val ≤ Usize.max) :
    metis.rhapsody.refound.wire.RefoundMap.station_images map.val station ⦃ out =>
      out.val.map (fun pair => pair.1.val) =
        List.range' 1 (VersionVector.getValue station map.val.live.entries).val ∧
      out.val.length = (VersionVector.getValue station map.val.live.entries).val ⦄ := by
  have count := congrArg List.length (image_counters_prefix map station)
  have size : (stationEntries map.val station).length =
      (VersionVector.getValue station map.val.live.entries).val := by
    simpa [sortedImages] using count
  obtain ⟨out, returned, exact⟩ := WP.spec_imp_exists
    (station_images_spec map station (by omega))
  simp only [returned, WP.spec_ok, exact]
  exact ⟨image_counters_prefix map station, by simpa using count⟩

end EpochBasis.RefoundImages

/-- info: 'EpochBasis.RefoundImages.station_images_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundImages.station_images_spec
/-- info: 'EpochBasis.RefoundImages.mem_sortedImages_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundImages.mem_sortedImages_iff
/-- info: 'EpochBasis.RefoundImages.mem_image_counters_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundImages.mem_image_counters_iff
/-- info: 'EpochBasis.RefoundImages.image_counters_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundImages.image_counters_prefix
/-- info: 'EpochBasis.RefoundImages.station_images_prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundImages.station_images_prefix_spec
