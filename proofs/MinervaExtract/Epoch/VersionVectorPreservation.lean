/- Ordered-result preservation for the independently generated VersionVector meet. -/
import Epoch.VersionVectorOrder

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Epoch.VersionVectorPreservation

abbrev Vector := minerva.metis.version_vector.VersionVector
abbrev Map := alloc.collections.btree.map.BTreeMap
  VersionVector.Key VersionVector.Value Global

private theorem seek_eq_pure (key : VersionVector.Key)
    (entries : List (VersionVector.Key × VersionVector.Value)) :
    Epoch.CollectionModel.seek core.cmp.OrdU32 key entries =
      ok (VersionVector.seekPure key entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : key.val < heldKey.val
      · have compared : compare key.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr before
        simp [Epoch.CollectionModel.seek, VersionVector.seekPure,
          core.cmp.OrdU32, core.cmp.impls.OrdU32.cmp, before, compared]
      · by_cases equal : key.val = heldKey.val
        · have compared : compare key.val heldKey.val = .eq :=
            Nat.compare_eq_eq.mpr equal
          simp [Epoch.CollectionModel.seek, VersionVector.seekPure,
            core.cmp.OrdU32, core.cmp.impls.OrdU32.cmp, equal]
        · have after : heldKey.val < key.val := by omega
          have compared : compare key.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr after
          simp [Epoch.CollectionModel.seek, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, compared, ih]
          rcases split : VersionVector.seekPure key rest with
            ⟨prior, found, later⟩
          simp [before, equal, split]

private theorem btree_insert_eq (key : VersionVector.Key)
    (value : VersionVector.Value)
    (entries : List (VersionVector.Key × VersionVector.Value)) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU32 { entries := entries } key value =
      ok ((VersionVector.seekPure key entries).2.1,
        { entries := VersionVector.insertValue key value entries }) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_eq_pure]
  rcases split : VersionVector.seekPure key entries with
    ⟨before, found, after⟩
  simp only [bind_tc_ok]
  have rebuilt := VersionVector.seekPure_rebuild_insertValue key value entries
  simp [split] at rebuilt
  simp [rebuilt]

private def finishEntry (key : VersionVector.Key)
    (value : VersionVector.Value) :
    List (VersionVector.Key × VersionVector.Value) ×
      Option VersionVector.Value ×
      List (VersionVector.Key × VersionVector.Value) →
      List (VersionVector.Key × VersionVector.Value)
  | (before, none, after) => before ++ (key, value) :: after
  | (before, some held, after) =>
      before ++
        (key, if held.val < value.val then value else held) :: after

private theorem finish_seek_eq_insertMax (key : VersionVector.Key)
    (value : VersionVector.Value)
    (entries : List (VersionVector.Key × VersionVector.Value)) :
    finishEntry key value (VersionVector.seekPure key entries) =
      VersionVector.insertMax key value entries := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : key.val < heldKey.val
      · simp [VersionVector.seekPure, finishEntry,
          VersionVector.insertMax, before]
      · by_cases equal : key.val = heldKey.val
        · have keyExact : key = heldKey := UScalar.eq_of_val_eq equal
          simp [VersionVector.seekPure, finishEntry,
            VersionVector.insertMax, keyExact]
        · rcases split : VersionVector.seekPure key rest with
            ⟨prior, found, after⟩
          cases found <;>
            simp [VersionVector.seekPure, finishEntry,
              VersionVector.insertMax, before, equal, split] at ih ⊢
          all_goals exact ih

private theorem merge_body_nil (map : Map) :
    minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
        { remaining := [] } map = ok (.done map) := by
  simp [minerva.metis.version_vector.lattice.VersionVector.merge_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem merge_body_cons (key : VersionVector.Key)
    (value : VersionVector.Value)
    (rest entries : List (VersionVector.Key × VersionVector.Value)) :
    minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
        { remaining := (key, value) :: rest } { entries := entries } =
      ok (.cont ({ remaining := rest },
        { entries := VersionVector.insertMax key value entries })) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
  simp [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  unfold alloc.collections.btree.map.BTreeMap.entry
  rw [seek_eq_pure]
  generalize splitEq : VersionVector.seekPure key entries = split
  rcases split with ⟨before, found, after⟩
  cases found with
  | none =>
      simp [alloc.collections.btree.map.entry.Entry.and_modify,
        alloc.collections.btree.map.entry.Entry.or_insert,
        Epoch.CollectionModel.rebuild]
      simpa [splitEq, finishEntry] using
        finish_seek_eq_insertMax key value entries
  | some held =>
      simp [alloc.collections.btree.map.entry.Entry.and_modify,
        alloc.collections.btree.map.entry.Entry.or_insert,
        Epoch.CollectionModel.rebuild,
        minerva.metis.version_vector.lattice.VersionVector.merge.closure.Insts.CoreOpsFunctionFnOnceTupleMutU64Tuple.call_once,
        core.cmp.Ord.max.default, core.cmp.Ord.max_body,
        core.cmp.impls.PartialOrdU64.lt]
      split <;> rename_i compared <;>
        simpa [splitEq, finishEntry, compared] using
          finish_seek_eq_insertMax key value entries

private theorem merge_loop_fold
    (iter : alloc.collections.btree.map.Iter
      VersionVector.Key VersionVector.Value)
    (map : Map) :
    minerva.metis.version_vector.lattice.VersionVector.merge_loop iter map
      ⦃ result => result.entries =
        VersionVector.foldMax map.entries iter.remaining ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.merge_loop
  let target := VersionVector.foldMax map.entries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter
        VersionVector.Key VersionVector.Value × Map) =>
      state.1.remaining.length)
    (inv := fun state =>
      VersionVector.foldMax state.2.entries state.1.remaining = target)
    (post := fun result => result.entries = target)
    (body := fun state =>
      minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
        state.1 state.2)
    (x := (iter, map))
  · intro state invariant
    rcases state with ⟨nextIter, nextMap⟩
    rcases nextIter with ⟨schedule⟩
    rcases nextMap with ⟨entries⟩
    cases schedule with
    | nil =>
        rw [merge_body_nil]
        simpa [VersionVector.foldMax] using invariant
    | cons pair rest =>
        rcases pair with ⟨key, value⟩
        rw [merge_body_cons]
        simpa [VersionVector.foldMax] using invariant
  · rfl

private theorem min_trait_eq (left right : VersionVector.Value) :
    core.cmp.Ord.min.trait_default core.cmp.OrdU64 left right =
      ok (core.cmp.impls.OrdU64.min left right) := by
  unfold core.cmp.Ord.min.trait_default core.cmp.Ord.min.default
    core.cmp.Ord.min_body
  simp [liftFun2, core.cmp.impls.OrdU64.min,
    core.cmp.impls.PartialOrdU64.lt]
  split <;> rfl

private theorem observe_eq_pure (vector : Vector)
    (station : VersionVector.Key) (counter : VersionVector.Value) :
    minerva.metis.version_vector.VersionVector.observe vector station counter =
      ok ⟨⟨VersionVector.observePure station counter
        vector.counters.entries⟩⟩ := by
  obtain ⟨⟨entries⟩⟩ := vector
  unfold minerva.metis.version_vector.VersionVector.observe
  rw [Epoch.VersionVectorOrder.get_eq_pure]
  simp only [bind_tc_ok]
  split
  · rename_i advances
    rw [btree_insert_eq]
    simp only [bind_tc_ok]
    have fires :
        (VersionVector.getValue station entries).val < counter.val := by
      scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, fires]
  · rename_i stays
    have holds :
        ¬(VersionVector.getValue station entries).val < counter.val := by
      scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, holds]

private theorem meet_body_nil (other acc : Vector) :
    minerva.metis.version_vector.lattice.VersionVector.meet_loop.body other
        { remaining := [] } acc = ok (.done acc) := by
  simp [minerva.metis.version_vector.lattice.VersionVector.meet_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem meet_body_cons (other : Vector)
    (station : VersionVector.Key) (counter : VersionVector.Value)
    (rest : List (VersionVector.Key × VersionVector.Value)) (acc : Vector) :
    minerva.metis.version_vector.lattice.VersionVector.meet_loop.body other
        { remaining := (station, counter) :: rest } acc =
      ok (.cont (⟨rest⟩,
        ⟨⟨VersionVector.meetStep other.counters.entries
          acc.counters.entries (station, counter)⟩⟩)) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.meet_loop.body
  simp [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  rw [Epoch.VersionVectorOrder.get_eq_pure]
  simp only [bind_tc_ok]
  rw [min_trait_eq]
  simp only [bind_tc_ok]
  rw [observe_eq_pure]
  simp [VersionVector.meetStep]

private theorem meet_loop_fold
    (iter : alloc.collections.btree.map.Iter VersionVector.Key
      VersionVector.Value)
    (other acc : Vector) :
    minerva.metis.version_vector.lattice.VersionVector.meet_loop iter other acc
      ⦃ result => result.counters.entries =
        VersionVector.meetFold other.counters.entries iter.remaining
          acc.counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.meet_loop
  let target := VersionVector.meetFold other.counters.entries iter.remaining
    acc.counters.entries
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter
        VersionVector.Key VersionVector.Value × Vector) =>
      state.1.remaining.length)
    (inv := fun state =>
      VersionVector.meetFold other.counters.entries state.1.remaining
        state.2.counters.entries = target)
    (post := fun result => result.counters.entries = target)
    (body := fun state =>
      minerva.metis.version_vector.lattice.VersionVector.meet_loop.body other
        state.1 state.2)
    (x := (iter, acc))
  · intro state invariant
    rcases state with ⟨nextIter, nextAcc⟩
    rcases nextIter with ⟨schedule⟩
    cases schedule with
    | nil =>
        rw [meet_body_nil]
        simpa [VersionVector.meetFold] using invariant
    | cons pair rest =>
        rcases pair with ⟨station, counter⟩
        rw [meet_body_cons]
        simpa [VersionVector.meetFold] using invariant
  · rfl

/-- Generated merge preserves strict order from its cloned left map. -/
theorem merge_ordered (left right : Vector)
    (leftOrdered : VersionVector.Ordered left.counters.entries) :
    minerva.metis.version_vector.lattice.VersionVector.merge left right
      ⦃ result => VersionVector.Ordered result.counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.merge
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with merge_loop_fold
  rw [counters_post]
  exact VersionVector.ordered_foldMax left.counters.entries
    right.counters.entries leftOrdered

/-- Generated meet rebuilds an ordered sparse map from an empty accumulator. -/
theorem meet_ordered (left right : Vector) :
    minerva.metis.version_vector.lattice.VersionVector.meet left right
      ⦃ result => VersionVector.Ordered result.counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.meet
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with meet_loop_fold
  rw [meet_post]
  exact VersionVector.ordered_meetFold right.counters.entries
    left.counters.entries [] (by simp [VersionVector.Ordered])

/-! ## Axiom footprint -/

/-- info: 'Epoch.VersionVectorPreservation.merge_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_ordered

/-- info: 'Epoch.VersionVectorPreservation.meet_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_ordered

end Epoch.VersionVectorPreservation
