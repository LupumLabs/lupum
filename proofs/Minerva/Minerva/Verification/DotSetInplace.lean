import Station.Extensionality

/-! Exact generated in-place DotSet merge correspondence on the existing
executable collection carrier. Native collections, loans, allocation, lifecycle,
translation and source-to-binary preservation remain independent premises. -/

open Aeneas Aeneas.Std Result ControlFlow
open minerva Station
open alloc.collections.btree.map alloc.collections.btree.map.entry
open minerva.alloc.collections.btree.map.entry

set_option maxHeartbeats 2000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.DotSetInplace.EntryModel

theorem vacant_insert_exact {K V A : Type}
    (ord : core.cmp.Ord K) (cloneA : core.clone.Clone A)
    (cursor : VacantEntry K V A) (value : V) :
    VacantEntry.insert ord cloneA cursor value =
      ok (value, fun returned => { cursor with after := (cursor.key, returned) :: cursor.after }) := rfl

theorem vacant_insert_rebuild {K V A : Type}
    (ord : core.cmp.Ord K) (cloneA : core.clone.Clone A)
    (cursor : VacantEntry K V A) (value : V) :
    (do
      let (returned, back) ← VacantEntry.insert ord cloneA cursor value
      ok (returned, VersionVector.CollectionModel.rebuild (Entry.Vacant (back returned)))) =
    ok (value, ({ entries := cursor.before ++ (cursor.key, value) :: cursor.after } : BTreeMap K V A)) := rfl

theorem occupied_get_exact {K V A : Type}
    (ord : core.cmp.Ord K) (cloneA : core.clone.Clone A)
    (cursor : OccupiedEntry K V A) :
    OccupiedEntry.get ord cloneA cursor = ok cursor.value := rfl

theorem occupied_insert_exact {K V A : Type}
    (ord : core.cmp.Ord K) (cloneA : core.clone.Clone A)
    (cursor : OccupiedEntry K V A) (value : V) :
    OccupiedEntry.insert ord cloneA cursor value =
      ok (cursor.value, { cursor with value := value }, id) := rfl

theorem occupied_insert_rebuild {K V A : Type}
    (ord : core.cmp.Ord K) (cloneA : core.clone.Clone A)
    (cursor : OccupiedEntry K V A) (value : V) :
    (do
      let (old, changed, back) ← OccupiedEntry.insert ord cloneA cursor value
      ok (old, VersionVector.CollectionModel.rebuild (Entry.Occupied (back changed)))) =
    ok (cursor.value, ({ entries := cursor.before ++ (cursor.key, value) :: cursor.after } : BTreeMap K V A)) := rfl

end Minerva.Verification.DotSetInplace.EntryModel

/-- info: 'Minerva.Verification.DotSetInplace.EntryModel.vacant_insert_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.EntryModel.vacant_insert_exact
/-- info: 'Minerva.Verification.DotSetInplace.EntryModel.vacant_insert_rebuild' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.EntryModel.vacant_insert_rebuild
/-- info: 'Minerva.Verification.DotSetInplace.EntryModel.occupied_get_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.EntryModel.occupied_get_exact
/-- info: 'Minerva.Verification.DotSetInplace.EntryModel.occupied_insert_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.EntryModel.occupied_insert_exact
/-- info: 'Minerva.Verification.DotSetInplace.EntryModel.occupied_insert_rebuild' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.EntryModel.occupied_insert_rebuild

namespace Minerva.Verification.DotSetInplace

abbrev Map := alloc.collections.btree.map.BTreeMap Std.U32 State Global
abbrev Iter := alloc.collections.btree.map.Iter Std.U32 State

private theorem seek_normal (station : Std.U32) (entries : List (Std.U32 × State))
    (sample : State) :
    ∃ before found after,
      VersionVector.CollectionModel.seek core.cmp.OrdU32 station entries =
        ok (before, found, after) ∧
      found = lookupRow station entries ∧
      ∀ value, before ++ (station, value) :: after = insertRow station value entries := by
  have inserted := insert_u32_eq_insertRow station sample entries
  unfold alloc.collections.btree.map.BTreeMap.insert at inserted
  cases seekEq : VersionVector.CollectionModel.seek core.cmp.OrdU32 station entries with
  | fail error => simp [seekEq] at inserted
  | div => simp [seekEq] at inserted
  | ok parts =>
      rcases parts with ⟨before, found, after⟩
      simp [seekEq] at inserted
      refine ⟨before, found, after, rfl, inserted.1, ?_⟩
      intro value
      have valueInserted := insert_u32_eq_insertRow station value entries
      unfold alloc.collections.btree.map.BTreeMap.insert at valueInserted
      simp [seekEq] at valueInserted
      exact valueInserted.2

/-- Exact consumed-entry update: old observation chooses the callback, and
    both generated backward paths reconstruct the existing ordered insert.
    This is a primitive protocol law, not a replacement whole-set merge. -/
theorem entry_update_eq (station : Std.U32) (entries : List (Std.U32 × State))
    (sample : State) (update : Option State → Result State) :
    (do
      let (cursor, back) ← alloc.collections.btree.map.BTreeMap.entry
        core.core.clone.CloneGlobal core.cmp.OrdU32 ({ entries := entries } : Map) station
      match cursor with
      | .Vacant vacant =>
          let value ← update none
          let (returned, insertBack) ← VacantEntry.insert
            core.cmp.OrdU32 core.core.clone.CloneGlobal vacant value
          ok (back (.Vacant (insertBack returned)))
      | .Occupied occupied =>
          let held ← OccupiedEntry.get core.cmp.OrdU32 core.core.clone.CloneGlobal occupied
          let value ← update (some held)
          let (_, changed, insertBack) ← OccupiedEntry.insert
            core.cmp.OrdU32 core.core.clone.CloneGlobal occupied value
          ok (back (.Occupied (insertBack changed)))) =
    (do
      let value ← update (lookupRow station entries)
      ok ({ entries := insertRow station value entries } : Map)) := by
  obtain ⟨before, found, after, seekEq, foundEq, rebuildEq⟩ := seek_normal station entries sample
  unfold alloc.collections.btree.map.BTreeMap.entry
  simp only [seekEq, bind_tc_ok]
  cases found with
  | none =>
      simp only [← foundEq, VacantEntry.insert, bind_tc_ok]
      cases updated : update none <;>
        simp [updated, VersionVector.CollectionModel.rebuild, rebuildEq]
  | some held =>
      simp only [← foundEq, OccupiedEntry.get, OccupiedEntry.insert, bind_tc_ok]
      cases updated : update (some held) <;>
        simp [updated, VersionVector.CollectionModel.rebuild, rebuildEq]

private theorem inplace_body_cons (station : Std.U32) (incoming : State)
    (rest : List (Std.U32 × State)) (self : WholeState) :
    metis.dot_set.algebra.DotSet.merge_from_loop.body
        ({ remaining := (station, incoming) :: rest } : Iter) self =
    (do
      let merged ← match lookupRow station self.stations.entries with
        | none => metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone incoming
        | some held => metis.dot_set.station.StationDots.merge held incoming
      ok (cont (({ remaining := rest } : Iter),
        ({ stations := { entries := insertRow station merged self.stations.entries } } : WholeState)))) := by
  rcases self with ⟨⟨entries⟩⟩
  obtain ⟨before, found, after, seekEq, foundEq, rebuildEq⟩ :=
    seek_normal station entries incoming
  unfold metis.dot_set.algebra.DotSet.merge_from_loop.body
  simp only [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    bind_tc_ok]
  unfold alloc.collections.btree.map.BTreeMap.entry
  simp only [seekEq, bind_tc_ok]
  cases found with
  | none =>
      simp only [← foundEq, VacantEntry.insert, bind_tc_ok]
      cases merged : metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone incoming <;>
        simp [seekEq, merged, VacantEntry.insert, OccupiedEntry.get,
          OccupiedEntry.insert, VersionVector.CollectionModel.rebuild, rebuildEq]
  | some held =>
      simp only [← foundEq, OccupiedEntry.get, OccupiedEntry.insert, bind_tc_ok]
      cases merged : metis.dot_set.station.StationDots.merge held incoming <;>
        simp [seekEq, merged, VacantEntry.insert, OccupiedEntry.get,
          OccupiedEntry.insert, VersionVector.CollectionModel.rebuild, rebuildEq]

private theorem pure_body_cons (station : Std.U32) (incoming : State)
    (rest : List (Std.U32 × State)) (map : Map) :
    metis.dot_set.algebra.DotSet.merge_loop.body
        ({ remaining := (station, incoming) :: rest } : Iter) map =
    (do
      let merged ← match lookupRow station map.entries with
        | none => metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone incoming
        | some held => metis.dot_set.station.StationDots.merge held incoming
      ok (cont (({ remaining := rest } : Iter),
        ({ entries := insertRow station merged map.entries } : Map)))) := by
  rcases map with ⟨entries⟩
  unfold metis.dot_set.algebra.DotSet.merge_loop.body
  simp only [alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    bind_tc_ok]
  change (do
    let found ← alloc.collections.btree.map.BTreeMap.get
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
      core.cmp.OrdU32 core.cmp.OrdU32 ({ entries := entries } : Map) station
    let merged ← core.option.Option.map_or_else
      metis.dot_set.algebra.DotSet.merge.closure.Insts.CoreOpsFunctionFnOnceTupleStationDots
      metis.dot_set.algebra.DotSet.merge.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedStationDotsStationDots
      found incoming incoming
    let (_, output) ← alloc.collections.btree.map.BTreeMap.insert
      core.core.clone.CloneGlobal core.cmp.OrdU32 ({ entries := entries } : Map) station merged
    ok (cont (({ remaining := rest } : Iter), output))) = _
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases found : lookupRow station entries <;>
    simp only [core.option.Option.map_or_else,
      metis.dot_set.algebra.DotSet.merge.closure.Insts.CoreOpsFunctionFnOnceTupleStationDots.call_once,
      metis.dot_set.algebra.DotSet.merge.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedStationDotsStationDots.call_once]
  · cases merged : metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone incoming <;>
      simp [merged, insert_u32_eq_insertRow]
  · rename_i held
    cases merged : metis.dot_set.station.StationDots.merge held incoming <;>
      simp [merged, insert_u32_eq_insertRow]

/-- Equality follows the complete captured loop one source iteration at a
    time. Row failure/divergence propagates identically on both sides. -/
theorem loop_eq_pure (iter : Iter) (self : WholeState) :
    metis.dot_set.algebra.DotSet.merge_from_loop iter self =
    (do
      let map ← metis.dot_set.algebra.DotSet.merge_loop iter self.stations
      ok ({ stations := map } : WholeState)) := by
  rcases iter with ⟨entries⟩
  induction entries generalizing self with
  | nil =>
      unfold metis.dot_set.algebra.DotSet.merge_from_loop
        metis.dot_set.algebra.DotSet.merge_loop
      rw [loop, loop]
      simp [metis.dot_set.algebra.DotSet.merge_from_loop.body,
        metis.dot_set.algebra.DotSet.merge_loop.body,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons entry rest ih =>
      rcases entry with ⟨station, incoming⟩
      unfold metis.dot_set.algebra.DotSet.merge_from_loop
        metis.dot_set.algebra.DotSet.merge_loop
      rw [loop, loop]
      dsimp only
      rw [inplace_body_cons, pure_body_cons]
      cases found : lookupRow station self.stations.entries with
      | none =>
          simp only [found]
          cases merged : metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone incoming with
          | fail error => simp [merged]
          | div => simp [merged]
          | ok value =>
              simp only [merged, bind_tc_ok]
              exact ih ({ stations := { entries := insertRow station value self.stations.entries } } : WholeState)
      | some held =>
          simp only [found]
          cases merged : metis.dot_set.station.StationDots.merge held incoming with
          | fail error => simp [merged]
          | div => simp [merged]
          | ok value =>
              simp only [merged, bind_tc_ok]
              exact ih ({ stations := { entries := insertRow station value self.stations.entries } } : WholeState)

theorem merge_from_eq_pure (left right : WholeState) :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root left right =
      metis.dot_set.algebra.dot_set_merge_extraction_root left right := by
  unfold metis.dot_set.algebra.dot_set_merge_from_extraction_root
    metis.dot_set.algebra.dot_set_merge_extraction_root
    metis.dot_set.algebra.DotSet.merge_from metis.dot_set.algebra.DotSet.merge
  simp only [alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    bind_tc_ok]
  exact loop_eq_pure _ left

/-- Actual captured in-place root returns normally, preserves canonical form,
    and realizes exactly station-tagged support union. -/
theorem merge_from_spec (left right : WholeState)
    (leftCanonical : WholeCanonical left) (rightCanonical : WholeCanonical right) :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root left right
      ⦃ output => WholeCanonical output ∧
        denoteWhole output = pure.FrameSupport.merge (denoteWhole left) (denoteWhole right) ⦄ := by
  rw [merge_from_eq_pure]
  exact dot_set_merge_spec left right leftCanonical rightCanonical

/-- Both actual generated operations have normal returns whose complete
    represented contexts are equal by canonical extensionality. -/
theorem complete (left right : WholeState)
    (leftCanonical : WholeCanonical left) (rightCanonical : WholeCanonical right) :
    ∃ inplace pureOutput,
      metis.dot_set.algebra.dot_set_merge_from_extraction_root left right = ok inplace ∧
      metis.dot_set.algebra.dot_set_merge_extraction_root left right = ok pureOutput ∧
      WholeCanonical inplace ∧ WholeCanonical pureOutput ∧
      denoteWhole inplace = pure.FrameSupport.merge (denoteWhole left) (denoteWhole right) ∧
      inplace = pureOutput := by
  obtain ⟨inplace, inplaceCall, inplaceCanonical, inplaceMeaning⟩ :=
    WP.spec_imp_exists (merge_from_spec left right leftCanonical rightCanonical)
  obtain ⟨pureOutput, pureCall, pureCanonical, pureMeaning⟩ :=
    WP.spec_imp_exists (dot_set_merge_spec left right leftCanonical rightCanonical)
  refine ⟨inplace, pureOutput, inplaceCall, pureCall, inplaceCanonical, pureCanonical, inplaceMeaning, ?_⟩
  exact whole_eq_of_denote_eq inplaceCanonical pureCanonical (inplaceMeaning.trans pureMeaning.symm)

end Minerva.Verification.DotSetInplace

/-- info: 'Minerva.Verification.DotSetInplace.entry_update_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.entry_update_eq
/-- info: 'Minerva.Verification.DotSetInplace.loop_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.loop_eq_pure
/-- info: 'Minerva.Verification.DotSetInplace.merge_from_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.merge_from_eq_pure
/-- info: 'Minerva.Verification.DotSetInplace.merge_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.merge_from_spec
/-- info: 'Minerva.Verification.DotSetInplace.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplace.complete
