/- Contract-relative proof layer for the extracted `VersionVector::merge`. -/
import VersionVector.Semantics
import VersionVector.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace VersionVector

abbrev Map := alloc.collections.btree.map.BTreeMap Key Value Global

/-- Representation relation between an abstract sparse counter function and
    the executable collection model. -/
def Represents (meaning : Key → Nat) (map : Map) : Prop :=
  ∀ query, denoteNat map.entries query = meaning query

def finishEntry (key : Key) (value : Value) :
    List (Key × Value) × Option Value × List (Key × Value) →
      List (Key × Value)
  | (before, none, after) => before ++ (key, value) :: after
  | (before, some held, after) =>
      before ++ (key, if held.val < value.val then value else held) :: after

set_option linter.unusedSimpArgs false in
theorem seek_eq_pure (key : Key) (entries : List (Key × Value)) :
    VersionVector.CollectionModel.seek core.cmp.OrdU32 key entries =
      ok (seekPure key entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : key.val < heldKey.val
      · have hcmp : compare key.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr hlt
        simp [VersionVector.CollectionModel.seek, seekPure, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, hlt, hcmp]
      · by_cases heq : key.val = heldKey.val
        · have hcmp : compare key.val heldKey.val = .eq :=
            Nat.compare_eq_eq.mpr heq
          simp [VersionVector.CollectionModel.seek, seekPure, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, hlt, heq, hcmp]
        · have hgt : heldKey.val < key.val := by omega
          have hcmp : compare key.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr hgt
          simp [VersionVector.CollectionModel.seek, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, hcmp, ih]
          rcases hrest : seekPure key rest with ⟨before, found, after⟩
          simp [seekPure, hlt, heq, hrest]

theorem lookup_eq_pure (key : Key) (entries : List (Key × Value)) :
    VersionVector.CollectionModel.lookup
        (core.borrow.Borrow.Blanket Key) core.cmp.OrdU32 key entries =
      ok (lookupPure key entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : key.val < heldKey.val
      · have hcmp : compare key.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr hlt
        simp [VersionVector.CollectionModel.lookup,
          core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, lookupPure, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, hlt, hcmp]
      · by_cases heq : key.val = heldKey.val
        · simp [VersionVector.CollectionModel.lookup,
            core.borrow.Borrow.Blanket,
            core.borrow.Borrow.Blanket.borrow, lookupPure, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, heq]
        · have hgt : heldKey.val < key.val := by omega
          have hcmp : compare key.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr hgt
          simp [VersionVector.CollectionModel.lookup,
            core.borrow.Borrow.Blanket,
            core.borrow.Borrow.Blanket.borrow, lookupPure, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, hlt, heq, hcmp, ih]

private theorem finish_seek_eq_insertMax (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    finishEntry key value (seekPure key entries) = insertMax key value entries := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : key.val < heldKey.val
      · simp [seekPure, finishEntry, insertMax, hlt]
      · by_cases heq : key.val = heldKey.val
        · have hkey : key = heldKey := UScalar.eq_of_val_eq heq
          simp [seekPure, finishEntry, insertMax, hkey]
        · rcases hrest : seekPure key rest with ⟨before, found, after⟩
          cases found <;>
            simp [seekPure, finishEntry, insertMax, hlt, heq, hrest] at ih ⊢
          all_goals exact ih

/-- Exact replacement semantics of the external ordered-map insertion model. -/
theorem btree_insert_eq (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU32 { entries := entries } key value =
      ok ((seekPure key entries).2.1,
        { entries := insertValue key value entries }) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_eq_pure]
  rcases hsplit : seekPure key entries with ⟨before, found, after⟩
  simp only [bind_tc_ok]
  have rebuilt := seekPure_rebuild_insertValue key value entries
  simp [hsplit] at rebuilt
  simp [rebuilt]

/-- The exact external-call sequence emitted for one Rust entry update. -/
def updateModel (map : Map) (key : Key) (value : Value) : Result Map := do
  let (cursor, entryBack) ←
    alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
      core.cmp.OrdU32 map key
  let (modified, modifyBack) ←
    alloc.collections.btree.map.entry.Entry.and_modify core.cmp.OrdU32
      core.core.clone.CloneGlobal
      minerva.metis.version_vector.lattice.VersionVector.merge.closure.Insts.CoreOpsFunctionFnOnceTupleMutU64Tuple
      cursor value
  let (held, insertBack) ←
    alloc.collections.btree.map.entry.Entry.or_insert core.cmp.OrdU32
      core.core.clone.CloneGlobal modified value
  ok (entryBack (modifyBack (insertBack held)))

private theorem updateModel_eq (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    updateModel { entries := entries } key value =
      ok { entries := insertMax key value entries } := by
  rw [show updateModel { entries := entries } key value =
      updateModel { entries := entries } key value from rfl]
  unfold updateModel alloc.collections.btree.map.BTreeMap.entry
  rw [seek_eq_pure]
  generalize hsplit : seekPure key entries = split
  rcases split with ⟨before, found, after⟩
  cases found with
  | none =>
      simp [alloc.collections.btree.map.entry.Entry.and_modify,
        alloc.collections.btree.map.entry.Entry.or_insert,
        VersionVector.CollectionModel.rebuild] at ⊢
      simpa [hsplit, finishEntry] using
        finish_seek_eq_insertMax key value entries
  | some held =>
      simp [alloc.collections.btree.map.entry.Entry.and_modify,
        alloc.collections.btree.map.entry.Entry.or_insert,
        VersionVector.CollectionModel.rebuild,
        minerva.metis.version_vector.lattice.VersionVector.merge.closure.Insts.CoreOpsFunctionFnOnceTupleMutU64Tuple.call_once,
        core.cmp.Ord.max.default, core.cmp.Ord.max_body,
        core.cmp.impls.PartialOrdU64.lt] at ⊢
      split <;> rename_i hcmp <;>
        simpa [hsplit, finishEntry, hcmp] using
          finish_seek_eq_insertMax key value entries

private theorem merge_body_nil (map : Map) :
    minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
        { remaining := [] } map = ok (.done map) := by
  simp [minerva.metis.version_vector.lattice.VersionVector.merge_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem merge_body_cons (key : Key) (value : Value)
    (rest : List (Key × Value)) (entries : List (Key × Value)) :
    minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
        { remaining := (key, value) :: rest } { entries := entries } =
      ok (.cont ({ remaining := rest },
        { entries := insertMax key value entries })) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
  simp [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  unfold alloc.collections.btree.map.BTreeMap.entry
  rw [seek_eq_pure]
  generalize hsplit : seekPure key entries = split
  rcases split with ⟨before, found, after⟩
  cases found with
  | none =>
      simp [alloc.collections.btree.map.entry.Entry.and_modify,
        alloc.collections.btree.map.entry.Entry.or_insert,
        VersionVector.CollectionModel.rebuild]
      simpa [hsplit, finishEntry] using
        finish_seek_eq_insertMax key value entries
  | some held =>
      simp [alloc.collections.btree.map.entry.Entry.and_modify,
        alloc.collections.btree.map.entry.Entry.or_insert,
        VersionVector.CollectionModel.rebuild,
        minerva.metis.version_vector.lattice.VersionVector.merge.closure.Insts.CoreOpsFunctionFnOnceTupleMutU64Tuple.call_once,
        core.cmp.Ord.max.default, core.cmp.Ord.max_body,
        core.cmp.impls.PartialOrdU64.lt]
      split <;> rename_i hcmp <;>
        simpa [hsplit, finishEntry, hcmp] using
          finish_seek_eq_insertMax key value entries

/-- The generated Rust loop terminates by exact iterator exhaustion and its
    result is the pure fold of the source entry update over that schedule. -/
theorem merge_loop_fold (iter : alloc.collections.btree.map.Iter Key Value)
    (map : Map) :
    minerva.metis.version_vector.lattice.VersionVector.merge_loop iter map
      ⦃ result => result.entries = foldMax map.entries iter.remaining ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.merge_loop
  let target := foldMax map.entries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter Key Value × Map) =>
      state.1.remaining.length)
    (inv := fun state => foldMax state.2.entries state.1.remaining = target)
    (post := fun result => result.entries = target)
    (body := fun state =>
      minerva.metis.version_vector.lattice.VersionVector.merge_loop.body
        state.1 state.2)
    (x := (iter, map))
  · intro state hInv
    rcases state with ⟨nextIter, nextMap⟩
    rcases nextIter with ⟨schedule⟩
    rcases nextMap with ⟨entries⟩
    cases schedule with
    | nil =>
        rw [merge_body_nil]
        simpa [foldMax] using hInv
    | cons pair rest =>
        rcases pair with ⟨key, value⟩
        rw [merge_body_cons]
        simpa [foldMax] using hInv
  · rfl

/-- The source-linked extraction root runs the generated implementation of
    `VersionVector::merge`; under the explicit collection model, its concrete
    entries are exactly the corresponding max-update fold. -/
theorem merge_fold
    (left right : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
      left right
      ⦃ result => result.counters.entries =
        foldMax left.counters.entries right.counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
    minerva.metis.version_vector.lattice.VersionVector.merge
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with merge_loop_fold
  assumption

/-- Missing stations denote zero, and the exact generated merge denotes
    pointwise maximum. The theorem is relative only to the executable
    `BTreeMap` primitive contract in `FunsExternal`. -/
theorem merge_pointwise_max
    (left right : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
      left right
      ⦃ result => ∀ query,
        denoteNat result.counters.entries query =
          Nat.max (denoteNat left.counters.entries query)
            (denoteNat right.counters.entries query) ⦄ := by
  step with merge_fold
  rename_i query
  rw [result_post]
  exact denote_foldMax left.counters.entries right.counters.entries query

/-- Representation-relation spelling of the main theorem: if each concrete
    input represents its abstract counter function, the generated source merge
    represents their pointwise join. -/
theorem merge_refines
    (leftMeaning rightMeaning : Key → Nat)
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Represents leftMeaning left.counters)
    (hRight : Represents rightMeaning right.counters) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
      left right
      ⦃ result => Represents
        (fun query => Nat.max (leftMeaning query) (rightMeaning query))
        result.counters ⦄ := by
  step with merge_pointwise_max
  unfold Represents
  intro query
  rw [result_post, hLeft query, hRight query]

/-- The same source-linked merge preserves zero elision when both inputs obey
    the representation invariant. -/
theorem merge_positive
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Positive left.counters.entries)
    (hRight : Positive right.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
      left right
      ⦃ result => Positive result.counters.entries ⦄ := by
  step with merge_fold
  rw [result_post]
  exact positive_foldMax left.counters.entries right.counters.entries hLeft hRight

/-- The source-linked merge preserves the ordered finite-map observation when
    its left input satisfies that collection contract. -/
theorem merge_ordered
    (left right : minerva.metis.version_vector.VersionVector)
    (hLeft : Ordered left.counters.entries) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
      left right
      ⦃ result => Ordered result.counters.entries ⦄ := by
  step with merge_fold
  rw [result_post]
  exact ordered_foldMax left.counters.entries right.counters.entries hLeft

/-! ### Pure spellings for the generated read, minimum, observation, and the
    meet and difference loops -/

theorem get_eq_pure (vector : minerva.metis.version_vector.VersionVector)
    (station : Key) :
    minerva.metis.version_vector.VersionVector.get vector station =
      ok (getValue station vector.counters.entries) := by
  unfold minerva.metis.version_vector.VersionVector.get
    alloc.collections.btree.map.BTreeMap.get
  rw [lookup_eq_pure]
  simp only [bind_tc_ok, core.option.OptionShared0T.copied]
  cases found : lookupPure station vector.counters.entries <;>
    simp [MinervaExtract.OrderedEntries.get, found,
      core.option.Option.unwrap_or]

/-- The generated meet loop reaches `Ord::min` through the library trait
    default, which computes the pure scalar minimum. -/
theorem min_trait_eq (left right : Value) :
    core.cmp.Ord.min.trait_default core.cmp.OrdU64 left right =
      ok (core.cmp.impls.OrdU64.min left right) := by
  unfold core.cmp.Ord.min.trait_default core.cmp.Ord.min.default
    core.cmp.Ord.min_body
  simp [liftFun2, core.cmp.impls.OrdU64.min, core.cmp.impls.PartialOrdU64.lt]
  split <;> rfl

theorem observe_eq_pure (vector : minerva.metis.version_vector.VersionVector)
    (station : Key) (counter : Value) :
    minerva.metis.version_vector.VersionVector.observe vector station counter =
      ok ⟨⟨observePure station counter vector.counters.entries⟩⟩ := by
  obtain ⟨⟨entries⟩⟩ := vector
  unfold minerva.metis.version_vector.VersionVector.observe
  rw [get_eq_pure]
  simp only [bind_tc_ok]
  split
  · rename_i advances
    rw [btree_insert_eq]
    simp only [bind_tc_ok]
    have fires : (getValue station entries).val < counter.val := by scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, fires]
  · rename_i stays
    have holds : ¬(getValue station entries).val < counter.val := by scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, holds]

/-- One pure step of the generated difference loop. -/
def differenceStep (otherEntries : List (Key × Value))
    (held : List (Key × Value)) (pair : Key × Value) :
    List (Key × Value) :=
  if (getValue pair.1 otherEntries).val < pair.2.val then
    insertValue pair.1 pair.2 held
  else held

/-- The pure denotation of the generated difference loop over its schedule. -/
def differenceFold (otherEntries schedule acc : List (Key × Value)) :
    List (Key × Value) :=
  schedule.foldl (differenceStep otherEntries) acc

theorem length_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    (insertValue key value entries).length ≤ entries.length + 1 := by
  induction entries with
  | nil => simp [insertValue]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      change (MinervaExtract.OrderedEntries.insert key value rest).length ≤
        rest.length + 1 at ih
      by_cases hlt : key.val < heldKey.val
      · simp [insertValue, hlt]
      · by_cases heq : key.val = heldKey.val
        · simp [insertValue, heq]
        · simp only [MinervaExtract.OrderedEntries.insert, if_neg hlt,
            if_neg heq, List.length_cons]
          omega

theorem length_observePure (station : Key) (counter : Value)
    (entries : List (Key × Value)) :
    (observePure station counter entries).length ≤ entries.length + 1 := by
  change (MinervaExtract.OrderedEntries.observe station counter entries).length ≤
    entries.length + 1
  unfold MinervaExtract.OrderedEntries.observe
  split
  · exact length_insertValue station counter entries
  · omega

theorem length_meetFold (otherEntries schedule acc : List (Key × Value)) :
    (meetFold otherEntries schedule acc).length ≤
      acc.length + schedule.length := by
  induction schedule generalizing acc with
  | nil => simp [meetFold]
  | cons pair rest ih =>
      have stepBound := length_observePure pair.1
        (core.cmp.impls.OrdU64.min pair.2 (getValue pair.1 otherEntries)) acc
      have recBound := ih (meetStep otherEntries acc pair)
      simp only [meetFold, List.foldl_cons, List.length_cons] at recBound ⊢
      simp only [meetStep] at recBound stepBound ⊢
      omega

theorem positive_differenceFold (otherEntries schedule acc : List (Key × Value))
    (hAcc : Positive acc) :
    Positive (differenceFold otherEntries schedule acc) := by
  induction schedule generalizing acc with
  | nil => simpa [differenceFold] using hAcc
  | cons pair rest ih =>
      change Positive
        (differenceFold otherEntries rest (differenceStep otherEntries acc pair))
      apply ih
      unfold differenceStep
      split
      · rename_i leads
        exact positive_insertValue pair.1 pair.2 acc hAcc
          (Nat.lt_of_le_of_lt (Nat.zero_le _) leads)
      · exact hAcc

theorem ordered_differenceFold (otherEntries schedule acc : List (Key × Value))
    (hAcc : Ordered acc) :
    Ordered (differenceFold otherEntries schedule acc) := by
  induction schedule generalizing acc with
  | nil => simpa [differenceFold] using hAcc
  | cons pair rest ih =>
      change Ordered
        (differenceFold otherEntries rest (differenceStep otherEntries acc pair))
      apply ih
      unfold differenceStep
      split
      · exact ordered_insertValue pair.1 pair.2 acc hAcc
      · exact hAcc

theorem length_differenceFold (otherEntries schedule acc : List (Key × Value)) :
    (differenceFold otherEntries schedule acc).length ≤
      acc.length + schedule.length := by
  induction schedule generalizing acc with
  | nil => simp [differenceFold]
  | cons pair rest ih =>
      have stepBound : (differenceStep otherEntries acc pair).length ≤
          acc.length + 1 := by
        unfold differenceStep
        split
        · exact length_insertValue pair.1 pair.2 acc
        · omega
      have recBound := ih (differenceStep otherEntries acc pair)
      simp only [differenceFold, List.foldl_cons, List.length_cons] at recBound ⊢
      omega

/-! ### The generated meet and difference loops denote their pure folds -/

private theorem meet_body_nil
    (other acc : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.VersionVector.meet_loop.body other
        { remaining := [] } acc = ok (.done acc) := by
  simp [minerva.metis.version_vector.lattice.VersionVector.meet_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem meet_body_cons
    (other : minerva.metis.version_vector.VersionVector)
    (station : Key) (counter : Value) (rest : List (Key × Value))
    (acc : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.VersionVector.meet_loop.body other
        { remaining := (station, counter) :: rest } acc =
      ok (.cont (⟨rest⟩,
        ⟨⟨meetStep other.counters.entries acc.counters.entries
          (station, counter)⟩⟩)) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.meet_loop.body
  simp [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  rw [get_eq_pure]
  simp only [bind_tc_ok]
  rw [min_trait_eq]
  simp only [bind_tc_ok]
  rw [observe_eq_pure]
  simp [meetStep]

theorem meet_loop_fold (iter : alloc.collections.btree.map.Iter Key Value)
    (other acc : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.VersionVector.meet_loop iter other acc
      ⦃ result => result.counters.entries =
        meetFold other.counters.entries iter.remaining acc.counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.meet_loop
  let target :=
    meetFold other.counters.entries iter.remaining acc.counters.entries
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter Key Value ×
        minerva.metis.version_vector.VersionVector) =>
      state.1.remaining.length)
    (inv := fun state =>
      meetFold other.counters.entries state.1.remaining
        state.2.counters.entries = target)
    (post := fun result => result.counters.entries = target)
    (body := fun state =>
      minerva.metis.version_vector.lattice.VersionVector.meet_loop.body other
        state.1 state.2)
    (x := (iter, acc))
  · intro state hInv
    rcases state with ⟨nextIter, nextAcc⟩
    rcases nextIter with ⟨schedule⟩
    cases schedule with
    | nil =>
        rw [meet_body_nil]
        simpa [meetFold] using hInv
    | cons pair rest =>
        rcases pair with ⟨station, counter⟩
        rw [meet_body_cons]
        simpa [meetFold] using hInv
  · rfl

/-- The source-linked extraction root runs the generated implementation of
    `VersionVector::meet`; its concrete entries are exactly the pure
    observation fold over the left schedule. -/
theorem meet_fold_exact
    (left right : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => result.counters.entries =
        meetFold right.counters.entries left.counters.entries [] ⦄ := by
  unfold minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
    minerva.metis.version_vector.lattice.VersionVector.meet
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with meet_loop_fold
  assumption

private theorem difference_body_nil
    (other : minerva.metis.version_vector.VersionVector) (counters : Map) :
    minerva.metis.version_vector.lattice.VersionVector.difference_loop.body
        other { remaining := [] } counters = ok (.done counters) := by
  simp [minerva.metis.version_vector.lattice.VersionVector.difference_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem difference_body_cons
    (other : minerva.metis.version_vector.VersionVector)
    (station : Key) (counter : Value) (rest : List (Key × Value))
    (counters : List (Key × Value)) :
    minerva.metis.version_vector.lattice.VersionVector.difference_loop.body
        other { remaining := (station, counter) :: rest }
        { entries := counters } =
      ok (.cont (⟨rest⟩,
        ⟨differenceStep other.counters.entries counters
          (station, counter)⟩)) := by
  unfold minerva.metis.version_vector.lattice.VersionVector.difference_loop.body
  simp [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  rw [get_eq_pure]
  simp only [bind_tc_ok]
  split
  · rename_i leads
    rw [btree_insert_eq]
    simp only [bind_tc_ok]
    have fires : (getValue station other.counters.entries).val < counter.val := by
      scalar_tac
    simp [differenceStep, fires]
  · rename_i behind
    have holds : ¬(getValue station other.counters.entries).val < counter.val := by
      scalar_tac
    simp [differenceStep, holds]

theorem difference_loop_fold
    (iter : alloc.collections.btree.map.Iter Key Value)
    (other : minerva.metis.version_vector.VersionVector) (counters : Map) :
    minerva.metis.version_vector.lattice.VersionVector.difference_loop iter
        other counters
      ⦃ result => result.entries =
        differenceFold other.counters.entries iter.remaining
          counters.entries ⦄ := by
  unfold minerva.metis.version_vector.lattice.VersionVector.difference_loop
  let target :=
    differenceFold other.counters.entries iter.remaining counters.entries
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter Key Value × Map) =>
      state.1.remaining.length)
    (inv := fun state =>
      differenceFold other.counters.entries state.1.remaining
        state.2.entries = target)
    (post := fun result => result.entries = target)
    (body := fun state =>
      minerva.metis.version_vector.lattice.VersionVector.difference_loop.body
        other state.1 state.2)
    (x := (iter, counters))
  · intro state hInv
    rcases state with ⟨nextIter, nextMap⟩
    rcases nextIter with ⟨schedule⟩
    rcases nextMap with ⟨entries⟩
    cases schedule with
    | nil =>
        rw [difference_body_nil]
        simpa [differenceFold] using hInv
    | cons pair rest =>
        rcases pair with ⟨station, counter⟩
        rw [difference_body_cons]
        simpa [differenceFold] using hInv
  · rfl

/-- The source-linked extraction root runs the generated implementation of
    `VersionVector::difference`; its concrete entries are exactly the pure
    lead-retaining fold over the left schedule. -/
theorem difference_fold_exact
    (left right : minerva.metis.version_vector.VersionVector) :
    minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
        left right
      ⦃ result => result.counters.entries =
        differenceFold right.counters.entries left.counters.entries [] ⦄ := by
  unfold minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
    minerva.metis.version_vector.lattice.VersionVector.difference
    alloc.collections.btree.map.BTreeMapKVGlobal.new
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with difference_loop_fold
  assumption

/-- info: 'VersionVector.seek_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.seek_eq_pure

/-- info: 'VersionVector.lookup_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.lookup_eq_pure

/-- info: 'VersionVector.btree_insert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.btree_insert_eq

/-- info: 'VersionVector.min_trait_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms VersionVector.min_trait_eq

/-- info: 'VersionVector.length_insertValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.length_insertValue

/-- info: 'VersionVector.length_observePure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.length_observePure

/-- info: 'VersionVector.length_meetFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.length_meetFold

/-- info: 'VersionVector.positive_differenceFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.positive_differenceFold

/-- info: 'VersionVector.ordered_differenceFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.ordered_differenceFold

/-- info: 'VersionVector.length_differenceFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.length_differenceFold

/-- info: 'VersionVector.meet_loop_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.meet_loop_fold

/-- info: 'VersionVector.difference_loop_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.difference_loop_fold

/-- info: 'VersionVector.merge_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.merge_fold

/-- info: 'VersionVector.merge_loop_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.merge_loop_fold

/-- info: 'VersionVector.merge_pointwise_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.merge_pointwise_max

/-- info: 'VersionVector.merge_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.merge_positive

/-- info: 'VersionVector.merge_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.merge_ordered

/-- info: 'VersionVector.merge_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.merge_refines

/-- info: 'VersionVector.get_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.get_eq_pure

/-- info: 'VersionVector.observe_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.observe_eq_pure

/-- info: 'VersionVector.meet_fold_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.meet_fold_exact

/-- info: 'VersionVector.difference_fold_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.difference_fold_exact

end VersionVector
