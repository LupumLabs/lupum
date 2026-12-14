/- Canonical materialization by the generated flat-to-map fold. -/
import HaveSetAdapter.Proofs
import Pure.CanonicalWire
import Station.Normalize
import ListChain

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

namespace HaveSetAdapter

private abbrev Counter := Std.U64
private abbrev SetModel :=
  alloc.collections.btree.set.BTreeSet Counter Global

private def encodedHeaders (frame : pure.CanonicalFrame) :
    List (Std.U32 × Std.U64) :=
  frame.rows.map fun row => (row.station, row.floorWord)

private def encodedRowsRuns (rows : List pure.CanonicalStationRow) :
    List pure.FlatRun :=
  rows.flatMap pure.CanonicalStationRow.wireRuns

private def encodedRuns (frame : pure.CanonicalFrame) : List pure.FlatRun :=
  encodedRowsRuns frame.rows

private theorem encodedHeaders_erasure (frame : pure.CanonicalFrame) :
    pure.flatStationValues (encodedHeaders frame) = frame.headers := by
  simp [encodedHeaders, pure.flatStationValues, pure.CanonicalFrame.headers]

private theorem encodedRuns_erasure (frame : pure.CanonicalFrame) :
    pure.flatRunValues (encodedRuns frame) = frame.flatRuns := by
  unfold encodedRuns pure.flatRunValues pure.CanonicalFrame.flatRuns
  induction frame.rows with
  | nil => rfl
  | cons row rest ih =>
      unfold encodedRowsRuns at ih ⊢
      simp [pure.CanonicalStationRow.wireRuns, ih]

private theorem decoded_lists_exact {decoded : pure.PureDecoded}
    {frame : pure.CanonicalFrame}
    (stations : pure.flatStationValues decoded.stations.val = frame.headers)
    (runs : pure.flatRunValues decoded.runs.val = frame.flatRuns) :
    decoded.stations.val = encodedHeaders frame ∧
      decoded.runs.val = encodedRuns frame :=
  ⟨pure.flatStationValues_injective
      (stations.trans (encodedHeaders_erasure frame).symm),
    pure.flatRunValues_injective
      (runs.trans (encodedRuns_erasure frame).symm)⟩

private theorem seek_after_eq (station : Std.U32)
    (entries : List (Std.U32 × Station.State))
    (before : ∀ entry ∈ entries, entry.1.val < station.val) :
    VersionVector.CollectionModel.seek core.cmp.OrdU32 station entries =
      ok (entries, none, []) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, state⟩
      have keyBefore : key.val < station.val :=
        before (key, state) (by simp)
      have restBefore : ∀ member ∈ rest,
          member.1.val < station.val := by
        intro member memberInRest
        exact before member (by simp [memberInRest])
      simp [VersionVector.CollectionModel.seek, core.cmp.OrdU32,
        core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt.mpr keyBefore,
        ih restBefore]

private theorem map_insert_after_eq
    (entries : List (Std.U32 × Station.State))
    (station : Std.U32) (state : Station.State)
    (before : ∀ entry ∈ entries, entry.1.val < station.val) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU32
        ({ entries } : alloc.collections.btree.map.BTreeMap
          Std.U32 Station.State Global) station state =
      ok (none,
        ({ entries := entries ++ [(station, state)] } :
          alloc.collections.btree.map.BTreeMap
            Std.U32 Station.State Global)) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_after_eq station entries before]
  simp

/-- Counters not yet visited by an inclusive range iterator. -/
private def remainingRange
    (iter : core.ops.range.RangeInclusive Counter) : Finset Nat :=
  if iter.exhausted || decide (iter.«end».val < iter.start.val) then ∅
  else Finset.Icc iter.start.val iter.«end».val

private def rangeMeasure
    (iter : core.ops.range.RangeInclusive Counter) : Nat :=
  if iter.exhausted || decide (iter.«end».val < iter.start.val) then 0
  else iter.«end».val + 1 - iter.start.val

private theorem range_body_spec
    (iter : core.ops.range.RangeInclusive Counter) (above : SetModel)
    (ordered : Station.Ordered above.entries) :
    metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0_loop0.body
        iter above
      ⦃ flow =>
        match flow with
        | .done result =>
            Station.Ordered result.entries ∧
              Station.exceptionDots result.entries =
                Station.exceptionDots above.entries ∪ remainingRange iter
        | .cont (next, result) =>
            Station.Ordered result.entries ∧
              Station.exceptionDots result.entries ∪ remainingRange next =
                Station.exceptionDots above.entries ∪ remainingRange iter ∧
              rangeMeasure next < rangeMeasure iter ⦄ := by
  unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0_loop0.body
  step as ⟨nextOption, next, next_post⟩
  by_cases empty : iter.exhausted = true ∨ iter.«end».val < iter.start.val
  · simp only [empty, ↓reduceIte] at next_post
    have optionNone := next_post.1
    have nextEq := next_post.2
    subst next
    rw [optionNone]
    simp [remainingRange, empty, ordered]
  · simp only [empty, ↓reduceIte] at next_post
    have iterLive : iter.exhausted = false := by
      apply Bool.eq_false_of_not_eq_true
      exact fun exhausted => empty (Or.inl exhausted)
    have iterNotPast : ¬iter.«end».val < iter.start.val :=
      fun past => empty (Or.inr past)
    by_cases beforeEnd : iter.start.val < iter.«end».val
    · simp only [beforeEnd, ↓reduceIte] at next_post
      have endNotLeStart : ¬iter.«end».val ≤ iter.start.val :=
        Nat.not_le_of_lt beforeEnd
      have optionSome := next_post.1
      have nextValue := next_post.2.1
      have nextEnd := next_post.2.2.1
      have nextLive := next_post.2.2.2
      simp only [optionSome]
      rw [Station.insert_eq_insertCounter]
      simp only [bind_tc_ok]
      rcases inserted : Station.insertCounter iter.start above.entries with
        ⟨didInsert, entries⟩
      have resultOrdered : Station.Ordered entries := by
        simpa [inserted] using
          Station.ordered_insertCounter iter.start above.entries ordered
      have resultDots : Station.exceptionDots entries =
          insert iter.start.val (Station.exceptionDots above.entries) := by
        simpa [inserted] using
          Station.exceptionDots_insertCounter iter.start above.entries
      refine ⟨resultOrdered, ?_, ?_⟩
      · rw [resultDots]
        ext dot
        simp [remainingRange, iterLive, nextLive, nextEnd, nextValue,
          iterNotPast, endNotLeStart]
        constructor
        · rintro (rfl | old | interval)
          · exact Or.inr ⟨Nat.le_refl _, Nat.le_of_lt beforeEnd⟩
          · exact Or.inl old
          · exact Or.inr ⟨Nat.le_of_lt interval.1, interval.2⟩
        · rintro (old | interval)
          · exact Or.inr (Or.inl old)
          · by_cases atStart : dot = iter.start.val
            · exact Or.inl atStart
            · exact Or.inr (Or.inr ⟨by omega, interval.2⟩)
      ·
        simp [rangeMeasure, iterLive, nextLive, nextEnd, nextValue,
          iterNotPast, endNotLeStart]
        omega
    · simp only [beforeEnd, ↓reduceIte] at next_post
      have optionSome := next_post.1
      have nextStart := next_post.2.1
      have nextEnd := next_post.2.2.1
      have nextExhausted := next_post.2.2.2
      simp only [optionSome]
      rw [Station.insert_eq_insertCounter]
      simp only [bind_tc_ok]
      rcases inserted : Station.insertCounter iter.start above.entries with
        ⟨didInsert, entries⟩
      have resultOrdered : Station.Ordered entries := by
        simpa [inserted] using
          Station.ordered_insertCounter iter.start above.entries ordered
      have resultDots : Station.exceptionDots entries =
          insert iter.start.val (Station.exceptionDots above.entries) := by
        simpa [inserted] using
          Station.exceptionDots_insertCounter iter.start above.entries
      refine ⟨resultOrdered, ?_, ?_⟩
      · rw [resultDots]
        have same : iter.start.val = iter.«end».val := by omega
        simp [remainingRange, iterLive, nextStart, nextEnd, nextExhausted,
          same, Finset.union_comm]
      · have same : iter.start.val = iter.«end».val := by omega
        simp [rangeMeasure, iterLive, nextStart, nextEnd, nextExhausted,
          same]

/-- The generated inclusive-range loop terminates and inserts exactly its
    remaining counters. -/
private theorem range_loop_spec
    (iter : core.ops.range.RangeInclusive Counter) (above : SetModel)
    (ordered : Station.Ordered above.entries) :
    metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0_loop0
        iter above
      ⦃ result =>
        Station.Ordered result.entries ∧
          Station.exceptionDots result.entries =
            Station.exceptionDots above.entries ∪ remainingRange iter ⦄ := by
  unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0_loop0
  let target := Station.exceptionDots above.entries ∪ remainingRange iter
  apply loop.spec_decr_nat
    (measure := fun state => rangeMeasure state.1)
    (inv := fun state =>
      Station.Ordered state.2.entries ∧
        Station.exceptionDots state.2.entries ∪ remainingRange state.1 =
          target)
    (post := fun result =>
      Station.Ordered result.entries ∧
        Station.exceptionDots result.entries = target)
    (body := fun state =>
      metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0_loop0.body
        state.1 state.2)
    (x := (iter, above))
  · rintro ⟨current, result⟩ ⟨resultOrdered, invariant⟩
    step with (range_body_spec current result resultOrdered) as
      ⟨flow, flow_post⟩
    cases flow with
    | done final =>
        exact ⟨flow_post.1, flow_post.2.trans invariant⟩
    | cont next =>
        exact ⟨flow_post.1, flow_post.2.1.trans invariant,
          flow_post.2.2⟩
  · exact ⟨ordered, rfl⟩

/-- Exceptional dots in the contiguous head block for one station. -/
private def stationDots (station : Std.U32) : List pure.FlatRun → Finset Nat
  | [] => ∅
  | run :: rest =>
      if run.1 = station then
        Finset.Icc run.2.1.val (run.2.1.val + (run.2.2.val - 1)) ∪
          stationDots station rest
      else ∅

private theorem stationDots_wireRuns_append
    (row : pure.CanonicalStationRow) (suffix : List pure.FlatRun) :
    stationDots row.station (row.wireRuns ++ suffix) =
      MinervaExtract.CanonicalRows.Row.exceptionDots row.row.runs ∪
        stationDots row.station suffix := by
  unfold pure.CanonicalStationRow.wireRuns
  induction row.row.runs with
  | nil => simp [MinervaExtract.CanonicalRows.Row.exceptionDots]
  | cons run rest ih =>
      simp only [List.map_cons, List.cons_append, stationDots, if_pos,
        MinervaExtract.CanonicalRows.Row.exceptionDots]
      have interval :
          Finset.Icc (pure.CanonicalStationRow.runStartWord run).val
              ((pure.CanonicalStationRow.runStartWord run).val +
                ((pure.CanonicalStationRow.runLengthWord run).val - 1)) =
            run.val.dots := by
        unfold MinervaExtract.CanonicalRows.ClosedRun.dots
        rw [pure.CanonicalStationRow.runStartWord_val,
          pure.CanonicalStationRow.runLengthWord_val]
        cases run with
        | mk value valid =>
            rcases value with ⟨lo, hi⟩
            simp only [MinervaExtract.CanonicalRows.Run.toWire]
            simp only [MinervaExtract.CanonicalRows.ClosedRun.Valid] at valid
            congr
            omega
      rw [interval, ih, Finset.union_assoc]

private theorem stationDots_empty_of_different
    (station : Std.U32) (runs : List pure.FlatRun)
    (different : ∀ run ∈ runs, run.1 ≠ station) :
    stationDots station runs = ∅ := by
  cases runs with
  | nil => rfl
  | cons run rest =>
      simp [stationDots, different run (by simp)]

private theorem encodedRowsRuns_different (station : Std.U32)
    (rows : List pure.CanonicalStationRow)
    (different : ∀ row ∈ rows, row.station ≠ station) :
    ∀ run ∈ encodedRowsRuns rows, run.1 ≠ station := by
  intro run member
  unfold encodedRowsRuns at member
  rw [List.mem_flatMap] at member
  obtain ⟨row, rowMember, runMember⟩ := member
  have valid := row.wireRuns_canonical.1 run runMember
  intro same
  exact different row rowMember (valid.1.symm.trans same)

private def StationPrefixValid (station : Std.U32)
    (runs : List pure.FlatRun) : Prop :=
  ∀ run ∈ runs.take (pure.stationRunLength station runs),
    run.ValidFor station

private theorem stationPrefixValid_wireRuns
    (row : pure.CanonicalStationRow) (suffix : List pure.FlatRun)
    (suffixDifferent : ∀ run ∈ suffix, run.1 ≠ row.station) :
    StationPrefixValid row.station (row.wireRuns ++ suffix) := by
  intro run member
  have suffixZero := pure.stationRunLength_zero_of_all_different
    row.station suffix suffixDifferent
  have sameStation : ∀ flat ∈ row.wireRuns,
      flat.1 = row.station :=
    fun flat flatMember => (row.wireRuns_canonical.1 flat flatMember).1
  rw [pure.stationRunLength_append_of_all_same row.station row.wireRuns
    suffix sameStation, suffixZero, Nat.add_zero, List.take_left] at member
  exact row.wireRuns_canonical.1 run member

private theorem stationPrefixValid_tail {station : Std.U32}
    {run : pure.FlatRun} {rest : List pure.FlatRun}
    (same : run.1 = station)
    (valid : StationPrefixValid station (run :: rest)) :
    run.ValidFor station ∧ StationPrefixValid station rest := by
  constructor
  · exact valid run (by simp [pure.stationRunLength, same])
  · intro member memberInPrefix
    exact valid member (by
      simpa [pure.stationRunLength, same] using
        List.mem_cons_of_mem run memberInPrefix)

private theorem saturatingPredecessor_val (value : Std.U64)
    (positive : 1 ≤ value.val) :
    (core.num.U64.saturating_sub value 1#u64).val = value.val - 1 := by
  change (BitVec.ofNat 64 (max 0 (value.val - 1))).toNat = value.val - 1
  rw [show max 0 (value.val - 1) = value.val - 1 by omega]
  rw [BitVec.toNat_ofNat]
  have bound := value.hBounds
  simp only [UScalarTy.numBits] at bound ⊢
  omega

private theorem station_loop_spec
    (runs : alloc.vec.Vec pure.FlatRun) (cursor : Std.Usize)
    (station : Std.U32) (above : SetModel)
    (within : cursor.val ≤ runs.val.length)
    (ordered : Station.Ordered above.entries)
    (valid : StationPrefixValid station (runs.val.drop cursor.val)) :
    metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0
        runs cursor station above
      ⦃ result =>
        result.1.val = cursor.val +
            pure.stationRunLength station (runs.val.drop cursor.val) ∧
          Station.Ordered result.2.entries ∧
          Station.exceptionDots result.2.entries =
            Station.exceptionDots above.entries ∪
              stationDots station (runs.val.drop cursor.val) ⦄ := by
  unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0
  let targetCursor := cursor.val +
    pure.stationRunLength station (runs.val.drop cursor.val)
  let targetDots := Station.exceptionDots above.entries ∪
    stationDots station (runs.val.drop cursor.val)
  apply loop.spec_decr_nat
    (measure := fun state : Std.Usize × SetModel =>
      runs.val.length - state.1.val)
    (inv := fun state =>
      state.1.val ≤ runs.val.length ∧
        Station.Ordered state.2.entries ∧
        StationPrefixValid station (runs.val.drop state.1.val) ∧
        state.1.val +
            pure.stationRunLength station (runs.val.drop state.1.val) =
          targetCursor ∧
        Station.exceptionDots state.2.entries ∪
            stationDots station (runs.val.drop state.1.val) = targetDots)
    (post := fun result =>
      result.1.val = targetCursor ∧
        Station.Ordered result.2.entries ∧
        Station.exceptionDots result.2.entries = targetDots)
    (body := fun state =>
      metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0.body
        runs station state.1 state.2)
    (x := (cursor, above))
  · rintro ⟨nextRun, current⟩
      ⟨currentWithin, currentOrdered, currentValid, cursorInvariant,
        dotsInvariant⟩
    simp only at currentWithin currentOrdered currentValid cursorInvariant dotsInvariant ⊢
    unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0_loop0.body
    simp only [alloc.vec.Vec.deref, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_tc_ok]
    by_cases hasRun : nextRun.val < runs.val.length
    · rw [List.getElem?_eq_getElem hasRun]
      rcases runEq : runs.val[nextRun.val] with ⟨runStation, start, len⟩
      by_cases sameValue : runStation.val = station.val
      · have same : runStation = station := UScalar.eq_of_val_eq sameValue
        have dropped : runs.val.drop nextRun.val =
            (runStation, start, len) :: runs.val.drop (nextRun.val + 1) := by
          rw [List.drop_eq_getElem_cons hasRun, runEq]
        have localValid := stationPrefixValid_tail same (by
          simpa [dropped] using currentValid)
        have runValid := localValid.1.2
        simp only [pure.wireRun,
          MinervaExtract.CanonicalRows.WireRun.Valid] at runValid
        let offset : Std.U64 := core.num.U64.saturating_sub len 1#u64
        have predecessorValue :
            (core.num.U64.saturating_sub len 1#u64).val = len.val - 1 :=
          saturatingPredecessor_val len runValid.2.1
        have offsetValue : offset.val = len.val - 1 := predecessorValue
        have offsetBound : offset.val ≤ Std.U64.max - start.val := by
          simpa [offsetValue] using runValid.2.2.2
        have sumWithin : start.val + offset.val ≤ Std.U64.max := by
          simpa [Nat.add_comm] using
            Nat.add_le_of_le_sub runValid.2.2.1 offsetBound
        let last : Std.U64 := UScalar.ofNatCore (start.val + offset.val) (by
          simp only [U64.max_eq] at sumWithin
          simp only [UScalarTy.numBits]
          omega)
        have lastValue : last.val = start.val + (len.val - 1) := by
          simp [last, offsetValue]
        have checked : start.checked_add offset = some last := by
          have spec := core.num.checked_add_UScalar_bv_spec start offset
          cases equation : start.checked_add offset with
          | none =>
              change core.num.checked_add_UScalar start offset = none at equation
              rw [equation] at spec
              simp only at spec
              simp only [UScalar.max_UScalarTy_U64_eq, U64.max_eq] at spec
              simp only [U64.max_eq] at sumWithin
              exfalso
              omega
          | some result =>
              change core.num.checked_add_UScalar start offset = some result at equation
              rw [equation] at spec
              simp only at spec
              congr 1
              apply UScalar.eq_of_val_eq
              exact spec.2.1.trans (by simp [last])
        simp [same, offset, checked, lift,
          core.ops.range.RangeInclusive.new]
        step with (range_loop_spec
          { start := start, «end» := last, exhausted := false } current
          currentOrdered) as ⟨nextAbove, nextOrdered, nextDots⟩
        step as ⟨following, following_post⟩
        have followingValue : following.val = nextRun.val + 1 := by
          simpa using following_post
        refine ⟨?_, nextOrdered, ?_, ?_, ?_, ?_⟩
        · scalar_tac
        · simpa [followingValue, dropped] using localValid.2
        · have runLengthStep :
              pure.stationRunLength station (runs.val.drop nextRun.val) =
                1 + pure.stationRunLength station
                  (runs.val.drop (nextRun.val + 1)) := by
            simp [dropped, pure.stationRunLength, same]
          rw [followingValue]
          rw [runLengthStep] at cursorInvariant
          omega
        · rw [nextDots, ← dotsInvariant]
          simp [remainingRange, stationDots, dropped, same, followingValue,
            predecessorValue, Finset.union_assoc]
        · scalar_tac
      · have different : runStation ≠ station := by
          intro equal
          exact sameValue (congrArg UScalar.val equal)
        have stopped :
            pure.stationRunLength station (runs.val.drop nextRun.val) = 0 := by
          rw [List.drop_eq_getElem_cons hasRun, runEq]
          simp [pure.stationRunLength, different]
        have noDots : stationDots station (runs.val.drop nextRun.val) = ∅ := by
          rw [List.drop_eq_getElem_cons hasRun, runEq]
          simp [stationDots, different]
        simp [sameValue]
        have cursorDone : nextRun.val = targetCursor := by
          dsimp [targetCursor]
          omega
        exact ⟨cursorDone, currentOrdered,
          by simpa [noDots] using dotsInvariant⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hasRun)]
      simp only
      have atEnd : nextRun.val = runs.val.length := by omega
      have stopped :
          pure.stationRunLength station (runs.val.drop nextRun.val) = 0 := by
        simp [atEnd, pure.stationRunLength]
      have noDots : stationDots station (runs.val.drop nextRun.val) = ∅ := by
        simp [atEnd, stationDots]
      have cursorDone : nextRun.val = targetCursor := by
        dsimp [targetCursor]
        omega
      exact ⟨cursorDone, currentOrdered,
        by simpa [noDots] using dotsInvariant⟩
  · dsimp [targetCursor, targetDots]
    exact ⟨within, ordered, valid, rfl, rfl⟩

private theorem materializedStation_refines
    (row : pure.CanonicalStationRow) (above : SetModel)
    (ordered : Station.Ordered above.entries)
    (exceptions : Station.exceptionDots above.entries =
      MinervaExtract.CanonicalRows.Row.exceptionDots row.row.runs) :
    Station.RefinesRow
      ({ floor := row.floorWord, above } : Station.State) row.row := by
  refine ⟨⟨?_, ordered⟩, row.canonical, ?_⟩
  · intro counter member
    have exceptional : counter.val ∈
        MinervaExtract.CanonicalRows.Row.exceptionDots row.row.runs := by
      rw [← exceptions]
      simp only [Station.exceptionDots,
        Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map]
      exact ⟨counter, member, rfl⟩
    rw [MinervaExtract.CanonicalRows.Row.mem_exceptionDots] at exceptional
    obtain ⟨run, runMember, lower, _upper⟩ := exceptional
    have aboveFloor :=
      MinervaExtract.CanonicalRows.Row.run_lo_above_floor
        row.canonical runMember
    simp only [pure.CanonicalStationRow.floorWord_val]
    omega
  · unfold Station.denote MinervaExtract.CanonicalRows.Row.dots
    rw [pure.CanonicalStationRow.floorWord_val, exceptions]
    apply Finset.ext
    intro value
    simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat,
      Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_union, Finset.mem_Icc]

/-- Positional correspondence between generated map rows and typed frame rows. -/
private def MaterializesRows :
    List (Std.U32 × Station.State) →
      List pure.CanonicalStationRow → Prop
  | [], [] => True
  | (station, state) :: entries, row :: rows =>
      station = row.station ∧ Station.RefinesRow state row.row ∧
        MaterializesRows entries rows
  | _, _ => False

private theorem materializesRows_keys {entries rows}
    (materialized : MaterializesRows entries rows) :
    entries.map (fun entry => entry.1.val) =
      rows.map (fun row => row.station.val) := by
  induction entries generalizing rows with
  | nil => cases rows <;> simp_all [MaterializesRows]
  | cons entry entries ih =>
      cases rows with
      | nil => simp [MaterializesRows] at materialized
      | cons row rows =>
          rcases entry with ⟨station, state⟩
          simp only [MaterializesRows] at materialized
          simp [materialized.1, ih materialized.2.2]

private theorem materializesRows_entry {entries rows}
    (materialized : MaterializesRows entries rows)
    {entry : Std.U32 × Station.State} (member : entry ∈ entries) :
    ∃ row ∈ rows,
      entry.1 = row.station ∧ Station.RefinesRow entry.2 row.row := by
  induction entries generalizing rows with
  | nil => simp at member
  | cons head rest ih =>
      cases rows with
      | nil => simp [MaterializesRows] at materialized
      | cons row rows =>
          rcases head with ⟨station, state⟩
          simp only [MaterializesRows] at materialized
          simp only [List.mem_cons] at member
          rcases member with headEq | member
          · refine ⟨row, by simp, ?_, ?_⟩
            · simpa [headEq] using materialized.1
            · simpa [headEq] using materialized.2.1
          · obtain ⟨found, foundMember, stationEq, refines⟩ :=
              ih materialized.2.2 member
            exact ⟨found, by simp [foundMember], stationEq, refines⟩

private theorem materializesRows_row {entries rows}
    (materialized : MaterializesRows entries rows)
    {row : pure.CanonicalStationRow} (member : row ∈ rows) :
    ∃ entry ∈ entries,
      entry.1 = row.station ∧ Station.RefinesRow entry.2 row.row := by
  induction rows generalizing entries with
  | nil => simp at member
  | cons head rest ih =>
      cases entries with
      | nil => simp [MaterializesRows] at materialized
      | cons entry entries =>
          rcases entry with ⟨station, state⟩
          simp only [MaterializesRows] at materialized
          simp only [List.mem_cons] at member
          rcases member with headEq | member
          · refine ⟨(station, state), by simp, ?_, ?_⟩
            · simpa [headEq] using materialized.1
            · simpa [headEq] using materialized.2.1
          · obtain ⟨found, foundMember, stationEq, refines⟩ :=
              ih materialized.2.2 member
            exact ⟨found, by simp [foundMember], stationEq, refines⟩

private theorem materializesRows_append {entries rows}
    (materialized : MaterializesRows entries rows)
    (row : pure.CanonicalStationRow) (state : Station.State)
    (refines : Station.RefinesRow state row.row) :
    MaterializesRows (entries ++ [(row.station, state)]) (rows ++ [row]) := by
  induction entries generalizing rows with
  | nil =>
      cases rows with
      | nil => simpa [MaterializesRows] using refines
      | cons row rows => simp [MaterializesRows] at materialized
  | cons entry entries ih =>
      cases rows with
      | nil => simp [MaterializesRows] at materialized
      | cons current rows =>
          rcases entry with ⟨station, currentState⟩
          simp only [MaterializesRows] at materialized ⊢
          exact ⟨materialized.1, materialized.2.1,
            ih materialized.2.2⟩

private theorem materializesRows_refines
    (frame : pure.CanonicalFrame) (entries : List (Std.U32 × Station.State))
    (materialized : MaterializesRows entries frame.rows) :
    Station.RefinesFrame
      ({ stations := { entries } } : HaveSetAdapter.WholeState) frame := by
  constructor
  · constructor
    · unfold Station.RowsOrdered
      rw [materializesRows_keys materialized]
      exact (MinervaExtract.ListChain.pairwise frame.ordered).map _
        (fun _left _right separated => separated)
    · intro entry member
      obtain ⟨row, rowMember, _stationEq, refines⟩ :=
        materializesRows_entry materialized member
      exact ⟨refines.1,
        (pure.CanonicalStationRow.dots_nonempty row
          (frame.inhabited row rowMember)).mono (by
          intro dot dotMember
          rwa [refines.2.2])⟩
  · unfold Station.RepresentsFrame
    apply pure.FrameSupport.ext
    ext tagged
    rw [Station.denoteWhole_rows, pure.FrameSupport.ofFrame_dots,
      Station.mem_denoteRows_iff]
    rcases tagged with ⟨taggedStation, dot⟩
    rw [pure.CanonicalFrame.mem_taggedDots_iff]
    constructor
    · rintro ⟨station, state, entryMember, stationEq, dotMember⟩
      obtain ⟨row, rowMember, keyEq, refines⟩ :=
        materializesRows_entry materialized entryMember
      exact ⟨row, rowMember, stationEq.trans (congrArg UScalar.val keyEq),
        by rwa [← refines.2.2]⟩
    · rintro ⟨row, rowMember, stationEq, dotMember⟩
      obtain ⟨entry, entryMember, keyEq, refines⟩ :=
        materializesRows_row materialized rowMember
      exact ⟨entry.1, entry.2, entryMember,
        stationEq.trans (congrArg UScalar.val keyEq).symm,
        by rwa [refines.2.2]⟩

private theorem materialize_loop_spec (frame : pure.CanonicalFrame)
    (stationValues : alloc.vec.Vec (Std.U32 × Std.U64))
    (runValues : alloc.vec.Vec pure.FlatRun)
    (stationsExact : stationValues.val = encodedHeaders frame)
    (runsExact : runValues.val = encodedRuns frame) :
    WP.spec (metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0
        { slice := alloc.vec.Vec.deref stationValues, i := 0 }
        runValues
        ({ entries := [] }) 0#usize)
      (fun output => MaterializesRows output.entries frame.rows) := by
  unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0
  apply loop.spec_decr_nat
    (measure := fun state :
        core.slice.iter.Iter (Std.U32 × Std.U64) ×
          alloc.collections.btree.map.BTreeMap Std.U32 Station.State Global ×
          Std.Usize =>
      frame.rows.length - state.1.i)
    (inv := fun state =>
      ∃ processed remaining,
        frame.rows = processed ++ remaining ∧
          state.1.slice.val = encodedHeaders frame ∧
          state.1.i = processed.length ∧
          state.2.2.val = (encodedRowsRuns processed).length ∧
          MaterializesRows state.2.1.entries processed)
    (post := fun output => MaterializesRows output.entries frame.rows)
    (body := fun state =>
      metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0.body
        runValues
        state.1 state.2.1 state.2.2)
    (x :=
      ({ slice := alloc.vec.Vec.deref stationValues, i := 0 },
        ({ entries := [] }), 0#usize))
  · rintro ⟨iter, stations, cursor⟩
      ⟨processed, remaining, frameSplit, sliceExact, indexExact,
        cursorExact, materialized⟩
    simp only at sliceExact indexExact cursorExact materialized ⊢
    cases remaining with
    | nil =>
        have processedExact : processed = frame.rows := by
          simpa using frameSplit.symm
        unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0.body
          core.slice.iter.IteratorSliceIter.next
        have atEnd : iter.i = iter.slice.val.length := by
          rw [indexExact, sliceExact, encodedHeaders, List.length_map,
            processedExact]
        simp [atEnd]
        simpa [processedExact] using materialized
    | cons row rest =>
        have rowsExact : frame.rows = processed ++ row :: rest := frameSplit
        have hasHeader : iter.i < iter.slice.val.length := by
          rw [indexExact, sliceExact, encodedHeaders, List.length_map,
            rowsExact, List.length_append, List.length_cons]
          omega
        have headerAt : iter.slice.val[iter.i] =
            (row.station, row.floorWord) := by
          have optionAt : iter.slice.val[iter.i]? =
              some (row.station, row.floorWord) := by
            rw [sliceExact, encodedHeaders, indexExact, rowsExact,
              List.map_append]
            simp
          rw [List.getElem?_eq_getElem hasHeader] at optionAt
          exact Option.some.inj optionAt
        have runsSplit : encodedRuns frame =
            encodedRowsRuns processed ++
              (row.wireRuns ++ encodedRowsRuns rest) := by
          rw [encodedRuns, rowsExact]
          simp [encodedRowsRuns]
        have cursorWithin : cursor.val ≤ runValues.val.length := by
          rw [runsExact, cursorExact, runsSplit, List.length_append]
          omega
        have runSuffix :
            runValues.val.drop cursor.val =
              row.wireRuns ++ encodedRowsRuns rest := by
          rw [runsExact, cursorExact, runsSplit, List.drop_left]
        have pairwise : (processed ++ row :: rest).Pairwise
            pure.StationSeparated := by
          rw [← rowsExact]
          exact MinervaExtract.ListChain.pairwise frame.ordered
        have orderedParts := List.pairwise_append.mp pairwise
        have rowBeforeRest : ∀ later ∈ rest,
            pure.StationSeparated row later := by
          have tailPairwise := orderedParts.2.1
          simp only [List.pairwise_cons] at tailPairwise
          exact tailPairwise.1
        have laterDifferent : ∀ later ∈ rest,
            later.station ≠ row.station := by
          intro later member equal
          have separated := rowBeforeRest later member
          unfold pure.StationSeparated at separated
          rw [equal] at separated
          omega
        have suffixDifferent : ∀ run ∈ encodedRowsRuns rest,
            run.1 ≠ row.station :=
          encodedRowsRuns_different row.station rest laterDifferent
        have prefixValid : StationPrefixValid row.station
            (runValues.val.drop cursor.val) := by
          rw [runSuffix]
          exact stationPrefixValid_wireRuns row _ suffixDifferent
        have before : ∀ entry ∈ stations.entries,
            entry.1.val < row.station.val := by
          intro entry entryMember
          obtain ⟨prior, priorMember, keyEq, _refines⟩ :=
            materializesRows_entry materialized entryMember
          have priorBefore := orderedParts.2.2 prior priorMember row (by simp)
          unfold pure.StationSeparated at priorBefore
          rwa [keyEq]
        unfold metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0.body
          core.slice.iter.IteratorSliceIter.next
        split
        · rename_i hasHeader'
          simp only [bind_tc_ok]
          rcases headerEq : iter.slice[iter.i] with ⟨station, floor⟩
          have headerEq' : iter.slice.val[iter.i] = (station, floor) :=
            (Slice.getElem_Nat_eq iter.slice iter.i hasHeader').symm.trans
              headerEq
          have valuesExact : station = row.station ∧
              floor = row.floorWord := by
            simpa only [Prod.mk.injEq] using headerEq'.symm.trans headerAt
          rcases valuesExact with ⟨rfl, rfl⟩
          simp only [alloc.collections.btree.set.BTreeSetTGlobal.new,
            bind_tc_ok]
          step with (station_loop_spec
            runValues cursor row.station ({ entries := [] }) cursorWithin
            (by simp [Station.Ordered]) prefixValid) as
            ⟨nextCursor, nextAbove, nextCursorExact, nextOrdered,
              nextExceptions⟩
          have suffixZero := pure.stationRunLength_zero_of_all_different
            row.station (encodedRowsRuns rest) suffixDifferent
          have sameStation : ∀ flat ∈ row.wireRuns,
              flat.1 = row.station :=
            fun flat flatMember =>
              (row.wireRuns_canonical.1 flat flatMember).1
          have blockCount :
              pure.stationRunLength row.station
                  (runValues.val.drop cursor.val) =
                row.wireRuns.length := by
            rw [runSuffix,
              pure.stationRunLength_append_of_all_same row.station
                row.wireRuns (encodedRowsRuns rest) sameStation,
              suffixZero, Nat.add_zero]
          have nextCursorValue : nextCursor.val =
              cursor.val + row.wireRuns.length := by
            rw [nextCursorExact, blockCount]
          have suffixDots := stationDots_empty_of_different row.station
            (encodedRowsRuns rest) suffixDifferent
          have rowExceptions : Station.exceptionDots nextAbove.entries =
              MinervaExtract.CanonicalRows.Row.exceptionDots row.row.runs := by
            rw [nextExceptions, runSuffix,
              stationDots_wireRuns_append, suffixDots]
            simp [Station.exceptionDots, Minerva.Order.FiniteSupportConstructors.ofNatList_nil]
          let state : Station.State :=
            { floor := row.floorWord, above := nextAbove }
          have rowRefines : Station.RefinesRow state row.row :=
            materializedStation_refines row nextAbove nextOrdered rowExceptions
          rw [map_insert_after_eq stations.entries row.station state before]
          simp only [bind_tc_ok]
          constructor
          · refine ⟨processed ++ [row], rest, ?_, sliceExact, ?_, ?_, ?_⟩
            · simpa [List.append_assoc] using rowsExact
            · simp [indexExact]
            · rw [nextCursorValue, cursorExact]
              simp [encodedRowsRuns]
            · exact materializesRows_append materialized row state rowRefines
          · change frame.rows.length - (iter.i + 1) <
              frame.rows.length - iter.i
            rw [indexExact]
            rw [rowsExact, List.length_append, List.length_cons]
            omega
        · rename_i atEnd
          exact (atEnd hasHeader).elim
  · exact ⟨[], frame.rows, rfl, by
      simpa [alloc.vec.Vec.deref] using stationsExact, rfl, rfl, trivial⟩

/-- The generated materializer constructs a map refining the supplied frame. -/
theorem materialize_refinesFrame (frame : pure.CanonicalFrame)
    (stationValues : alloc.vec.Vec (Std.U32 × Std.U64))
    (runValues : alloc.vec.Vec pure.FlatRun)
    (stations : pure.flatStationValues stationValues.val = frame.headers)
    (runs : pure.flatRunValues runValues.val = frame.flatRuns) :
    metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0
        { slice := alloc.vec.Vec.deref stationValues, i := 0 }
        runValues ({ entries := [] }) 0#usize
      ⦃ output =>
        Station.RefinesFrame
          ({ stations := output } : HaveSetAdapter.WholeState) frame ⦄ := by
  let decoded : pure.PureDecoded :=
    { stations := stationValues, runs := runValues, consumed := 0#usize }
  have exact := decoded_lists_exact (decoded := decoded) stations runs
  have stationsExact : stationValues.val = encodedHeaders frame := by
    simpa [decoded] using exact.1
  have runsExact : runValues.val = encodedRuns frame := by
    simpa [decoded] using exact.2
  apply WP.spec_mono (materialize_loop_spec frame stationValues runValues
    stationsExact runsExact)
  intro output materialized
  exact materializesRows_refines frame output.entries materialized

/-- The generated flat-to-map fold constructs the exact canonical frame it
    received from the decoder. -/
theorem FlatToMap.refinesFrame {decoded : pure.PureDecoded}
    {dots : WholeState} {frame : pure.CanonicalFrame}
    (stations : pure.flatStationValues decoded.stations.val = frame.headers)
    (runs : pure.flatRunValues decoded.runs.val = frame.flatRuns)
    (collection : FlatToMap decoded dots) :
    Station.RefinesFrame dots frame := by
  obtain ⟨stationsExact, runsExact⟩ :=
    decoded_lists_exact stations runs
  unfold FlatToMap at collection
  have materialized := materialize_loop_spec frame decoded.stations
    decoded.runs stationsExact runsExact
  rw [collection] at materialized
  exact materializesRows_refines frame dots.stations.entries materialized

end HaveSetAdapter

/-! Canonical materialization adds no axioms beyond finite collection views. -/

/-- info: 'HaveSetAdapter.FlatToMap.refinesFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.FlatToMap.refinesFrame

/-- info: 'HaveSetAdapter.materialize_refinesFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.materialize_refinesFrame
