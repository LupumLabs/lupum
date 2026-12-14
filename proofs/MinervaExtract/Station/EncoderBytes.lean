/- Exact byte spelling for the generated have-set run emitter. -/
import Station.EncoderPlan
import Station.EncoderRuns
import Pure.Encoder
import ByteVec
import ListChain

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Station.EncoderBytes

abbrev WireRun := Std.U64 × Std.U64
abbrev Entry := Std.U32 × Station.State

/-- Canonical concrete runs for a validated station entry. -/
def canonicalRuns (entry : Entry) (canonical : Station.Canonical entry.2) :
    List WireRun :=
  Station.EncoderRuns.wireRuns (Station.canonicalRow entry.2 canonical)

/-- Station-tagged spelling of an emitted run list. -/
def flatRuns (station : Std.U32) (runs : List WireRun) : List pure.FlatRun :=
  runs.map fun run => (station, run)

/-- Canonical bytes for an emitted run list. -/
def encodedRuns (runs : List WireRun) : List Std.U8 :=
  pure.encodedRuns (flatRuns 0#u32 runs)

/-- Canonical bytes for one generated station entry. -/
def encodedRow (entry : Entry) (canonical : Station.Canonical entry.2) :
    List Std.U8 :=
  pure.encodedStationHeaderBytes entry.1 entry.2.floor
      (pure.countWord (canonicalRuns entry canonical).length) ++
    encodedRuns (canonicalRuns entry canonical)

/-- Canonical bytes for an ordered suffix of generated station entries. -/
def encodedRows (entries : List Entry)
    (canonical : ∀ entry ∈ entries, Station.Canonical entry.2) : List Std.U8 :=
  entries.pmap
      (P := fun entry => Station.Canonical entry.2)
      (fun entry entryCanonical => encodedRow entry entryCanonical)
      canonical
    |>.flatten

/-- Complete canonical V1 spelling of a validated generated map carrier. -/
def encodedFrame (entries : List Entry)
    (canonical : ∀ entry ∈ entries, Station.Canonical entry.2) : List Std.U8 :=
  minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1 ::
    (core.num.U32.to_be_bytes (pure.countWord entries.length)).val ++
      encodedRows entries canonical

/-- Decoder-side raw block corresponding to one canonical map entry. -/
def wireBlock (entry : Entry)
    (valid : Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    pure.WireStationBlock :=
  let row := Station.canonicalStationRow entry.1 entry.2 valid.1
  row.wireBlock
    (Station.canonicalStationRow_inhabited entry.1 entry.2 valid.1 valid.2)

private theorem wireBlock_runs (entry : Entry)
    (valid : Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    (wireBlock entry valid).runs =
      flatRuns entry.1 (canonicalRuns entry valid.1) := by
  exact Station.EncoderRuns.canonicalStationRow_wireRuns
    entry.1 entry.2 valid.1

private theorem encodedRuns_station_irrelevant
    (station : Std.U32) (runs : List WireRun) :
    pure.encodedRuns (flatRuns station runs) = encodedRuns runs := by
  change pure.encodedRuns (flatRuns station runs) =
    pure.encodedRuns (flatRuns 0#u32 runs)
  induction runs with
  | nil => rfl
  | cons run rest induction =>
      simp only [flatRuns, List.map_cons, pure.encodedRuns]
      change pure.encodedRunBytes (station, run) ++
          pure.encodedRuns (flatRuns station rest) =
        pure.encodedRunBytes (0#u32, run) ++
          pure.encodedRuns (flatRuns 0#u32 rest)
      rw [induction]
      rfl

private theorem wireBlock_bytes (entry : Entry)
    (valid : Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    (wireBlock entry valid).bytes = encodedRow entry valid.1 := by
  rw [pure.WireStationBlock.bytes, wireBlock_runs,
    encodedRuns_station_irrelevant]
  have floorExact : (wireBlock entry valid).floor = entry.2.floor := by
    apply UScalar.eq_of_val_eq
    simp [wireBlock, pure.CanonicalStationRow.wireBlock,
      Station.canonicalStationRow, Station.canonicalRow,
      Station.orderedExceptions,
      MinervaExtract.CanonicalRows.OrderedExceptions.toRow]
  have stationExact : (wireBlock entry valid).station = entry.1 := by
    rfl
  rw [floorExact, stationExact]
  simp [encodedRow, flatRuns]

private theorem wireBlocks_pairwise
    (entries : List Entry)
    (valid : ∀ entry ∈ entries,
      Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty)
    (ordered : Station.RowsOrdered entries) :
    (entries.pmap wireBlock valid).Pairwise fun left right =>
      left.station.val < right.station.val := by
  apply MinervaExtract.ListChain.pairwise
  apply MinervaExtract.ListChain.pmap
    (R := fun left right : Entry => left.1.val < right.1.val)
    (S := fun left right : pure.WireStationBlock =>
      left.station.val < right.station.val)
  · intro left right _leftValid _rightValid separated
    exact separated
  · apply MinervaExtract.ListChain.ofMap
      (fun entry : Entry => entry.1.val)
    exact MinervaExtract.ListChain.ofPairwise ordered

/-- Decoder-side raw frame corresponding to one canonical map. -/
def wireFrame (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots) : pure.WireFrame where
  blocks := dots.stations.entries.pmap wireBlock canonical.2
  ordered := wireBlocks_pairwise dots.stations.entries canonical.2 canonical.1

private theorem wireBlocks_headers
    (entries : List Entry)
    (valid : ∀ entry ∈ entries,
      Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    (entries.pmap wireBlock valid).map pure.WireStationBlock.header =
      entries.map fun entry => (entry.1, entry.2.floor) := by
  rw [List.map_pmap]
  calc
    entries.pmap
        (fun entry entryValid =>
          pure.WireStationBlock.header (wireBlock entry entryValid)) valid =
      entries.pmap (fun entry _ => (entry.1, entry.2.floor)) valid := by
        apply List.pmap_congr_left
        intro entry _ _ _
        rfl
    _ = entries.map (fun entry => (entry.1, entry.2.floor)) :=
      List.pmap_eq_map _

private theorem wireBlocks_runValues
    (entries : List Entry)
    (valid : ∀ entry ∈ entries,
      Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    pure.flatRunValues
        ((entries.pmap wireBlock valid).flatMap
          pure.WireStationBlock.runs) =
      (entries.pmap
        (P := fun entry : Entry =>
          Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty)
        (fun entry entryValid =>
          (Station.canonicalRow entry.2 entryValid.1).runs.map fun run =>
            (entry.1.val, run.toWire.start, run.toWire.len))
        valid).flatten := by
  simp only [pure.flatRunValues, List.flatMap_def, List.map_flatten,
    List.map_pmap]
  apply congrArg List.flatten
  apply List.pmap_congr_left
  intro entry _ entryValid _
  rw [wireBlock_runs]
  simpa [flatRuns, canonicalRuns, Station.EncoderRuns.flatRuns,
    pure.flatRunValues] using
    (Station.EncoderRuns.flatRunValues_wireRuns entry.1
      (Station.canonicalRow entry.2 entryValid.1))

private theorem wireBlocks_bytes
    (entries : List Entry)
    (valid : ∀ entry ∈ entries,
      Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    (entries.pmap wireBlock valid).flatMap pure.WireStationBlock.bytes =
      encodedRows entries (fun entry member => (valid entry member).1) := by
  unfold encodedRows
  rw [List.flatMap_def, List.map_pmap]
  apply congrArg List.flatten
  apply List.pmap_congr_left
  intro entry _ entryValid _
  exact wireBlock_bytes entry entryValid

private theorem wireBlocks_cost
    (entries : List Entry)
    (valid : ∀ entry ∈ entries,
      Station.Canonical entry.2 ∧ (Station.denote entry.2).Nonempty) :
    pure.blockCost
        ((entries.pmap wireBlock valid).flatMap
          pure.WireStationBlock.runs) =
      Station.EncoderPlan.exceptionCount entries := by
  induction entries with
  | nil => rfl
  | cons entry rest induction =>
      simp only [List.pmap_cons, List.flatMap_cons,
        pure.blockCost_append, Station.EncoderPlan.exceptionCount,
        List.map_cons, List.sum_cons]
      rw [wireBlock_runs]
      have headExact : pure.blockCost
          (flatRuns entry.1
            (canonicalRuns entry (valid entry (by simp)).1)) =
          MinervaExtract.CanonicalRows.Row.cost (Station.canonicalRow entry.2
            (valid entry (by simp)).1).runs := by
        simpa [flatRuns, canonicalRuns, Station.EncoderRuns.flatRuns] using
          (Station.EncoderRuns.flatRuns_wireRuns_cost entry.1
            (Station.canonicalRow entry.2 (valid entry (by simp)).1))
      rw [headExact,
        Station.canonicalRow_cost, induction]
      rfl

/-- The raw frame has the normalized map's exact semantic headers. -/
theorem wireFrame_headers (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots) :
    pure.flatStationValues (wireFrame dots canonical).headers =
      (Station.canonicalFrame dots canonical).headers := by
  rw [Station.canonicalFrame_headers, pure.flatStationValues,
    pure.WireFrame.headers, wireFrame,
    wireBlocks_headers dots.stations.entries canonical.2]
  simp

/-- The raw frame has the normalized map's exact semantic runs. -/
theorem wireFrame_runs (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots) :
    pure.flatRunValues (wireFrame dots canonical).runs =
      (Station.canonicalFrame dots canonical).flatRuns := by
  rw [pure.WireFrame.runs, wireFrame,
    wireBlocks_runValues dots.stations.entries canonical.2,
    Station.canonicalFrame_flatRuns]

/-- The raw frame is byte-identical to the checked encoder spelling. -/
theorem wireFrame_bytes (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots) :
    minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1 ::
        (core.num.U32.to_be_bytes
          (pure.countWord (wireFrame dots canonical).blocks.length)).val ++
        (wireFrame dots canonical).bytes =
      encodedFrame dots.stations.entries
        (fun entry member => (canonical.2 entry member).1) := by
  rw [pure.WireFrame.bytes, wireFrame,
    wireBlocks_bytes dots.stations.entries canonical.2]
  simp [encodedFrame]

/-- Every checked run count is the corresponding raw block length. -/
theorem wireFrame_runCounts (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    ∀ block ∈ (wireFrame dots canonical).blocks,
      block.runs.length ≤ Std.U32.max := by
  intro block member
  rw [wireFrame, List.mem_pmap] at member
  obtain ⟨entry, entryMember, rfl⟩ := member
  rw [wireBlock_runs]
  simp only [flatRuns, List.length_map]
  unfold canonicalRuns
  rw [
    Station.EncoderRuns.wireRuns_length entry.2
      (canonical.2 entry entryMember).1
      (admissible.rowSets entry entryMember)]
  exact admissible.runCounts entry entryMember

/-- The raw frame costs exactly the checked encoder budget. -/
theorem wireFrame_cost (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots) :
    pure.blockCost (wireFrame dots canonical).runs =
      Station.EncoderPlan.exceptionCount dots.stations.entries := by
  exact wireBlocks_cost dots.stations.entries canonical.2

/-- The checked map spelling is the canonical semantic frame spelling. -/
theorem encodedFrame_canonicalBytes (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots) :
    encodedFrame dots.stations.entries
        (fun entry member => (canonical.2 entry member).1) =
      (Station.canonicalFrame dots canonical).encodedBytes := by
  let semantic := Station.canonicalFrame dots canonical
  let raw := wireFrame dots canonical
  let semanticRaw := semantic.wireFrame
  have headersExact : raw.headers = semanticRaw.headers := by
    apply pure.flatStationValues_injective
    exact (wireFrame_headers dots canonical).trans
      (pure.CanonicalFrame.wireFrame_headers semantic).symm
  have runsExact : raw.runs = semanticRaw.runs := by
    apply pure.flatRunValues_injective
    exact (wireFrame_runs dots canonical).trans
      (pure.CanonicalFrame.wireFrame_runs semantic).symm
  have countsExact : raw.blocks.length = semanticRaw.blocks.length := by
    have lengths := congrArg List.length headersExact
    simpa [pure.WireFrame.headers] using lengths
  have versionExact :
      minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1 =
        _root_.pure.HAVE_SET_WIRE_V1 := by
    unfold minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1
      _root_.pure.HAVE_SET_WIRE_V1
    rfl
  rw [← wireFrame_bytes dots canonical]
  change minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1 ::
      (core.num.U32.to_be_bytes (pure.countWord raw.blocks.length)).val ++
        raw.bytes = semantic.encodedBytes
  rw [versionExact]
  unfold pure.CanonicalFrame.encodedBytes
  rw [countsExact, ← raw.encodedStations_eq,
    ← semanticRaw.encodedStations_eq, headersExact, runsExact]

@[simp]
private theorem encodedRuns_nil : encodedRuns [] = [] := rfl

@[simp]
private theorem encodedRuns_cons (run : WireRun) (rest : List WireRun) :
    encodedRuns (run :: rest) =
      (core.num.U64.to_be_bytes run.1).val ++
        (core.num.U64.to_be_bytes run.2).val ++ encodedRuns rest := by
  simp [encodedRuns, flatRuns, pure.encodedRuns, pure.encodedRunBytes]

@[simp]
theorem encodedRuns_length (runs : List WireRun) :
    (encodedRuns runs).length = runs.length * 16 := by
  simp [encodedRuns, flatRuns]

@[simp]
theorem encodedRow_length (entry : Entry)
    (canonical : Station.Canonical entry.2)
    (within : entry.2.above.entries.length ≤ Std.Usize.max) :
    (encodedRow entry canonical).length =
      Station.EncoderPlan.rowLength entry := by
  rw [encodedRow, List.length_append,
    pure.encodedStationHeaderBytes_length, encodedRuns_length,
    canonicalRuns,
    Station.EncoderRuns.wireRuns_length entry.2 canonical within]
  rfl

@[simp]
theorem encodedRows_length (entries : List Entry)
    (canonical : ∀ entry ∈ entries, Station.Canonical entry.2)
    (within : ∀ entry ∈ entries,
      entry.2.above.entries.length ≤ Std.Usize.max) :
    (encodedRows entries canonical).length =
      Station.EncoderPlan.rowsLength entries := by
  unfold encodedRows Station.EncoderPlan.rowsLength
  rw [List.length_flatten, List.map_pmap]
  apply congrArg List.sum
  calc
    entries.pmap
        (fun entry entryCanonical =>
          (encodedRow entry entryCanonical).length) canonical =
      entries.pmap
        (fun entry _ => Station.EncoderPlan.rowLength entry) canonical := by
          apply List.pmap_congr_left
          intro entry member entryCanonical _
          exact encodedRow_length entry entryCanonical (within entry member)
    _ = entries.map Station.EncoderPlan.rowLength := List.pmap_eq_map _

/-- The generated inner loop appends the exact two-word spelling of its suffix. -/
theorem run_loop_exact
    (iter : alloc.vec.into_iter.IntoIter WireRun)
    (out : alloc.vec.Vec Std.U8)
    (within : out.val.length + (encodedRuns iter.val).length ≤
      Std.Usize.max) :
    minerva.metis.dot_set.wire.DotSet.encode_v1_loop0_loop0 iter out
      ⦃ result => result.val = out.val ++ encodedRuns iter.val ⦄ := by
  unfold minerva.metis.dot_set.wire.DotSet.encode_v1_loop0_loop0
  let target := out.val ++ encodedRuns iter.val
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.into_iter.IntoIter WireRun ×
      alloc.vec.Vec Std.U8 => state.1.val.length)
    (inv := fun state =>
      state.2.val ++ encodedRuns state.1.val = target ∧
        state.2.val.length + (encodedRuns state.1.val).length ≤
          Std.Usize.max)
    (post := fun result => result.val = target)
    (body := fun state =>
      minerva.metis.dot_set.wire.DotSet.encode_v1_loop0_loop0.body
        state.1 state.2)
    (x := (iter, out))
  · rintro ⟨⟨remaining, remainingWithin⟩, current⟩ invariant
    simp only at invariant ⊢
    cases remaining with
    | nil =>
        simp [minerva.metis.dot_set.wire.DotSet.encode_v1_loop0_loop0.body,
          alloc.vec.into_iter.IteratorIntoIter.next, encodedRuns] at invariant ⊢
        simpa [encodedRuns, flatRuns, pure.encodedRuns] using invariant.1
    | cons run rest =>
        rcases run with ⟨start, length⟩
        unfold minerva.metis.dot_set.wire.DotSet.encode_v1_loop0_loop0.body
          alloc.vec.into_iter.IteratorIntoIter.next
        simp only [bind_tc_ok]
        step*
        have firstWithin : current.val.length + s.val.length ≤
            Std.Usize.max := by
          have sLength : s.val.length = 8 := by
            rw [s_post]
            simp [Array.to_slice]
          have capacity := invariant.2
          rw [encodedRuns_length] at capacity
          simp only [List.length_cons] at capacity
          omega
        step with (MinervaExtract.ByteVec.extendFromSlice_exact current s firstWithin) as
          ⟨afterStart, afterStartExact⟩
        step*
        have secondWithin : afterStart.val.length + s1.val.length ≤
            Std.Usize.max := by
          have sLength : s.val.length = 8 := by
            rw [s_post]
            simp [Array.to_slice]
          have s1Length : s1.val.length = 8 := by
            rw [s1_post]
            simp [Array.to_slice]
          have capacity := invariant.2
          rw [encodedRuns_length] at capacity
          simp only [List.length_cons] at capacity
          rw [afterStartExact, List.length_append, sLength]
          omega
        step with (MinervaExtract.ByteVec.extendFromSlice_exact afterStart s1 secondWithin) as
          ⟨afterRun, afterRunExact⟩
        constructor
        · rw [afterRunExact, afterStartExact]
          have startExact : a = core.num.U64.to_be_bytes start := by
            apply Subtype.ext
            exact a_post
          have lengthExact : a1 = core.num.U64.to_be_bytes length := by
            apply Subtype.ext
            exact a1_post
          simp only [s_post, s1_post, Array.to_slice, startExact, lengthExact,
            List.append_assoc]
          rw [encodedRuns_cons] at invariant
          simpa only [Prod.fst, Prod.snd, List.append_assoc] using invariant.1
        · constructor
          · rw [afterRunExact, afterStartExact]
            have capacity := invariant.2
            rw [encodedRuns_length] at capacity
            simp only [List.length_cons] at capacity
            simp [s_post, s1_post, Array.to_slice] at *
            omega
          · simp
  · exact ⟨rfl, within⟩

private theorem station_step_exact
    (entry : Entry) (rest : List Entry)
    (right : Std.Usize)
    (budget : minerva.metis.dot_set.wire.error.HaveSetDecodeBudget)
    (out : alloc.vec.Vec Std.U8)
    (canonical : Station.Canonical entry.2)
    (setWithin : entry.2.above.entries.length ≤ Std.Usize.max)
    (countWithin : Station.Encoder.runStarts none entry.2.above.entries ≤
      Std.U32.max)
    (capacity : out.val.length + (encodedRow entry canonical).length ≤
      Std.Usize.max) :
    minerva.metis.dot_set.wire.DotSet.encode_v1_loop0.body right budget
        ({ remaining := entry :: rest } :
          alloc.collections.btree.map.Iter Std.U32 Station.State) out
      ⦃ flow => ∃ next,
        flow = cont
          (({ remaining := rest } :
            alloc.collections.btree.map.Iter Std.U32 Station.State), next) ∧
        next.val = out.val ++ encodedRow entry canonical ⦄ := by
  rcases entry with ⟨station, slot⟩
  unfold minerva.metis.dot_set.wire.DotSet.encode_v1_loop0.body
  simp only [
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    bind_tc_ok]
  step*
  have firstWithin : out.val.length + s.val.length ≤ Std.Usize.max := by
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    rw [encodedRow, List.length_append,
      pure.encodedStationHeaderBytes_length, encodedRuns_length] at capacity
    omega
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out s firstWithin)
  step*
  have secondWithin : out1.val.length + s1.val.length ≤ Std.Usize.max := by
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    have s1Length : s1.val.length = 8 := by
      rw [s1_post]
      simp [Array.to_slice]
    rw [out1_post, List.length_append, sLength]
    rw [encodedRow, List.length_append,
      pure.encodedStationHeaderBytes_length, encodedRuns_length] at capacity
    omega
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out1 s1 secondWithin)
  step with (Station.EncoderRuns.maximal_runs_exact slot canonical setWithin)
  have runsExact : runs.val = canonicalRuns (station, slot) canonical := by
    simpa [canonicalRuns] using runs_post
  let runLength := alloc.vec.Vec.len runs
  have countValue : runLength.val =
      (canonicalRuns (station, slot) canonical).length := by
    calc
      runLength.val = runs.val.length := by
        exact UScalar.ofNatCore_val_eq _
      _ = (canonicalRuns (station, slot) canonical).length :=
        congrArg List.length runsExact
  have countFits : runLength.val ≤ Std.U32.max := by
    rw [countValue, canonicalRuns,
      Station.EncoderRuns.wireRuns_length slot canonical setWithin]
    exact countWithin
  step with (Station.EncoderPlan.run_count_exact station runLength countFits) as
    ⟨countResult, countWord, countOk, countExact⟩
  rw [countOk]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step*
  have thirdWithin : out2.val.length + s2.val.length ≤ Std.Usize.max := by
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    have s1Length : s1.val.length = 8 := by
      rw [s1_post]
      simp [Array.to_slice]
    have s2Length : s2.val.length = 4 := by
      rw [s2_post]
      simp [Array.to_slice]
    rw [out2_post, out1_post, List.length_append, List.length_append,
      sLength, s1Length]
    rw [encodedRow, List.length_append,
      pure.encodedStationHeaderBytes_length, encodedRuns_length] at capacity
    omega
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out2 s2 thirdWithin)
  simp only [alloc.vec.IntoIteratorVec.into_iter, bind_tc_ok]
  have runCapacity : out3.val.length + (encodedRuns runs.val).length ≤
      Std.Usize.max := by
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    have s1Length : s1.val.length = 8 := by
      rw [s1_post]
      simp [Array.to_slice]
    have s2Length : s2.val.length = 4 := by
      rw [s2_post]
      simp [Array.to_slice]
    rw [out3_post, out2_post, out1_post, List.length_append,
      List.length_append, List.length_append, sLength, s1Length, s2Length,
      runsExact]
    rw [encodedRow, List.length_append,
      pure.encodedStationHeaderBytes_length] at capacity
    omega
  step with (run_loop_exact runs out3 runCapacity)
  refine ⟨out4, rfl, ?_⟩
  rw [out4_post, out3_post, out2_post, out1_post, runsExact]
  have stationExact : a = core.num.U32.to_be_bytes station := by
    apply Subtype.ext
    exact a_post
  have floorExact : a1 = core.num.U64.to_be_bytes slot.floor := by
    apply Subtype.ext
    exact a1_post
  have countArrayExact : a2 = core.num.U32.to_be_bytes countResult := by
    apply Subtype.ext
    exact a2_post
  have countWordCanonical : countResult =
      pure.countWord (canonicalRuns (station, slot) canonical).length := by
    apply UScalar.eq_of_val_eq
    change countResult.val = runLength.val at countExact
    rw [countExact, countValue, pure.countWord_val]
    omega
  simp [encodedRow, pure.encodedStationHeaderBytes, s_post, s1_post,
    s2_post, Array.to_slice, stationExact, floorExact, countArrayExact,
    countWordCanonical, List.append_assoc]

/-- The generated outer loop emits the exact canonical spelling of each row. -/
theorem station_loop_exact
    (iter : alloc.collections.btree.map.Iter Std.U32 Station.State)
    (right : Std.Usize)
    (budget : minerva.metis.dot_set.wire.error.HaveSetDecodeBudget)
    (out : alloc.vec.Vec Std.U8)
    (canonical : ∀ entry ∈ iter.remaining, Station.Canonical entry.2)
    (setWithin : ∀ entry ∈ iter.remaining,
      entry.2.above.entries.length ≤ Std.Usize.max)
    (countWithin : ∀ entry ∈ iter.remaining,
      Station.Encoder.runStarts none entry.2.above.entries ≤ Std.U32.max)
    (lengthExact : right.val = out.val.length +
      (encodedRows iter.remaining canonical).length)
    (capacity : out.val.length +
      (encodedRows iter.remaining canonical).length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.DotSet.encode_v1_loop0 iter right budget out
      ⦃ result => ∃ frame,
        result = .Ok frame ∧
          frame.bytes.val = out.val ++ encodedRows iter.remaining canonical ∧
          frame.required_budget = budget ⦄ := by
  unfold minerva.metis.dot_set.wire.DotSet.encode_v1_loop0
  let target := out.val ++ encodedRows iter.remaining canonical
  have targetLength : target.length = right.val := by
    simp only [target, List.length_append]
    omega
  apply loop.spec_decr_nat
    (measure := fun state :
      alloc.collections.btree.map.Iter Std.U32 Station.State ×
        alloc.vec.Vec Std.U8 => state.1.remaining.length)
    (inv := fun state =>
      ∃ valid : ∀ entry ∈ state.1.remaining,
          Station.Canonical entry.2,
        state.2.val ++ encodedRows state.1.remaining valid = target ∧
          (∀ entry ∈ state.1.remaining,
            entry.2.above.entries.length ≤ Std.Usize.max) ∧
          (∀ entry ∈ state.1.remaining,
            Station.Encoder.runStarts none entry.2.above.entries ≤
              Std.U32.max) ∧
          state.2.val.length +
              (encodedRows state.1.remaining valid).length ≤ Std.Usize.max)
    (post := fun result => ∃ frame,
      result = .Ok frame ∧ frame.bytes.val = target ∧
        frame.required_budget = budget)
    (body := fun state =>
      minerva.metis.dot_set.wire.DotSet.encode_v1_loop0.body right budget
        state.1 state.2)
    (x := (iter, out))
  · rintro ⟨⟨remaining⟩, current⟩ invariant
    rcases invariant with
      ⟨valid, bytesExact, remainingWithin, remainingCounts,
        remainingCapacity⟩
    cases remaining with
    | nil =>
        unfold minerva.metis.dot_set.wire.DotSet.encode_v1_loop0.body
        simp only [
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          encodedRows, List.pmap_nil, List.flatten_nil, List.append_nil]
          at bytesExact remainingCapacity ⊢
        have currentLength : current.val.length = right.val := by
          rw [bytesExact]
          exact targetLength
        have lengthWord : alloc.vec.Vec.len current = right := by
          apply UScalar.eq_of_val_eq
          simpa [alloc.vec.Vec.len] using currentLength
        rw [lengthWord]
        simp [massert, bytesExact]
    | cons entry rest =>
        have entryCanonical := valid entry (by simp)
        have entryWithin := remainingWithin entry (by simp)
        have entryCount := remainingCounts entry (by simp)
        have rowCapacity : current.val.length +
            (encodedRow entry entryCanonical).length ≤ Std.Usize.max := by
          have allCapacity := remainingCapacity
          simp only [encodedRows, List.pmap_cons, List.flatten_cons,
            List.length_append] at allCapacity
          omega
        step with (station_step_exact entry rest right budget current
          entryCanonical entryWithin entryCount rowCapacity) as
            ⟨flow, next, flowExact, nextExact⟩
        rw [flowExact]
        constructor
        · let restValid : ∀ following ∈ rest,
              Station.Canonical following.2 := fun following member =>
            valid following (by simp [member])
          refine ⟨restValid, ?_, ?_, ?_, ?_⟩
          · rw [nextExact, List.append_assoc]
            simpa only [encodedRows, List.pmap_cons, List.flatten_cons]
              using bytesExact
          · intro following member
            exact remainingWithin following (by simp [member])
          · intro following member
            exact remainingCounts following (by simp [member])
          · rw [nextExact, List.length_append]
            have allCapacity := remainingCapacity
            simpa only [encodedRows, List.pmap_cons, List.flatten_cons,
              List.length_append, Nat.add_assoc] using allCapacity
        · simp
  · exact ⟨canonical, rfl, setWithin, countWithin, capacity⟩

/-- The checked generated encoder returns the exact canonical V1 frame. -/
theorem encode_v1_exact (dots : minerva.metis.dot_set.DotSet)
    (canonical : Station.WholeCanonical dots)
    (admissible : Station.EncoderPlan.Admissible dots.stations.entries) :
    minerva.metis.dot_set.wire.DotSet.encode_v1 dots
      ⦃ result => ∃ frame,
        result = .Ok frame ∧
          frame.bytes.val = encodedFrame dots.stations.entries
            (fun entry member => (canonical.2 entry member).1) ∧
          frame.required_budget.val =
            Station.EncoderPlan.exceptionCount dots.stations.entries ⦄ := by
  unfold minerva.metis.dot_set.wire.DotSet.encode_v1
  step with (Station.EncoderPlan.for_set_exact dots admissible) as
    ⟨planResult, plan, planOk, planExact⟩
  rw [planOk]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  let out := alloc.vec.Vec.with_capacity Std.U8 planResult.encoded_len
  have firstWithin : out.val.length < Std.Usize.max := by
    simp [out, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    rcases System.Platform.numBits_eq with bits | bits <;>
      simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, bits]
  step with (alloc.vec.Vec.push_spec out
    minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1 firstWithin)
  step*
  have countSliceLength : s.val.length = 4 := by
    rw [s_post]
    simp [Array.to_slice]
  have headerWithin : out1.val.length + s.val.length ≤ Std.Usize.max := by
    rw [out1_post, List.length_append, countSliceLength]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    rcases System.Platform.numBits_eq with bits | bits <;>
      simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, bits]
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out1 s headerWithin)
  simp only [
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    bind_tc_ok]
  have rowsCanonical : ∀ entry ∈ dots.stations.entries,
      Station.Canonical entry.2 := fun entry member =>
    (canonical.2 entry member).1
  have rowsWithin : ∀ entry ∈ dots.stations.entries,
      entry.2.above.entries.length ≤ Std.Usize.max := admissible.rowSets
  have rowsCount : ∀ entry ∈ dots.stations.entries,
      Station.Encoder.runStarts none entry.2.above.entries ≤ Std.U32.max :=
    admissible.runCounts
  have encodedRowsLength :
      (encodedRows dots.stations.entries rowsCanonical).length =
        Station.EncoderPlan.rowsLength dots.stations.entries :=
    encodedRows_length dots.stations.entries rowsCanonical rowsWithin
  have outputPrefix : out2.val =
      [minerva.metis.dot_set.wire.pure.HAVE_SET_WIRE_V1] ++
        (core.num.U32.to_be_bytes
          (pure.countWord dots.stations.entries.length)).val := by
    rw [out2_post, out1_post]
    have countArrayExact : a = core.num.U32.to_be_bytes planResult.station_count := by
      apply Subtype.ext
      exact a_post
    have stationCountWord : planResult.station_count =
        pure.countWord dots.stations.entries.length := by
      apply UScalar.eq_of_val_eq
      rw [planExact.1, pure.countWord_val]
      rw [Nat.min_eq_right admissible.stationCount]
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, s_post,
      Array.to_slice, countArrayExact, stationCountWord]
  have loopLength : planResult.encoded_len.val = out2.val.length +
      (encodedRows dots.stations.entries rowsCanonical).length := by
    rw [planExact.2.1, Station.EncoderPlan.encodedLength,
      encodedRowsLength, outputPrefix]
    simp
  have loopCapacity : out2.val.length +
      (encodedRows dots.stations.entries rowsCanonical).length ≤
        Std.Usize.max := by
    rw [← loopLength]
    scalar_tac
  step with (station_loop_exact
    ({ remaining := dots.stations.entries } :
      alloc.collections.btree.map.Iter Std.U32 Station.State)
    planResult.encoded_len planResult.required_budget out2 rowsCanonical rowsWithin
    rowsCount loopLength loopCapacity) as
      ⟨frame, loopResult, frameOk, bytesExact, budgetExact⟩
  refine ⟨frame, frameOk, ?_, ?_⟩
  · rw [bytesExact, outputPrefix]
    simp [encodedFrame]
  · rw [budgetExact, planExact.2.2]

/-- info: 'Station.EncoderBytes.run_loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.run_loop_exact

/-- info: 'Station.EncoderBytes.wireFrame_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.wireFrame_headers

/-- info: 'Station.EncoderBytes.wireFrame_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.wireFrame_runs

/-- info: 'Station.EncoderBytes.wireFrame_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.wireFrame_bytes

/-- info: 'Station.EncoderBytes.wireFrame_runCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.wireFrame_runCounts

/-- info: 'Station.EncoderBytes.wireFrame_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.wireFrame_cost

/-- info: 'Station.EncoderBytes.encodedFrame_canonicalBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.encodedFrame_canonicalBytes

/-- info: 'Station.EncoderBytes.encodedRuns_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.encodedRuns_length

/-- info: 'Station.EncoderBytes.encodedRow_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.encodedRow_length

/-- info: 'Station.EncoderBytes.encodedRows_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.encodedRows_length

/-- info: 'Station.EncoderBytes.station_loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.station_loop_exact

/-- info: 'Station.EncoderBytes.encode_v1_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.EncoderBytes.encode_v1_exact

end Station.EncoderBytes
