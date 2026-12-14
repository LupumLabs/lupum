/- Whole-frame soundness for the generated outer station loop. -/
import Pure.Prefix.State

open Aeneas Aeneas.Std Result

namespace pure

/-- Whole-frame facts observable after the outer loop accepts. -/
def AcceptedFrameState (initialBudget : Std.U64) (stationCount : Std.U32)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (remainingBudget : Std.U64) : Prop :=
  ∃ frame : CanonicalFrame,
    flatStationValues stations.val = frame.headers ∧
      flatRunValues runs.val = frame.flatRuns ∧
      frame.cost + remainingBudget.val = initialBudget.val ∧
      frame.rows.length = stationCount.val

/-- Exact wire facts observable after the outer loop accepts. -/
def AcceptedWireState (bytes : Slice Std.U8) (framePrefix : List Std.U8)
    (stationCount : Std.U32) (pos : Std.Usize)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) : Prop :=
  ∃ frame : WireFrame,
    stations.val = frame.headers ∧
      runs.val = frame.runs ∧
      frame.blocks.length = stationCount.val ∧
      bytes.val.take pos.val = framePrefix ++ frame.bytes ∧
      frame.CountAdmissible

private theorem advance_active_frame_from_windows
    {bytes : Slice Std.U8} {framePrefix : List Std.U8}
    {initialBudget : Std.U64}
    {stations : alloc.vec.Vec (Std.U32 × Std.U64)}
    {runs : alloc.vec.Vec FlatRun} {previous : Option Std.U32}
    {budget : Std.U64} {pos : Std.Usize} {count : Std.U32}
    (active : ActiveFrameState bytes framePrefix initialBudget stations runs
      previous budget pos count none)
    {station : Std.U32} {floor : Std.U64} {block : List FlatRun}
    (canonical : CanonicalBlock station floor block)
    (inhabited : floor.val ≠ 0 ∨ block ≠ [])
    (afterRows : ∀ frame : CanonicalFrame,
      previous = frame.lastStation →
        ∀ prior ∈ frame.rows.getLast?, prior.station.val < station.val)
    (afterStation : ∀ prior, previous = some prior →
      prior.val < station.val)
    {runCount : Std.U32}
    {newStations : alloc.vec.Vec (Std.U32 × Std.U64)}
    {newRuns : alloc.vec.Vec FlatRun} {newBudget : Std.U64}
    {newPos : Std.Usize} {newCount : Std.U32}
    (stationsAppend : newStations.val = stations.val ++ [(station, floor)])
    (runsAppend : newRuns.val = runs.val ++ block)
    (budgetConserved : newBudget.val + blockCost block = budget.val)
    (runCountExact : block.length = runCount.val)
    (countIncrement : newCount.val = count.val + 1)
    {headerPos : Std.Usize}
    (headerBytes : bytes.val.take headerPos.val =
      bytes.val.take pos.val ++
        encodedStationHeaderBytes station floor runCount)
    (runBytes : bytes.val.take newPos.val =
      bytes.val.take headerPos.val ++ encodedRuns block) :
    ActiveFrameState bytes framePrefix initialBudget newStations newRuns
      (some station) newBudget newPos newCount none := by
  apply ActiveFrameState.advance bytes framePrefix initialBudget stations runs
    previous budget pos count active canonical inhabited afterRows afterStation
    runCount newStations newRuns newBudget newPos newCount stationsAppend
    runsAppend budgetConserved runCountExact countIncrement
  rw [runBytes, headerBytes, List.append_assoc]

/-- info: '_private.Pure.Prefix.Loop.0.pure.advance_active_frame_from_windows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms advance_active_frame_from_windows

set_option maxHeartbeats 1000000 in
/-- The generated station loop groups every refusal-free result into one
    ordered, inhabited canonical frame. -/
theorem decode_prefix_with_budget_loop_frame
    (bytes : Slice Std.U8) (framePrefix : List Std.U8)
    (stationCount : Std.U32) (pos : Std.Usize)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (initialBudget budget : Std.U64) (count : Std.U32)
    (refusal : Option PureDecodeError)
    (hPos : pos.val ≤ bytes.length) (hCount : count.val ≤ stationCount.val)
    (hStations : stations.length < pos.val) (hRuns : runs.length < pos.val)
    (hFrame : ActiveFrameState bytes framePrefix initialBudget stations runs
      previous budget pos count refusal) :
    decode_prefix_with_budget_loop bytes stationCount pos stations runs
      previous budget count refusal ⦃ newPos newStations newRuns newBudget newRefusal =>
        newPos.val ≤ bytes.length ∧
          (newRefusal.isNone = true →
            AcceptedFrameState initialBudget stationCount newStations newRuns
                newBudget ∧
              AcceptedWireState bytes framePrefix stationCount newPos
                newStations newRuns) ⦄ := by
  unfold decode_prefix_with_budget_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, _, next, _) =>
      stationCount.val - next.val)
    (inv := fun
      (nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal) =>
      nextPos.val ≤ bytes.length ∧ next.val ≤ stationCount.val ∧
        (nextRefusal.isNone = true →
          nextStations.length < nextPos.val ∧
            nextRuns.length < nextPos.val) ∧
        ActiveFrameState bytes framePrefix initialBudget nextStations nextRuns
          nextPrevious nextBudget nextPos next nextRefusal)
    (post := fun (nextPos, nextStations, nextRuns, nextBudget, nextRefusal) =>
      nextPos.val ≤ bytes.length ∧
        (nextRefusal.isNone = true →
          AcceptedFrameState initialBudget stationCount nextStations nextRuns
              nextBudget ∧
            AcceptedWireState bytes framePrefix stationCount nextPos
              nextStations nextRuns))
    (body := fun
      (nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal) =>
      decode_prefix_with_budget_loop.body bytes stationCount nextPos
        nextStations nextRuns nextPrevious nextBudget next nextRefusal)
    (x := (pos, stations, runs, previous, budget, count, refusal))
  · intro state hInv
    rcases state with
      ⟨nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal⟩
    simp only at hInv
    unfold decode_prefix_with_budget_loop.body
    simp only
    by_cases hLoop : next < stationCount
    · rw [if_pos hLoop]
      by_cases hNone : core.option.Option.is_none nextRefusal = true
      · rw [if_pos hNone]
        have hActive := hInv.2.2.1 hNone
        have hCombined := hInv.2.2.2
        have hSemantic := hCombined.1
        have hWire := hCombined.2
        have hRefusalNone : nextRefusal = none := by
          cases nextRefusal <;> simp_all
        subst nextRefusal
        step
        split
        · step with expected_at_total
          step* +splitIte +splitMatch
          all_goals simp_all [ActiveFrameState, SemanticFrameState,
            ActiveWireState]
          all_goals scalar_tac
        · rename_i hShort
          rw [Slice.len_val] at i1_post1
          rw [station_header_len_eq] at hShort
          have hRoom : 16 ≤ i1.val := by scalar_tac
          have h4 : nextPos.val + 4 ≤ bytes.length := by omega
          have h12 : nextPos.val + 12 ≤ bytes.length := by omega
          have h16 : nextPos.val + 16 ≤ bytes.length := by omega
          have hBytesMax : bytes.length ≤ Std.Usize.max := bytes.property
          have hAdd16Max :
              nextPos.val + HAVE_SET_WIRE_STATION_HEADER_LEN.val ≤
                Std.Usize.max := by
            rw [station_header_len_eq]
            simpa using h16.trans hBytesMax
          step with (be_u32_bytes bytes nextPos h4)
          step
          step with (be_u64_bytes bytes x (by scalar_tac))
          step
          step with (be_u32_bytes bytes x (by scalar_tac))
          step
          rename_i posAfter4 hAfter4 floor hFloorBound posAfter12 hAfter12
            runCount hRunCountBound
          rw [station_header_len_eq] at x_post
          let headerPos := x
          have hHeaderIdentity : x = headerPos := rfl
          have hHeaderPos : headerPos.val = nextPos.val + 16 := by
            simpa [headerPos] using x_post
          have hCursor : headerPos.val ≤ bytes.length := by
            dsimp [headerPos]
            scalar_tac
          have hHeaderBytes : bytes.val.take headerPos.val =
              bytes.val.take nextPos.val ++
                encodedStationHeaderBytes pos1 floor runCount := by
            rw [hHeaderPos]
            exact station_header_bytes bytes nextPos posAfter4 posAfter12
              pos1 floor runCount h16 (by scalar_tac) (by scalar_tac)
              stations1 hFloorBound hRunCountBound
          have hStationCapacity : nextStations.length < Std.Usize.max := by
            scalar_tac
          have hRunsCapacity : nextRuns.length < headerPos.val := by
            dsimp [headerPos]
            scalar_tac
          cases hPrevious : nextPrevious with
          | none =>
            by_cases hFloor : floor = 0#u64
            · simp only [if_pos hFloor]
              by_cases hRunCount : runCount = 0#u32
              · simp only [if_pos hRunCount]
                step* +splitMatch
                all_goals simp_all [ActiveFrameState, SemanticFrameState,
                  ActiveWireState]
                all_goals scalar_tac
              · simp only [if_neg hRunCount]
                step
                step with decode_station_runs_row_bytes
                  (hPos := hCursor) (hRuns := hRunsCapacity)
                rcases x with ⟨rb, decodedRuns⟩
                cases rb with
                | Refused error =>
                    simp only at x_post ⊢
                    step* +splitMatch
                    all_goals simp_all [ActiveFrameState, SemanticFrameState,
                      ActiveWireState]
                    all_goals scalar_tac
                | Advanced newPos newBudget =>
                    simp only at x_post ⊢
                    rcases x_post with
                      ⟨block, canonical, hDecodedRuns, hMonotone, hNewPos,
                        hCapacity, hLength, hBudget, hBlockBytes⟩
                    step* +splitMatch
                    apply And.intro
                    · exact hNewPos
                    · apply And.intro
                      · scalar_tac
                      · apply And.intro
                        · intro _
                          constructor
                          · have hPushed :
                                x.length = nextStations.length + 1 := by
                              simp [x_post]
                            have hAtHeader : x.length ≤ nextPos.val := by
                              rw [hPushed]
                              omega
                            have hBeforeRuns : nextPos.val < headerPos.val := by
                              rw [hHeaderPos]
                              omega
                            have hStartMonotone :
                                headerPos.val ≤ newPos.val := by
                              rw [← hHeaderIdentity]
                              exact hMonotone
                            exact (hAtHeader.trans_lt hBeforeRuns).trans_le
                              hStartMonotone
                          · exact hCapacity
                        · apply And.intro
                          · apply advance_active_frame_from_windows hCombined
                              canonical
                            · right
                              intro hNil
                              subst block
                              simp at hLength
                              exact hRunCount (by scalar_tac)
                            · intro frame hFramePrevious prior hPrior
                              rw [CanonicalFrame.lastStation_eq_of_mem_getLast
                                frame hPrior] at hFramePrevious
                              simp_all
                            · intro prior hPrior
                              rw [hPrevious] at hPrior
                              contradiction
                            · assumption
                            · exact hDecodedRuns
                            · exact hBudget
                            · exact hLength
                            · scalar_tac
                            · exact hHeaderBytes
                            · simpa only [hHeaderIdentity] using hBlockBytes
                          · scalar_tac
            · simp only [if_neg hFloor]
              step
              step with decode_station_runs_row_bytes
                (hPos := hCursor) (hRuns := hRunsCapacity)
              rcases x with ⟨rb, decodedRuns⟩
              cases rb with
              | Refused error =>
                  simp only at x_post ⊢
                  step* +splitMatch
                  all_goals simp_all [ActiveFrameState, SemanticFrameState,
                    ActiveWireState]
                  all_goals scalar_tac
              | Advanced newPos newBudget =>
                  simp only at x_post ⊢
                  rcases x_post with
                    ⟨block, canonical, hDecodedRuns, hMonotone, hNewPos,
                      hCapacity, hLength, hBudget, hBlockBytes⟩
                  step* +splitMatch
                  apply And.intro
                  · exact hNewPos
                  · apply And.intro
                    · scalar_tac
                    · apply And.intro
                      · intro _
                        constructor
                        · have hPushed :
                              x.length = nextStations.length + 1 := by
                            simp [x_post]
                          have hAtHeader : x.length ≤ nextPos.val := by
                            rw [hPushed]
                            omega
                          have hBeforeRuns : nextPos.val < headerPos.val := by
                            rw [hHeaderPos]
                            omega
                          have hStartMonotone :
                              headerPos.val ≤ newPos.val := by
                            rw [← hHeaderIdentity]
                            exact hMonotone
                          exact (hAtHeader.trans_lt hBeforeRuns).trans_le
                            hStartMonotone
                        · exact hCapacity
                      · apply And.intro
                        · apply advance_active_frame_from_windows hCombined
                            canonical
                          · left
                            intro hZero
                            apply hFloor
                            scalar_tac
                          · intro frame hFramePrevious prior hPrior
                            rw [CanonicalFrame.lastStation_eq_of_mem_getLast
                              frame hPrior] at hFramePrevious
                            simp_all
                          · intro prior hPrior
                            rw [hPrevious] at hPrior
                            contradiction
                          · assumption
                          · exact hDecodedRuns
                          · exact hBudget
                          · exact hLength
                          · scalar_tac
                          · exact hHeaderBytes
                          · simpa only [hHeaderIdentity] using hBlockBytes
                        · scalar_tac
          | some priorStation =>
            by_cases hOrder : pos1 ≤ priorStation
            · simp only [if_pos hOrder]
              step* +splitMatch
              all_goals simp_all [ActiveFrameState, SemanticFrameState,
                ActiveWireState]
              all_goals scalar_tac
            · simp only [if_neg hOrder]
              by_cases hFloor : floor = 0#u64
              · simp only [if_pos hFloor]
                by_cases hRunCount : runCount = 0#u32
                · simp only [if_pos hRunCount]
                  step* +splitMatch
                  all_goals simp_all [ActiveFrameState, SemanticFrameState,
                    ActiveWireState]
                  all_goals scalar_tac
                · simp only [if_neg hRunCount]
                  step
                  step with decode_station_runs_row_bytes
                    (hPos := hCursor) (hRuns := hRunsCapacity)
                  rcases x with ⟨rb, decodedRuns⟩
                  cases rb with
                  | Refused error =>
                      simp only at x_post ⊢
                      step* +splitMatch
                      all_goals simp_all [ActiveFrameState, SemanticFrameState,
                        ActiveWireState]
                      all_goals scalar_tac
                  | Advanced newPos newBudget =>
                      simp only at x_post ⊢
                      rcases x_post with
                        ⟨block, canonical, hDecodedRuns, hMonotone, hNewPos,
                          hCapacity, hLength, hBudget, hBlockBytes⟩
                      step* +splitMatch
                      apply And.intro
                      · exact hNewPos
                      · apply And.intro
                        · scalar_tac
                        · apply And.intro
                          · intro _
                            constructor
                            · have hPushed :
                                  x.length = nextStations.length + 1 := by
                                simp [x_post]
                              have hAtHeader : x.length ≤ nextPos.val := by
                                rw [hPushed]
                                omega
                              have hBeforeRuns :
                                  nextPos.val < headerPos.val := by
                                rw [hHeaderPos]
                                omega
                              have hStartMonotone :
                                  headerPos.val ≤ newPos.val := by
                                rw [← hHeaderIdentity]
                                exact hMonotone
                              exact (hAtHeader.trans_lt hBeforeRuns).trans_le
                                hStartMonotone
                            · exact hCapacity
                          · apply And.intro
                            · apply advance_active_frame_from_windows hCombined
                                canonical
                              · right
                                intro hNil
                                subst block
                                simp at hLength
                                exact hRunCount (by scalar_tac)
                              · intro frame hFramePrevious prior hPrior
                                rw [CanonicalFrame.lastStation_eq_of_mem_getLast
                                  frame hPrior] at hFramePrevious
                                have hPriorStation :
                                    priorStation = prior.station :=
                                  Option.some.inj
                                    (hPrevious.symm.trans hFramePrevious)
                                subst priorStation
                                scalar_tac
                              · intro prior hPrior
                                have hPriorStation : priorStation = prior :=
                                  Option.some.inj (hPrevious.symm.trans hPrior)
                                subst priorStation
                                scalar_tac
                              · assumption
                              · exact hDecodedRuns
                              · exact hBudget
                              · exact hLength
                              · scalar_tac
                              · exact hHeaderBytes
                              · simpa only [hHeaderIdentity] using hBlockBytes
                            · scalar_tac
              · simp only [if_neg hFloor]
                step
                step with decode_station_runs_row_bytes
                  (hPos := hCursor) (hRuns := hRunsCapacity)
                rcases x with ⟨rb, decodedRuns⟩
                cases rb with
                | Refused error =>
                    simp only at x_post ⊢
                    step* +splitMatch
                    all_goals simp_all [ActiveFrameState, SemanticFrameState,
                      ActiveWireState]
                    all_goals scalar_tac
                | Advanced newPos newBudget =>
                    simp only at x_post ⊢
                    rcases x_post with
                      ⟨block, canonical, hDecodedRuns, hMonotone, hNewPos,
                        hCapacity, hLength, hBudget, hBlockBytes⟩
                    step* +splitMatch
                    apply And.intro
                    · exact hNewPos
                    · apply And.intro
                      · scalar_tac
                      · apply And.intro
                        · intro _
                          constructor
                          · have hPushed :
                                x.length = nextStations.length + 1 := by
                              simp [x_post]
                            have hAtHeader : x.length ≤ nextPos.val := by
                              rw [hPushed]
                              omega
                            have hBeforeRuns : nextPos.val < headerPos.val := by
                              rw [hHeaderPos]
                              omega
                            have hStartMonotone :
                                headerPos.val ≤ newPos.val := by
                              rw [← hHeaderIdentity]
                              exact hMonotone
                            exact (hAtHeader.trans_lt hBeforeRuns).trans_le
                              hStartMonotone
                          · exact hCapacity
                        · apply And.intro
                          · apply advance_active_frame_from_windows hCombined
                              canonical
                            · left
                              intro hZero
                              apply hFloor
                              scalar_tac
                            · intro frame hFramePrevious prior hPrior
                              rw [CanonicalFrame.lastStation_eq_of_mem_getLast
                                frame hPrior] at hFramePrevious
                              have hPriorStation :
                                  priorStation = prior.station :=
                                Option.some.inj
                                  (hPrevious.symm.trans hFramePrevious)
                              subst priorStation
                              scalar_tac
                            · intro prior hPrior
                              have hPriorStation : priorStation = prior :=
                                Option.some.inj (hPrevious.symm.trans hPrior)
                              subst priorStation
                              scalar_tac
                            · assumption
                            · exact hDecodedRuns
                            · exact hBudget
                            · exact hLength
                            · scalar_tac
                            · exact hHeaderBytes
                            · simpa only [hHeaderIdentity] using hBlockBytes
                          · scalar_tac
      · rw [if_neg hNone]
        refine ⟨hInv.1, ?_⟩
        intro hAccepted
        exact (hNone hAccepted).elim
    · have hDone : next.val = stationCount.val := by scalar_tac
      rw [if_neg hLoop]
      refine ⟨hInv.1, ?_⟩
      intro hNone
      rcases hInv.2.2.2 with ⟨semantic, wire⟩
      rcases semantic hNone with
        ⟨frame, hFrameStations, hFrameRuns, hFrameBudget, hFrameCount,
          _⟩
      rcases wire hNone with
        ⟨wireFrame, hWireStations, hWireRuns, _, hWireCount, hWireBytes,
          hWireAdmissible, _⟩
      constructor
      · refine ⟨frame, hFrameStations, hFrameRuns, ?_, ?_⟩
        · simpa [Nat.add_comm] using hFrameBudget
        · rw [hFrameCount, hDone]
      · refine ⟨wireFrame, hWireStations, hWireRuns, ?_, hWireBytes,
          hWireAdmissible⟩
        rw [← hWireCount, hDone]
  · simp only
    exact ⟨hPos, hCount, fun _ => ⟨hStations, hRuns⟩, hFrame⟩

end pure

/-! The outer-loop theorem reaches no generated external. -/

/-- info: 'pure.decode_prefix_with_budget_loop_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_loop_frame
