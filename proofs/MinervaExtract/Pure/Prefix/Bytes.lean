/- Accepted-byte invariants for the generated have-set prefix loops. -/
import Pure.Bytes
import Pure.Encoder
import Pure.Rows

open Aeneas Aeneas.Std Result

namespace pure

/-- A V1 frame header is exactly its version byte and station-count window. -/
theorem v1_header_bytes_iff
    (bytes : Slice Std.U8) (stationCount : Std.U32)
    (within : 5 ≤ bytes.length) :
    bytes.val.take 5 =
        HAVE_SET_WIRE_V1 ::
          (core.num.U32.to_be_bytes stationCount).val ↔
      bytes.val.take 1 = [HAVE_SET_WIRE_V1] ∧
        core.num.U32.to_be_bytes stationCount =
          u32BytesAt bytes 1#usize := by
  have countWithin : (1#usize).val + 4 ≤ bytes.length := by
    simpa using within
  constructor
  · intro header
    have first := congrArg (List.take 1) header
    have firstExact : bytes.val.take 1 = [HAVE_SET_WIRE_V1] := by
      simpa [List.take_take] using first
    refine ⟨firstExact, ?_⟩
    apply Subtype.ext
    have prefixExact : bytes.val.take 5 =
        bytes.val.take 1 ++ (u32BytesAt bytes 1#usize).val := by
      simpa using take_add_u32BytesAt bytes 1#usize countWithin
    rw [header, firstExact] at prefixExact
    simpa using prefixExact
  · rintro ⟨firstExact, countExact⟩
    calc
      bytes.val.take 5 =
          bytes.val.take (1#usize).val ++
            (u32BytesAt bytes 1#usize).val := by
        simpa using take_add_u32BytesAt bytes 1#usize countWithin
      _ = HAVE_SET_WIRE_V1 ::
          (core.num.U32.to_be_bytes stationCount).val := by
        rw [show (1#usize).val = 1 by rfl, firstExact, ← countExact]
        rfl

/-- Three successful word reads determine one canonical station header. -/
theorem station_header_bytes
    (bytes : Slice Std.U8) (pos after4 after12 : Std.Usize)
    (station : Std.U32) (floor : Std.U64) (runCount : Std.U32)
    (hRoom : pos.val + 16 ≤ bytes.length)
    (hAfter4 : after4.val = pos.val + 4)
    (hAfter12 : after12.val = pos.val + 12)
    (hStation : core.num.U32.to_be_bytes station = u32BytesAt bytes pos)
    (hFloor : core.num.U64.to_be_bytes floor = u64BytesAt bytes after4)
    (hRunCount : core.num.U32.to_be_bytes runCount =
      u32BytesAt bytes after12) :
    bytes.val.take (pos.val + 16) =
      bytes.val.take pos.val ++
        encodedStationHeaderBytes station floor runCount := by
  have room4 : pos.val + 4 ≤ bytes.length := by omega
  have roomFloor : after4.val + 8 ≤ bytes.length := by omega
  have roomCount : after12.val + 4 ≤ bytes.length := by
    rw [hAfter12]
    omega
  have prefixFloor : bytes.val.take after12.val =
      bytes.val.take after4.val ++ (u64BytesAt bytes after4).val := by
    calc
      bytes.val.take after12.val =
          bytes.val.take (after4.val + 8) := by
        congr 1
        omega
      _ = bytes.val.take after4.val ++ (u64BytesAt bytes after4).val :=
        take_add_u64BytesAt bytes after4 roomFloor
  have prefixStation : bytes.val.take after4.val =
      bytes.val.take pos.val ++ (u32BytesAt bytes pos).val := by
    calc
      bytes.val.take after4.val = bytes.val.take (pos.val + 4) := by
        rw [hAfter4]
      _ = bytes.val.take pos.val ++ (u32BytesAt bytes pos).val :=
        take_add_u32BytesAt bytes pos room4
  calc
    bytes.val.take (pos.val + 16) =
        bytes.val.take (after12.val + 4) := by rw [hAfter12]
    _ = bytes.val.take after12.val ++ (u32BytesAt bytes after12).val :=
      take_add_u32BytesAt bytes after12 roomCount
    _ = (bytes.val.take after4.val ++ (u64BytesAt bytes after4).val) ++
        (u32BytesAt bytes after12).val := by
      rw [prefixFloor]
    _ = ((bytes.val.take pos.val ++ (u32BytesAt bytes pos).val) ++
          (u64BytesAt bytes after4).val) ++
        (u32BytesAt bytes after12).val := by
      rw [prefixStation]
    _ = bytes.val.take pos.val ++
        encodedStationHeaderBytes station floor runCount := by
      rw [← hStation, ← hFloor, ← hRunCount]
      simp [encodedStationHeaderBytes, List.append_assoc]

/-- Every accepted run consumes exactly its canonical two-word spelling. -/
theorem decode_run_bytes
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (minStart : Option Std.U64) (dotBudget : Std.U64)
    (hPos : pos.val ≤ bytes.length) :
    decode_run bytes pos station minStart dotBudget ⦃ result =>
      match result with
      | .Advanced newPos _ _ start len =>
          newPos.val ≤ bytes.length ∧
            newPos.val = pos.val + 16 ∧
            bytes.val.take newPos.val =
              bytes.val.take pos.val ++ encodedRunBytes (station, start, len)
      | .Refused _ => True ⦄ := by
  unfold decode_run
  step
  split
  · step*
  · rename_i enough
    have room16 : pos.val + 16 ≤ bytes.length := by
      rw [run_len_eq] at enough
      scalar_tac
    have room8 : pos.val + 8 ≤ bytes.length := by omega
    step with be_u64_bytes
    step
    have afterStartEq : i2.val = pos.val + 8 := by scalar_tac
    have roomSecond : i2.val + 8 ≤ bytes.length := by omega
    step with be_u64_bytes
    have acceptedBytes :
        bytes.val.take (pos.val + 16) =
          bytes.val.take pos.val ++ encodedRunBytes (station, start, len) := by
      calc
        bytes.val.take (pos.val + 16) =
            bytes.val.take (i2.val + 8) := by rw [afterStartEq]
        _ = bytes.val.take i2.val ++ (u64BytesAt bytes i2).val :=
          take_add_u64BytesAt bytes i2 roomSecond
        _ = (bytes.val.take pos.val ++ (u64BytesAt bytes pos).val) ++
            (u64BytesAt bytes i2).val := by
          rw [afterStartEq, take_add_u64BytesAt bytes pos room8]
        _ = bytes.val.take pos.val ++ encodedRunBytes (station, start, len) := by
          rw [← start_post, ← len_post]
          simp [encodedRunBytes, List.append_assoc]
    step* +splitIte +splitMatch
    all_goals simp only [run_len_eq, core.num.U64.MAX, Std.U64.rMax,
      Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at *
    all_goals try scalar_tac

/-- Byte and cursor state retained by the generated run-count loop. -/
def StationLoopBytes (bytes : Slice Std.U8) (runCount : Std.U32)
    (base : List FlatRun) (startPos : Std.Usize)
    (runs : alloc.vec.Vec FlatRun) (pos : Std.Usize) (r : Std.U32) : Prop :=
  ∃ block,
    runs.val = base ++ block ∧
      startPos.val ≤ pos.val ∧
      pos.val ≤ bytes.length ∧
      runs.length < pos.val ∧
      r.val ≤ runCount.val ∧
      bytes.val.take pos.val =
        bytes.val.take startPos.val ++ encodedRuns block

/-- The counted run loop appends exactly the canonical bytes of the flat
    records it accepts, including when a later iteration refuses. -/
theorem decode_station_runs_loop_bytes
    (bytes : Slice Std.U8) (station runCount : Std.U32)
    (runs : alloc.vec.Vec FlatRun) (pos : Std.Usize)
    (dotBudget : Std.U64) (minStart : Option Std.U64)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val) :
    decode_station_runs_loop bytes station runCount runs pos dotBudget
      minStart 0#u32 none ⦃ newRuns newPos _newBudget _refusal =>
        ∃ block,
          newRuns.val = runs.val ++ block ∧
            pos.val ≤ newPos.val ∧
            newPos.val ≤ bytes.length ∧
            newRuns.length < newPos.val ∧
            bytes.val.take newPos.val =
              bytes.val.take pos.val ++ encodedRuns block ⦄ := by
  unfold decode_station_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, next, _) => runCount.val - next.val)
    (inv := fun (nextRuns, nextPos, _, _, next, _) =>
      StationLoopBytes bytes runCount runs.val pos nextRuns nextPos next)
    (post := fun (nextRuns, nextPos, _, _) =>
      ∃ block,
        nextRuns.val = runs.val ++ block ∧
          pos.val ≤ nextPos.val ∧
          nextPos.val ≤ bytes.length ∧
          nextRuns.length < nextPos.val ∧
          bytes.val.take nextPos.val =
            bytes.val.take pos.val ++ encodedRuns block)
    (body := fun (nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal) =>
      decode_station_runs_loop.body bytes station runCount nextRuns nextPos
        nextBudget nextMin next nextRefusal)
    (x := (runs, pos, dotBudget, minStart, 0#u32, none))
  · intro state invariant
    rcases state with
      ⟨nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal⟩
    simp only at invariant
    unfold decode_station_runs_loop.body
    simp only
    split
    · split
      · rcases invariant with
          ⟨block, runsEq, cursorMono, cursorBound, capacity, countBound,
            bytesEq⟩
        step with decode_run_bytes
        cases rs with
        | Advanced newPos newBudget newMin start len =>
          simp only at rs_post ⊢
          step
          step
          apply And.intro
          · refine ⟨block ++ [(station, start, len)], ?_, ?_, rs_post.1,
              ?_, ?_, ?_⟩
            · rw [pos1, runsEq, List.append_assoc]
            · omega
            · change runs1.val.length < newPos.val
              rw [pos1, List.length_append, List.length_singleton]
              change nextRuns.val.length < nextPos.val at capacity
              omega
            · scalar_tac
            · rw [encodedRuns_append]
              simp only [encodedRuns, List.append_nil]
              rw [rs_post.2.2, bytesEq, List.append_assoc]
          · scalar_tac
        | Refused error =>
          simp only at rs_post ⊢
          step
          constructor
          · exact ⟨block, runsEq, cursorMono, cursorBound, capacity,
              by scalar_tac, bytesEq⟩
          · scalar_tac
      · rcases invariant with
          ⟨block, runsEq, cursorMono, cursorBound, capacity, _, bytesEq⟩
        exact ⟨block, runsEq, cursorMono, cursorBound, capacity, bytesEq⟩
    · rcases invariant with
        ⟨block, runsEq, cursorMono, cursorBound, capacity, _, bytesEq⟩
      exact ⟨block, runsEq, cursorMono, cursorBound, capacity, bytesEq⟩
  · exact ⟨[], by simp, Nat.le_refl _, hPos, hRuns, by scalar_tac,
      by simp [encodedRuns]⟩

/-- Project the run loop's byte invariant through the generated refusal
    wrapper. -/
theorem station_finish_bytes
    (bytes : Slice Std.U8) (base : alloc.vec.Vec FlatRun)
    (startPos : Std.Usize) (newRuns : alloc.vec.Vec FlatRun)
    (newPos : Std.Usize) (newBudget : Std.U64)
    (refusal : Option PureDecodeError)
    (state :
      ∃ block,
        newRuns.val = base.val ++ block ∧
          startPos.val ≤ newPos.val ∧
          newPos.val ≤ bytes.length ∧
          newRuns.length < newPos.val ∧
          bytes.val.take newPos.val =
            bytes.val.take startPos.val ++ encodedRuns block) :
    (match refusal with
      | none => ok (RunBlock.Advanced newPos newBudget, newRuns)
      | some error => ok (RunBlock.Refused error, newRuns)) ⦃
        blockResult outputRuns =>
          match blockResult with
          | .Advanced outputPos _ =>
              ∃ block,
                outputRuns.val = base.val ++ block ∧
                  startPos.val ≤ outputPos.val ∧
                  outputPos.val ≤ bytes.length ∧
                  outputRuns.length < outputPos.val ∧
                  bytes.val.take outputPos.val =
                    bytes.val.take startPos.val ++ encodedRuns block
          | .Refused _ => True ⦄ := by
  cases hRefusal : refusal <;>
    simp_all [WP.spec, WP.theta, WP.wp_return, WP.uncurry']

/-- Every accepted station run block consumes exactly the canonical bytes of
    the records appended to the flat run vector. -/
theorem decode_station_runs_bytes
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) (dotBudget : Std.U64)
    (runs : alloc.vec.Vec FlatRun)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val) :
    decode_station_runs bytes pos station floor runCount dotBudget runs ⦃
      blockResult newRuns =>
        match blockResult with
        | .Advanced newPos _ =>
            ∃ block,
              newRuns.val = runs.val ++ block ∧
                pos.val ≤ newPos.val ∧
                newPos.val ≤ bytes.length ∧
                newRuns.length < newPos.val ∧
                bytes.val.take newPos.val =
                  bytes.val.take pos.val ++ encodedRuns block
        | .Refused _ => True ⦄ := by
  unfold decode_station_runs
  step by simp [core.num.U64.MAX, Std.U64.rMax]
  split
  · step with decode_station_runs_loop_bytes
    apply station_finish_bytes
    simp_all
  · step by
      simp [Std.U64.rMax, Std.U64.max, Std.U64.numBits] at *
      scalar_tac
    step with decode_station_runs_loop_bytes
    apply station_finish_bytes
    simp_all

/-- Successful station decoding exposes canonical row facts and exact bytes
    in one deterministic postcondition. -/
theorem decode_station_runs_row_bytes
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) (dotBudget : Std.U64)
    (runs : alloc.vec.Vec FlatRun)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val) :
    decode_station_runs bytes pos station floor runCount dotBudget runs ⦃
      blockResult newRuns =>
        match blockResult with
        | .Advanced newPos newBudget =>
            ∃ block,
              ∃ _canonical : CanonicalBlock station floor block,
                newRuns.val = runs.val ++ block ∧
                  pos.val ≤ newPos.val ∧
                  newPos.val ≤ bytes.length ∧
                  newRuns.length < newPos.val ∧
                  block.length = runCount.val ∧
                  newBudget.val + blockCost block = dotBudget.val ∧
                  bytes.val.take newPos.val =
                    bytes.val.take pos.val ++ encodedRuns block
        | .Refused _ => True ⦄ := by
  have format := decode_station_runs_row_format bytes pos station floor
    runCount dotBudget runs hPos hRuns
  have spelling := decode_station_runs_bytes bytes pos station floor runCount
    dotBudget runs hPos hRuns
  apply WP.spec_mono (MinervaExtract.ResultModel.spec_and format spelling)
  rintro ⟨blockResult, newRuns⟩ state
  cases blockResult with
  | Refused => trivial
  | Advanced newPos newBudget =>
      rcases state with ⟨format, spelling⟩
      rcases format with
        ⟨formatBlock, canonical, hFormatRuns, hMonotone, hBound, hCapacity,
          hCount, hBudget, _⟩
      rcases spelling with
        ⟨byteBlock, hByteRuns, _, _, _, hBytes⟩
      have blockEq : formatBlock = byteBlock := by
        exact List.append_cancel_left (hFormatRuns.symm.trans hByteRuns)
      subst byteBlock
      exact ⟨formatBlock, canonical, hFormatRuns, hMonotone, hBound,
        hCapacity, hCount, hBudget, hBytes⟩

end pure

/-! Accepted run bytes reach no generated external. -/

/-- info: 'pure.v1_header_bytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.v1_header_bytes_iff

/-- info: 'pure.station_header_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.station_header_bytes

/-- info: 'pure.decode_run_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_run_bytes

/-- info: 'pure.decode_station_runs_loop_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_loop_bytes

/-- info: 'pure.station_finish_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.station_finish_bytes

/-- info: 'pure.decode_station_runs_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_bytes

/-- info: 'pure.decode_station_runs_row_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_row_bytes
