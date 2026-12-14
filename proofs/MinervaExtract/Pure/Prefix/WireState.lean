/- Wire-aligned state for the generated outer station loop. -/
import Pure.Prefix.Bytes

open Aeneas Aeneas.Std Result

namespace pure

/-- One accepted raw station block with its local canonical witness. -/
structure WireStationBlock where
  station : Std.U32
  floor : Std.U64
  runs : List FlatRun
  canonical : CanonicalBlock station floor runs
  inhabited : floor.val ≠ 0 ∨ runs ≠ []

namespace WireStationBlock

/-- The raw station-vector entry represented by the block. -/
def header (block : WireStationBlock) : Std.U32 × Std.U64 :=
  (block.station, block.floor)

/-- The canonical bytes represented by the block. -/
def bytes (block : WireStationBlock) : List Std.U8 :=
  encodedStationHeaderBytes block.station block.floor
      (countWord block.runs.length) ++
    encodedRuns block.runs

end WireStationBlock

/-- A raw frame whose station order is structural. -/
structure WireFrame where
  blocks : List WireStationBlock
  ordered : blocks.Pairwise fun left right =>
    left.station.val < right.station.val

namespace WireFrame

/-- Every structural count has an exact V1 `u32` spelling. -/
def CountAdmissible (frame : WireFrame) : Prop :=
  frame.blocks.length ≤ Std.U32.max ∧
    ∀ block ∈ frame.blocks, block.runs.length ≤ Std.U32.max

/-- Flat station headers represented by the frame. -/
def headers (frame : WireFrame) : List (Std.U32 × Std.U64) :=
  frame.blocks.map WireStationBlock.header

/-- Flat run records represented by the frame. -/
def runs (frame : WireFrame) : List FlatRun :=
  frame.blocks.flatMap WireStationBlock.runs

/-- Canonical station bytes represented by the frame. -/
def bytes (frame : WireFrame) : List Std.U8 :=
  frame.blocks.flatMap WireStationBlock.bytes

/-- The last accepted station. -/
def lastStation (frame : WireFrame) : Option Std.U32 :=
  frame.blocks.getLast?.map WireStationBlock.station

/-- The empty raw frame. -/
def empty : WireFrame := ⟨[], by simp⟩

/-- Append one block whose station follows every existing block. -/
def append (frame : WireFrame) (block : WireStationBlock)
    (after : ∀ prior ∈ frame.blocks,
      prior.station.val < block.station.val) : WireFrame where
  blocks := frame.blocks ++ [block]
  ordered := by
    rw [List.pairwise_append]
    exact ⟨frame.ordered, by simp, by simpa using after⟩

@[simp]
private theorem empty_headers : empty.headers = [] := rfl

@[simp]
private theorem empty_runs : empty.runs = [] := rfl

@[simp]
private theorem empty_bytes : empty.bytes = [] := rfl

@[simp]
private theorem empty_lastStation : empty.lastStation = none := rfl

@[simp]
private theorem append_headers (frame : WireFrame) (block : WireStationBlock)
    (after) :
    (frame.append block after).headers = frame.headers ++ [block.header] := by
  simp [append, headers]

@[simp]
private theorem append_runs (frame : WireFrame) (block : WireStationBlock)
    (after) :
    (frame.append block after).runs = frame.runs ++ block.runs := by
  simp [append, runs]

@[simp]
private theorem append_bytes (frame : WireFrame) (block : WireStationBlock)
    (after) :
    (frame.append block after).bytes = frame.bytes ++ block.bytes := by
  simp [append, bytes]

@[simp]
private theorem append_lastStation (frame : WireFrame) (block : WireStationBlock)
    (after) :
    (frame.append block after).lastStation = some block.station := by
  simp [append, lastStation]

private theorem runLength_zero_of_blocks
    (station : Std.U32) (blocks : List WireStationBlock)
    (different : ∀ block ∈ blocks, block.station ≠ station) :
    stationRunLength station
      (blocks.flatMap WireStationBlock.runs) = 0 := by
  apply stationRunLength_zero_of_all_different
  intro run runMember
  rw [List.mem_flatMap] at runMember
  obtain ⟨block, blockMember, runMember⟩ := runMember
  have runStation := (block.canonical.1 run runMember).1
  exact fun equal =>
    different block blockMember (runStation.symm.trans equal)

/-- The flat encoder spelling agrees with the structural block spelling. -/
theorem encodedStations_eq (frame : WireFrame) :
    encodedStations frame.headers frame.runs = frame.bytes := by
  rcases frame with ⟨blocks, ordered⟩
  induction blocks with
  | nil => rfl
  | cons block rest induction =>
      simp only [List.pairwise_cons] at ordered
      let restFrame : WireFrame := ⟨rest, ordered.2⟩
      have different : ∀ member ∈ rest,
          member.station ≠ block.station := by
        intro member hMember equality
        have strictlyAfter := ordered.1 member hMember
        rw [equality] at strictlyAfter
        omega
      have suffixZero :=
        runLength_zero_of_blocks block.station rest different
      have countExact : stationRunLength block.station
          (block.runs ++ rest.flatMap WireStationBlock.runs) =
          block.runs.length := by
        simpa [suffixZero] using
          stationRunLength_append_of_all_same block.station block.runs
            (rest.flatMap WireStationBlock.runs)
            (fun run runMember => (block.canonical.1 run runMember).1)
      have restExact : encodedStations restFrame.headers restFrame.runs =
          restFrame.bytes := induction ordered.2
      have restExact' : encodedStations restFrame.headers
          (rest.flatMap WireStationBlock.runs) = restFrame.bytes := by
        simpa [runs, restFrame] using restExact
      change encodedStations
          (block.header :: restFrame.headers)
          (block.runs ++ restFrame.runs) =
        block.bytes ++ restFrame.bytes
      simp only [encodedStations]
      change encodedStationBytes block.station block.floor
          (block.runs ++ rest.flatMap WireStationBlock.runs) ++
        encodedStations restFrame.headers
          ((block.runs ++ rest.flatMap WireStationBlock.runs).drop
            (stationRunLength block.station
              (block.runs ++ rest.flatMap WireStationBlock.runs))) =
        block.bytes ++ restFrame.bytes
      rw [countExact]
      simp only [List.drop_left]
      rw [restExact']
      simp [encodedStationBytes, WireStationBlock.bytes, countExact,
        List.append_assoc]

end WireFrame

/-- Exact wire state retained while the outer decoder has not refused. -/
def ActiveWireState (bytes : Slice Std.U8) (framePrefix : List Std.U8)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (pos : Std.Usize) (count : Std.U32)
    (refusal : Option PureDecodeError) : Prop :=
  refusal.isNone = true →
    ∃ frame : WireFrame,
      stations.val = frame.headers ∧
        runs.val = frame.runs ∧
        previous = frame.lastStation ∧
        count.val = frame.blocks.length ∧
        bytes.val.take pos.val = framePrefix ++ frame.bytes ∧
        frame.CountAdmissible ∧
        ∀ block ∈ frame.blocks, ∀ prior,
          previous = some prior → block.station.val ≤ prior.val

namespace ActiveWireState

/-- One accepted station extends the raw frame and its exact byte spelling. -/
theorem advance
    (bytes : Slice Std.U8) (framePrefix : List Std.U8)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (pos : Std.Usize) (count : Std.U32)
    (active : ActiveWireState bytes framePrefix stations runs previous pos count none)
    {station : Std.U32} {floor : Std.U64} {block : List FlatRun}
    (canonical : CanonicalBlock station floor block)
    (inhabited : floor.val ≠ 0 ∨ block ≠ [])
    (after : ∀ prior, previous = some prior → prior.val < station.val)
    (runCount : Std.U32) (newStations : alloc.vec.Vec (Std.U32 × Std.U64))
    (newRuns : alloc.vec.Vec FlatRun) (newPos : Std.Usize)
    (newCount : Std.U32)
    (hStations : newStations.val = stations.val ++ [(station, floor)])
    (hRuns : newRuns.val = runs.val ++ block)
    (hCount : block.length = runCount.val)
    (hNextCount : newCount.val = count.val + 1)
    (hBytes : bytes.val.take newPos.val =
      bytes.val.take pos.val ++
        encodedStationHeaderBytes station floor runCount ++
        encodedRuns block) :
    ActiveWireState bytes framePrefix newStations newRuns (some station) newPos
      newCount none := by
  intro _
  rcases active (by simp) with
    ⟨frame, hFrameStations, hFrameRuns, hPrevious, hFrameCount,
      hFrameBytes, hAdmissible, hUpper⟩
  let chunk : WireStationBlock :=
    ⟨station, floor, block, canonical, inhabited⟩
  have chunkBytes : chunk.bytes =
      encodedStationHeaderBytes station floor runCount ++
        encodedRuns block := by
    simp [chunk, WireStationBlock.bytes, hCount, countWord_u32]
  have follows : ∀ prior ∈ frame.blocks,
      prior.station.val < chunk.station.val := by
    intro prior hMember
    cases hPrev : previous with
    | none =>
        have noBlocks : frame.blocks = [] := by
          cases hBlocks : frame.blocks with
          | nil => rfl
          | cons head tail =>
              simp [WireFrame.lastStation, hBlocks, hPrev] at hPrevious
        simp [noBlocks] at hMember
    | some last =>
        have bound := hUpper prior hMember last hPrev
        have strict := after last hPrev
        simp only [chunk]
        omega
  let next := frame.append chunk follows
  refine ⟨next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [next, hStations, hFrameStations, chunk,
      WireStationBlock.header]
  · simp [next, hRuns, hFrameRuns, chunk]
  · simp [next, chunk]
  · rw [hNextCount, hFrameCount]
    simp [next, WireFrame.append]
  · rw [hBytes, hFrameBytes]
    change framePrefix ++ frame.bytes ++
        encodedStationHeaderBytes station floor runCount ++
          encodedRuns block =
      framePrefix ++ (frame.append chunk follows).bytes
    rw [WireFrame.append_bytes, chunkBytes]
    simp [List.append_assoc]
  · constructor
    · simp [next, WireFrame.append]
      scalar_tac
    · intro member hMember
      simp only [next, WireFrame.append, List.mem_append,
        List.mem_singleton] at hMember
      rcases hMember with hOld | rfl
      · exact hAdmissible.2 member hOld
      · simp [chunk, hCount]
        scalar_tac
  · intro member hMember prior hPrior
    simp only [next, WireFrame.append, List.mem_append,
      List.mem_singleton] at hMember
    rcases hMember with hOld | rfl
    · have := follows member hOld
      simp only [chunk] at this
      simp only [Option.some.injEq] at hPrior
      subst prior
      omega
    · simp only [Option.some.injEq] at hPrior
      subst prior
      simp [chunk]

end ActiveWireState

end pure

/-! The structural wire state reaches no generated external. -/

/-- info: 'pure.WireFrame.encodedStations_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.WireFrame.encodedStations_eq

/-- info: 'pure.ActiveWireState.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.ActiveWireState.advance
