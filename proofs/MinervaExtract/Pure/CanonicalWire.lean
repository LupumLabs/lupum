/- Canonical wire frames derived from typed semantic frames. -/
import Pure.Cost
import Pure.Prefix.WireState
import ListChain

open Aeneas Aeneas.Std
open MinervaExtract.CanonicalRows

namespace pure

namespace CanonicalStationRow

/-- Machine-word floor of a typed row. -/
def floorWord (row : CanonicalStationRow) : Std.U64 :=
  UScalar.ofNatCore row.row.floor.val (by
    have bound := row.row.floor.property
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at bound ⊢
    omega)

/-- Machine-word start of a typed residual run. -/
def runStartWord (run : Run Std.U64.max) : Std.U64 :=
  UScalar.ofNatCore run.toWire.start (by
    have valid := run.toWire_valid
    simp only [WireRun.Valid] at valid
    have bound := valid.2.2.1
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at bound ⊢
    omega)

/-- Machine-word length of a typed residual run. -/
def runLengthWord (run : Run Std.U64.max) : Std.U64 :=
  UScalar.ofNatCore run.toWire.len (by
    have valid := run.toWire_valid
    simp only [WireRun.Valid] at valid
    have startPositive := valid.1
    have startBound := valid.2.2.1
    have offsetBound := valid.2.2.2
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at *
    omega)

/-- Flat machine records of one typed row. -/
def wireRuns (row : CanonicalStationRow) : List FlatRun :=
  row.row.runs.map fun run =>
    (row.station, runStartWord run, runLengthWord run)

@[simp]
theorem floorWord_val (row : CanonicalStationRow) :
    (floorWord row).val = row.row.floor.val := by
  simp [floorWord]

@[simp]
theorem runStartWord_val (run : Run Std.U64.max) :
    (runStartWord run).val = run.toWire.start := by
  simp [runStartWord]

@[simp]
theorem runLengthWord_val (run : Run Std.U64.max) :
    (runLengthWord run).val = run.toWire.len := by
  simp [runLengthWord]

/-- A typed row's flat spelling satisfies the decoder's block invariant. -/
theorem wireRuns_canonical (row : CanonicalStationRow) :
    CanonicalBlock row.station (floorWord row) (wireRuns row) := by
  unfold CanonicalBlock
  constructor
  · intro flat member
    rw [wireRuns, List.mem_map] at member
    obtain ⟨run, _runMember, rfl⟩ := member
    refine ⟨rfl, ?_⟩
    simpa [wireRun] using run.toWire_valid
  · constructor
    · cases runsExact : row.row.runs with
      | nil => simp [wireRuns, runsExact]
      | cons run rest =>
          have first := row.canonical.1 run (by simp [runsExact])
          simpa [wireRuns, runsExact, Run.toWire] using first
    · apply MinervaExtract.ListChain.map
        (R := Run.Separated) (S := FlatRun.Separated)
        (fun run : Run Std.U64.max =>
          (row.station, runStartWord run, runLengthWord run))
      · intro left right separated
        simp only [FlatRun.Separated, runStartWord_val, runLengthWord_val]
        unfold Run.Separated at separated
        simp only [Run.toWire]
        have leftValid := left.property
        simp only [ClosedRun.Valid] at leftValid
        omega
      · exact row.canonical.2

/-- A typed row's machine spelling preserves its exact exceptional cost. -/
theorem wireRuns_cost (row : CanonicalStationRow) :
    blockCost (wireRuns row) = Row.cost row.row.runs := by
  unfold wireRuns blockCost
  rw [Row.cost_eq_sum]
  simp only [List.map_map, Function.comp_def, runLengthWord_val,
    Run.toWire_len]

/-- Raw decoder block represented by a typed row. -/
def wireBlock (row : CanonicalStationRow) (inhabited : row.Inhabited) :
    WireStationBlock where
  station := row.station
  floor := floorWord row
  runs := wireRuns row
  canonical := wireRuns_canonical row
  inhabited := by
    rcases inhabited with floorNonzero | runsNonempty
    · exact Or.inl (by simpa using floorNonzero)
    · exact Or.inr (by simpa [wireRuns] using runsNonempty)

end CanonicalStationRow

namespace CanonicalFrame

private theorem wireBlocks_pairwise
    (rows : List CanonicalStationRow)
    (inhabited : ∀ row ∈ rows, row.Inhabited)
    (ordered : rows.IsChain StationSeparated) :
    (rows.pmap
      (P := CanonicalStationRow.Inhabited)
      (fun row rowInhabited => row.wireBlock rowInhabited)
      inhabited).Pairwise fun left right =>
        left.station.val < right.station.val := by
  apply MinervaExtract.ListChain.pairwise
  apply MinervaExtract.ListChain.pmap
    (R := StationSeparated)
    (S := fun left right : WireStationBlock =>
      left.station.val < right.station.val)
  · intro left right _leftInhabited _rightInhabited separated
    exact separated
  · exact ordered

private theorem wireBlocks_headers
    (rows : List CanonicalStationRow)
    (inhabited : ∀ row ∈ rows, row.Inhabited) :
    (rows.pmap
      (P := CanonicalStationRow.Inhabited)
      (fun row rowInhabited => row.wireBlock rowInhabited)
      inhabited).map WireStationBlock.header =
        rows.map fun row => (row.station, row.floorWord) := by
  rw [List.map_pmap]
  calc
    rows.pmap
        (fun row rowInhabited =>
          WireStationBlock.header (row.wireBlock rowInhabited)) inhabited =
      rows.pmap (fun row _ => (row.station, row.floorWord)) inhabited := by
        apply List.pmap_congr_left
        intro row _ _ _
        rfl
    _ = rows.map (fun row => (row.station, row.floorWord)) :=
      List.pmap_eq_map _

private theorem wireBlocks_runs
    (rows : List CanonicalStationRow)
    (inhabited : ∀ row ∈ rows, row.Inhabited) :
    (rows.pmap
      (P := CanonicalStationRow.Inhabited)
      (fun row rowInhabited => row.wireBlock rowInhabited)
      inhabited).flatMap WireStationBlock.runs =
        rows.flatMap CanonicalStationRow.wireRuns := by
  simp only [List.flatMap_def, List.map_pmap]
  apply congrArg List.flatten
  calc
    rows.pmap
        (fun row rowInhabited =>
          WireStationBlock.runs (row.wireBlock rowInhabited)) inhabited =
      rows.pmap (fun row _ => row.wireRuns) inhabited := by
        apply List.pmap_congr_left
        intro row _ _ _
        rfl
    _ = rows.map CanonicalStationRow.wireRuns := List.pmap_eq_map _

/-- Raw canonical wire frame represented by a typed semantic frame. -/
def wireFrame (frame : CanonicalFrame) : WireFrame where
  blocks := frame.rows.pmap
    (P := CanonicalStationRow.Inhabited)
    (fun row inhabited => row.wireBlock inhabited)
    frame.inhabited
  ordered := wireBlocks_pairwise frame.rows frame.inhabited frame.ordered

/-- The raw frame has the typed frame's exact scalar headers. -/
theorem wireFrame_headers (frame : CanonicalFrame) :
    flatStationValues frame.wireFrame.headers = frame.headers := by
  rw [flatStationValues, WireFrame.headers, wireFrame,
    wireBlocks_headers frame.rows frame.inhabited]
  simp [headers]

/-- The raw frame has the typed frame's exact scalar run records. -/
theorem wireFrame_runs (frame : CanonicalFrame) :
    flatRunValues frame.wireFrame.runs = frame.flatRuns := by
  rw [WireFrame.runs, wireFrame,
    wireBlocks_runs frame.rows frame.inhabited]
  unfold flatRunValues flatRuns
  simp [CanonicalStationRow.wireRuns, List.map_flatMap,
    Function.comp_def]

/-- The raw frame has the typed frame's exact exceptional cost. -/
theorem wireFrame_cost (frame : CanonicalFrame) :
    blockCost frame.wireFrame.runs = frame.cost :=
  frame.blockCost_eq (wireFrame_runs frame)

/-- Canonical V1 bytes represented by a typed semantic frame. -/
def encodedBytes (frame : CanonicalFrame) : List Std.U8 :=
  HAVE_SET_WIRE_V1 ::
    (core.num.U32.to_be_bytes
      (countWord frame.wireFrame.blocks.length)).val ++
      frame.wireFrame.bytes

/-- A decoded vector refining a typed frame has that frame's exact V1 bytes. -/
theorem encodedFrameBytes_eq (decoded : PureDecoded) (frame : CanonicalFrame)
    (stations : flatStationValues decoded.stations.val = frame.headers)
    (runs : flatRunValues decoded.runs.val = frame.flatRuns) :
    encodedFrameBytes decoded = frame.encodedBytes := by
  have stationsExact : decoded.stations.val = frame.wireFrame.headers :=
    flatStationValues_injective
      (stations.trans (wireFrame_headers frame).symm)
  have runsExact : decoded.runs.val = frame.wireFrame.runs :=
    flatRunValues_injective (runs.trans (wireFrame_runs frame).symm)
  rw [encodedFrameBytes, stationsExact, runsExact,
    frame.wireFrame.encodedStations_eq]
  simp [encodedBytes, WireFrame.headers]

end CanonicalFrame

end pure

/-! Canonical wire construction is theorem-only. -/

/-- info: 'pure.CanonicalStationRow.floorWord_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalStationRow.floorWord_val

/-- info: 'pure.CanonicalStationRow.runStartWord_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalStationRow.runStartWord_val

/-- info: 'pure.CanonicalStationRow.runLengthWord_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalStationRow.runLengthWord_val

/-- info: 'pure.CanonicalStationRow.wireRuns_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalStationRow.wireRuns_cost

/-- info: 'pure.CanonicalFrame.wireFrame_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.wireFrame_headers

/-- info: 'pure.CanonicalFrame.wireFrame_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.wireFrame_runs

/-- info: 'pure.CanonicalStationRow.wireRuns_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalStationRow.wireRuns_canonical

/-- info: 'pure.CanonicalFrame.wireFrame_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.wireFrame_cost

/-- info: 'pure.CanonicalFrame.encodedFrameBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.encodedFrameBytes_eq
