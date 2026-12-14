import Pure.FrameSupport
import Span.Grades

/-!
Station-indexed frame grades over accepted canonical decoder frames.

Aggregate codec observations are derived from the indexed rows. Station
identity and row shape therefore cannot drift from stored summary fields.
-/
open MinervaExtract

namespace pure

/-- One station's identity and canonical-row resource observations. -/
structure StationGrade where
  station : Nat
  row : RowGrade
deriving DecidableEq, Repr

namespace StationGrade

/-- Project one accepted station row without erasing station identity. -/
def ofStationRow (stationRow : CanonicalStationRow) : StationGrade where
  station := stationRow.station.val
  row := RowGrade.ofRow stationRow.row

@[simp]
theorem ofStationRow_station (stationRow : CanonicalStationRow) :
    (ofStationRow stationRow).station = stationRow.station.val := rfl

/-- The compact floor is the set-level floor of the station denotation. -/
theorem ofStationRow_floor (stationRow : CanonicalStationRow) :
    (ofStationRow stationRow).row.floor =
      MinervaOrder.FiniteSupport.floor stationRow.row.dots :=
  RowGrade.ofRow_floor_eq_support stationRow.canonical

/-- Exceptional cost is the set-level excess of the station denotation. -/
theorem ofStationRow_exceptions (stationRow : CanonicalStationRow) :
    (ofStationRow stationRow).row.exceptions =
      MinervaOrder.FiniteSupport.excess stationRow.row.dots :=
  RowGrade.ofRow_exceptions_eq_support stationRow.canonical

/-- The derived row total is the station denotation cardinality. -/
theorem ofStationRow_total (stationRow : CanonicalStationRow) :
    (ofStationRow stationRow).row.total = stationRow.row.dots.card :=
  RowGrade.total_ofRow stationRow.canonical

end StationGrade

/-- A whole-frame grade retaining its dynamic station index. -/
structure FrameGrade where
  rows : List StationGrade
deriving DecidableEq, Repr

/-- The fixed aggregate observed by the have-set codec budget. -/
structure CodecGrade where
  stations : Nat
  runs : Nat
  exceptions : Nat
deriving DecidableEq, Repr

namespace CodecGrade

@[ext]
theorem ext {left right : CodecGrade}
    (stations : left.stations = right.stations)
    (runs : left.runs = right.runs)
    (exceptions : left.exceptions = right.exceptions) :
    left = right := by
  cases left
  cases right
  simp_all

protected def zero : CodecGrade :=
  ⟨0, 0, 0⟩

protected def add (left right : CodecGrade) : CodecGrade :=
  ⟨left.stations + right.stations,
    left.runs + right.runs,
    left.exceptions + right.exceptions⟩

instance : Zero CodecGrade where
  zero := CodecGrade.zero

instance : Add CodecGrade where
  add := CodecGrade.add

instance : LE CodecGrade where
  le left right :=
    left.stations ≤ right.stations ∧
      left.runs ≤ right.runs ∧
      left.exceptions ≤ right.exceptions

instance : PartialOrder CodecGrade where
  le_refl grade := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans left middle right hlm hmr :=
    ⟨Nat.le_trans hlm.1 hmr.1,
      Nat.le_trans hlm.2.1 hmr.2.1,
      Nat.le_trans hlm.2.2 hmr.2.2⟩
  le_antisymm left right hlr hrl := by
    cases left with
    | mk leftStations leftRuns leftExceptions =>
      cases right with
      | mk rightStations rightRuns rightExceptions =>
        congr
        · exact Nat.le_antisymm hlr.1 hrl.1
        · exact Nat.le_antisymm hlr.2.1 hrl.2.1
        · exact Nat.le_antisymm hlr.2.2 hrl.2.2

instance : AddCommMonoid CodecGrade where
  zero := CodecGrade.zero
  add := CodecGrade.add
  zero_add grade := by
    cases grade
    change CodecGrade.add CodecGrade.zero _ = _
    simp [CodecGrade.zero, CodecGrade.add]
  add_zero grade := by
    cases grade
    change CodecGrade.add _ CodecGrade.zero = _
    simp [CodecGrade.zero, CodecGrade.add]
  add_assoc left middle right := by
    cases left
    cases middle
    cases right
    change CodecGrade.add (CodecGrade.add _ _) _ =
      CodecGrade.add _ (CodecGrade.add _ _)
    simp [CodecGrade.add, Nat.add_assoc]
  add_comm left right := by
    cases left
    cases right
    change CodecGrade.add _ _ = CodecGrade.add _ _
    simp [CodecGrade.add, Nat.add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

instance : IsOrderedAddMonoid CodecGrade where
  add_le_add_left left right ordered extra := by
    change CodecGrade.add left extra ≤ CodecGrade.add right extra
    exact ⟨Nat.add_le_add_right ordered.1 _,
      Nat.add_le_add_right ordered.2.1 _,
      Nat.add_le_add_right ordered.2.2 _⟩

@[simp]
theorem le_iff {left right : CodecGrade} :
    left ≤ right ↔
      left.stations ≤ right.stations ∧
        left.runs ≤ right.runs ∧
        left.exceptions ≤ right.exceptions :=
  Iff.rfl

/-- Assemble an aggregate merge bound from its coordinate obligations. -/
theorem le_add_of_components {output left right : CodecGrade}
    (stations : output.stations ≤ left.stations + right.stations)
    (runs : output.runs ≤ left.runs + right.runs)
    (exceptions : output.exceptions ≤ left.exceptions + right.exceptions) :
    output ≤ left + right :=
  ⟨stations, runs, exceptions⟩

end CodecGrade

namespace FrameSupport

/-- A realized row's grade excess is its station-local semantic excess. -/
theorem excessAt_ofFrame (frame : CanonicalFrame)
    {row : CanonicalStationRow} (rowMember : row ∈ frame.rows) :
    (ofFrame frame).excessAt row.station.val =
      CanonicalRows.Row.cost row.row.runs := by
  rw [excessAt, atStation_ofFrame frame rowMember]
  exact MinervaExtract.SupportGrade.excess_rowDots row.canonical

/-- A realized row's stored run count is its semantic component count. -/
theorem runCountAt_ofFrame (frame : CanonicalFrame)
    {row : CanonicalStationRow} (rowMember : row ∈ frame.rows) :
    (ofFrame frame).runCountAt row.station.val = row.row.runs.length := by
  rw [runCountAt, atStation_ofFrame frame rowMember]
  exact (RowGrade.ofRow_runs_eq_support row.canonical).symm

/-- A station observation exact on canonical rows sums over those rows exactly. -/
theorem sumAt_ofFrame (frame : CanonicalFrame)
    (value : Nat → Nat) (rowValue : CanonicalStationRow → Nat)
    (rowExact : ∀ row ∈ frame.rows,
      value row.station.val = rowValue row) :
    (∑ station ∈ (ofFrame frame).stationSupport, value station) =
      (frame.rows.map rowValue).sum := by
  rw [stationSupport_ofFrame,
    List.sum_toFinset value frame.station_values_nodup]
  simp only [List.map_map, Function.comp_def]
  have rowsExact :
      frame.rows.map (fun row => value row.station.val) =
        frame.rows.map rowValue :=
    List.map_congr_left rowExact
  exact congrArg List.sum rowsExact

/-- Summed station excess agrees with canonical-frame decoder charge. -/
theorem totalExcess_ofFrame (frame : CanonicalFrame) :
    (ofFrame frame).totalExcess = frame.cost := by
  simpa [totalExcess, CanonicalFrame.cost] using
    sumAt_ofFrame frame
      (fun station => (ofFrame frame).excessAt station)
      (fun row => CanonicalRows.Row.cost row.row.runs)
      (fun row rowMember => excessAt_ofFrame frame rowMember)

/-- Summed semantic components agree with canonical-frame run count. -/
theorem totalRuns_ofFrame (frame : CanonicalFrame) :
    (ofFrame frame).totalRuns =
      (frame.rows.map fun row => row.row.runs.length).sum := by
  simpa [totalRuns] using
    sumAt_ofFrame frame
      (fun station => (ofFrame frame).runCountAt station)
      (fun row => row.row.runs.length)
      (fun row rowMember => runCountAt_ofFrame frame rowMember)

end FrameSupport

namespace FrameGrade

/-- Project an accepted frame without erasing station identity. -/
def ofFrame (frame : CanonicalFrame) : FrameGrade where
  rows := frame.rows.map StationGrade.ofStationRow

/-- Realizable frame grades are exactly projections of canonical frames. -/
def Valid (grade : FrameGrade) : Prop :=
  ∃ frame : CanonicalFrame, ofFrame frame = grade

/-- A realizable frame grade carries its canonical-frame witness. -/
abbrev ValidGrade := {grade : FrameGrade // grade.Valid}

/-- Package an accepted canonical frame as a realizable grade. -/
def ofCanonicalFrame (frame : CanonicalFrame) : ValidGrade :=
  ⟨ofFrame frame, frame, rfl⟩

/-- Aggregate codec observations derived from the indexed rows. -/
def codec (grade : FrameGrade) : CodecGrade where
  stations := grade.rows.length
  runs := (grade.rows.map fun station => station.row.runs).sum
  exceptions := (grade.rows.map fun station => station.row.exceptions).sum

/-- Total denoted dots across the station-indexed rows. -/
def total (grade : FrameGrade) : Nat :=
  (grade.rows.map fun station => station.row.total).sum

/-- The frame grade's total is the tagged denotation cardinality. -/
theorem total_ofFrame (frame : CanonicalFrame) :
    (ofFrame frame).total = (FrameSupport.ofFrame frame).card := by
  change (ofFrame frame).total = frame.taggedDots.card
  rw [CanonicalFrame.taggedDots_card]
  simp [total, ofFrame, Function.comp_def,
    StationGrade.ofStationRow_total]

/-- Semantic-support equality determines the aggregate frame total. -/
theorem total_congr_support {left right : CanonicalFrame}
    (equalSupport : FrameSupport.ofFrame left = FrameSupport.ofFrame right) :
    (ofFrame left).total = (ofFrame right).total := by
  rw [total_ofFrame, total_ofFrame, equalSupport]

/-- Tagged-denotation equality determines the aggregate frame total. -/
theorem total_congr_taggedDots {left right : CanonicalFrame}
    (equalDots : left.taggedDots = right.taggedDots) :
    (ofFrame left).total = (ofFrame right).total := by
  apply total_congr_support
  apply FrameSupport.ext
  simpa using equalDots

/-- Semantic merge and intersection balance exact aggregate totals. -/
theorem merge_intersection_total_balance (left right : CanonicalFrame) :
    (FrameSupport.merge (FrameSupport.ofFrame left)
          (FrameSupport.ofFrame right)).card +
        (FrameSupport.intersection (FrameSupport.ofFrame left)
          (FrameSupport.ofFrame right)).card =
      (ofFrame left).total + (ofFrame right).total := by
  rw [total_ofFrame, total_ofFrame]
  exact FrameSupport.card_merge_add_card_intersection
    (FrameSupport.ofFrame left) (FrameSupport.ofFrame right)

/-- Station-indexed floors are exact denotation floors. -/
theorem ofFrame_floors (frame : CanonicalFrame) :
    (ofFrame frame).rows.map (fun station =>
      (station.station, station.row.floor)) =
    frame.rows.map fun stationRow =>
      (stationRow.station.val,
        MinervaOrder.FiniteSupport.floor stationRow.row.dots) := by
  simp [ofFrame, Function.comp_def, StationGrade.ofStationRow_floor]

/-- Station-indexed exceptions are exact denotation excesses. -/
theorem ofFrame_excesses (frame : CanonicalFrame) :
    (ofFrame frame).rows.map (fun station =>
      (station.station, station.row.exceptions)) =
    frame.rows.map fun stationRow =>
      (stationRow.station.val,
        MinervaOrder.FiniteSupport.excess stationRow.row.dots) := by
  simp [ofFrame, Function.comp_def, StationGrade.ofStationRow_exceptions]

/-- Station-indexed totals are exact row-denotation cardinalities. -/
theorem ofFrame_totals (frame : CanonicalFrame) :
    (ofFrame frame).rows.map (fun station =>
      (station.station, station.row.total)) =
    frame.rows.map fun stationRow =>
      (stationRow.station.val, stationRow.row.dots.card) := by
  simp [ofFrame, Function.comp_def, StationGrade.ofStationRow_total]

@[simp]
theorem ofFrame_stations (frame : CanonicalFrame) :
    (ofFrame frame).codec.stations = frame.rows.length := by
  simp [ofFrame, codec]

@[simp]
theorem ofFrame_runs (frame : CanonicalFrame) :
    (ofFrame frame).codec.runs =
      (frame.rows.map fun station => station.row.runs.length).sum := by
  simp [ofFrame, codec, StationGrade.ofStationRow, RowGrade.ofRow,
    Function.comp_def]

@[simp]
theorem ofFrame_exceptions (frame : CanonicalFrame) :
    (ofFrame frame).codec.exceptions = frame.cost := by
  simp [ofFrame, codec, StationGrade.ofStationRow, RowGrade.ofRow,
    CanonicalFrame.cost, Function.comp_def]

/-- Station count agrees between the exact grade and tagged support. -/
theorem codec_stations_eq_support (frame : CanonicalFrame) :
    (ofFrame frame).codec.stations =
      (FrameSupport.ofFrame frame).stationCount := by
  rw [ofFrame_stations, FrameSupport.stationCount_ofFrame]

/-- Exception charge agrees between the exact grade and tagged support. -/
theorem codec_exceptions_eq_support (frame : CanonicalFrame) :
    (ofFrame frame).codec.exceptions =
      (FrameSupport.ofFrame frame).totalExcess := by
  rw [ofFrame_exceptions, FrameSupport.totalExcess_ofFrame]

/-- Run count agrees between the exact grade and tagged support. -/
theorem codec_runs_eq_support (frame : CanonicalFrame) :
    (ofFrame frame).codec.runs =
      (FrameSupport.ofFrame frame).totalRuns := by
  rw [ofFrame_runs, FrameSupport.totalRuns_ofFrame]

/-- Tagged denotation determines every aggregate codec observation. -/
theorem codec_congr_support {left right : CanonicalFrame}
    (equalSupport : FrameSupport.ofFrame left = FrameSupport.ofFrame right) :
    (ofFrame left).codec = (ofFrame right).codec := by
  ext
  · rw [codec_stations_eq_support, codec_stations_eq_support, equalSupport]
  · rw [codec_runs_eq_support, codec_runs_eq_support, equalSupport]
  · rw [codec_exceptions_eq_support, codec_exceptions_eq_support, equalSupport]

/-- Semantic support union majorizes every canonical output codec grade. -/
theorem codec_le_add_of_support_merge {output left right : CanonicalFrame}
    (supportMerge : FrameSupport.ofFrame output =
      FrameSupport.merge (FrameSupport.ofFrame left)
        (FrameSupport.ofFrame right)) :
    (ofFrame output).codec ≤ (ofFrame left).codec + (ofFrame right).codec := by
  apply CodecGrade.le_add_of_components
  · rw [codec_stations_eq_support, codec_stations_eq_support,
      codec_stations_eq_support, supportMerge]
    exact FrameSupport.stationCount_merge_le
      (FrameSupport.ofFrame left) (FrameSupport.ofFrame right)
  · rw [codec_runs_eq_support, codec_runs_eq_support,
      codec_runs_eq_support, supportMerge]
    exact FrameSupport.totalRuns_merge_le
      (FrameSupport.ofFrame left) (FrameSupport.ofFrame right)
  · rw [codec_exceptions_eq_support, codec_exceptions_eq_support,
      codec_exceptions_eq_support, supportMerge]
    exact FrameSupport.totalExcess_merge_le
      (FrameSupport.ofFrame left) (FrameSupport.ofFrame right)

end FrameGrade
end pure

/-! Frame-grade projections add no axioms beyond the canonical carrier. -/

/-- info: 'pure.CodecGrade.ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.CodecGrade.ext

/-- info: 'pure.CodecGrade.ext_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.CodecGrade.ext_iff

/-- info: 'pure.CodecGrade.le_iff' does not depend on any axioms -/
#guard_msgs in #print axioms pure.CodecGrade.le_iff

/-- info: 'pure.CodecGrade.le_add_of_components' does not depend on any axioms -/
#guard_msgs in #print axioms pure.CodecGrade.le_add_of_components

/-- info: 'pure.FrameSupport.excessAt_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.excessAt_ofFrame

/-- info: 'pure.FrameSupport.runCountAt_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.runCountAt_ofFrame

/-- info: 'pure.FrameSupport.sumAt_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.sumAt_ofFrame

/-- info: 'pure.FrameSupport.totalExcess_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.totalExcess_ofFrame

/-- info: 'pure.FrameSupport.totalRuns_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameSupport.totalRuns_ofFrame

/-- info: 'pure.StationGrade.ofStationRow_station' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.StationGrade.ofStationRow_station

/-- info: 'pure.StationGrade.ofStationRow_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.StationGrade.ofStationRow_floor

/-- info: 'pure.StationGrade.ofStationRow_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.StationGrade.ofStationRow_exceptions

/-- info: 'pure.StationGrade.ofStationRow_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.StationGrade.ofStationRow_total

/-- info: 'pure.FrameGrade.ofFrame_stations' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.FrameGrade.ofFrame_stations

/-- info: 'pure.FrameGrade.total_ofFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.total_ofFrame

/-- info: 'pure.FrameGrade.total_congr_taggedDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.total_congr_taggedDots

/-- info: 'pure.FrameGrade.total_congr_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.total_congr_support

/-- info: 'pure.FrameGrade.merge_intersection_total_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.FrameGrade.merge_intersection_total_balance

/-- info: 'pure.FrameGrade.ofFrame_floors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.ofFrame_floors

/-- info: 'pure.FrameGrade.ofFrame_excesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.ofFrame_excesses

/-- info: 'pure.FrameGrade.ofFrame_totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.ofFrame_totals

/-- info: 'pure.FrameGrade.ofFrame_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.FrameGrade.ofFrame_runs

/-- info: 'pure.FrameGrade.ofFrame_exceptions' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.FrameGrade.ofFrame_exceptions

/-- info: 'pure.FrameGrade.codec_stations_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.codec_stations_eq_support

/-- info: 'pure.FrameGrade.codec_exceptions_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.codec_exceptions_eq_support

/-- info: 'pure.FrameGrade.codec_runs_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.codec_runs_eq_support

/-- info: 'pure.FrameGrade.codec_congr_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.codec_congr_support

/-- info: 'pure.FrameGrade.codec_le_add_of_support_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.FrameGrade.codec_le_add_of_support_merge
