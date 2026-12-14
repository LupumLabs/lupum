/- Typed whole-frame state for the generated flat decoder vectors. -/
import Pure.Rows
import ListChain

open Aeneas Aeneas.Std
open MinervaExtract.CanonicalRows

namespace pure

/-- Station order retained by an accepted frame. -/
def StationSeparated (left right : CanonicalStationRow) : Prop :=
  left.station.val < right.station.val

instance : Trans StationSeparated StationSeparated StationSeparated where
  trans leftBefore middleBefore := by
    unfold StationSeparated at *
    omega

/-- A canonical station must denote at least one dot. -/
def CanonicalStationRow.Inhabited (row : CanonicalStationRow) : Prop :=
  row.row.floor.val ≠ 0 ∨ row.row.runs ≠ []

/-- A whole decoded frame with local row proofs, nonempty stations, and strict
    station order carried in its type. -/
structure CanonicalFrame where
  rows : List CanonicalStationRow
  inhabited : ∀ row ∈ rows, row.Inhabited
  ordered : rows.IsChain StationSeparated

/-- Erase generated station scalars to the frame view. -/
def flatStationValues (stations : List (Std.U32 × Std.U64)) :
    List (Nat × Nat) :=
  stations.map fun station => (station.1.val, station.2.val)

/-- Erase generated run scalars to the frame view. -/
def flatRunValues (runs : List FlatRun) : List (Nat × Nat × Nat) :=
  runs.map fun run => (run.1.val, run.2.1.val, run.2.2.val)

/-- Scalar erasure is injective on station headers. -/
theorem flatStationValues_injective :
    Function.Injective flatStationValues := by
  apply List.map_injective_iff.mpr
  rintro ⟨station, floor⟩ ⟨otherStation, otherFloor⟩ equal
  simp only [Prod.mk.injEq] at equal ⊢
  exact ⟨UScalar.eq_of_val_eq equal.1,
    UScalar.eq_of_val_eq equal.2⟩

/-- Scalar erasure is injective on flat run records. -/
theorem flatRunValues_injective : Function.Injective flatRunValues := by
  apply List.map_injective_iff.mpr
  rintro ⟨station, start, length⟩ ⟨otherStation, otherStart, otherLength⟩ equal
  simp only [Prod.mk.injEq] at equal ⊢
  exact ⟨UScalar.eq_of_val_eq equal.1,
    UScalar.eq_of_val_eq equal.2.1,
    UScalar.eq_of_val_eq equal.2.2⟩

namespace CanonicalStationRow

/-- One row's dots tagged by station identity. -/
def taggedDots (row : CanonicalStationRow) :
    Finset (Nat × Nat) :=
  row.row.dots.image fun dot => (row.station.val, dot)

/-- A stored station row denotes at least one dot. -/
theorem dots_nonempty (row : CanonicalStationRow) (inhabited : row.Inhabited) :
    row.row.dots.Nonempty := by
  rcases inhabited with floorNonzero | runsNonempty
  · refine ⟨1, ?_⟩
    rw [Row.mem_dots_iff]
    exact ⟨by omega, Or.inl (Nat.one_le_iff_ne_zero.mpr floorNonzero)⟩
  · obtain ⟨run, runMember⟩ :=
      List.exists_mem_of_ne_nil row.row.runs runsNonempty
    refine ⟨run.val.lo, ?_⟩
    rw [Row.mem_dots_iff]
    exact ⟨run.property.1,
      Or.inr ⟨run, runMember, Nat.le_refl _, run.property.2.1⟩⟩

/-- A denoted row is inhabited in the structural frame sense. -/
theorem inhabited_of_dots_nonempty (row : CanonicalStationRow)
    (nonempty : row.row.dots.Nonempty) : row.Inhabited := by
  by_cases floorZero : row.row.floor.val = 0
  · right
    intro runsEmpty
    obtain ⟨dot, member⟩ := nonempty
    rw [Row.mem_dots_iff] at member
    rcases member.2 with prefixMember | ⟨run, runMember, _, _⟩
    · have positive := member.1
      omega
    · simp [runsEmpty] at runMember
  · exact Or.inl floorZero

@[simp]
theorem mem_taggedDots_iff
    {row : CanonicalStationRow} {station dot : Nat} :
    (station, dot) ∈ row.taggedDots ↔
      station = row.station.val ∧ dot ∈ row.row.dots := by
  simp only [taggedDots, Finset.mem_image]
  constructor
  · rintro ⟨source, sourceMember, equality⟩
    have stationEq := congrArg Prod.fst equality
    have dotEq := congrArg Prod.snd equality
    simp only at stationEq dotEq
    rw [dotEq] at sourceMember
    exact ⟨stationEq.symm, sourceMember⟩
  · rintro ⟨stationEq, dotMember⟩
    exact ⟨dot, dotMember, by simp [stationEq]⟩

end CanonicalStationRow

namespace CanonicalFrame

private def taggedDotsOfRows : List CanonicalStationRow → Finset (Nat × Nat)
  | [] => ∅
  | row :: rows => row.taggedDots ∪ taggedDotsOfRows rows

/-- Extensional frame denotation with station identity retained. -/
def taggedDots (frame : CanonicalFrame) : Finset (Nat × Nat) :=
  taggedDotsOfRows frame.rows

private theorem mem_taggedDotsOfRows_iff
    {rows : List CanonicalStationRow} {taggedDot : Nat × Nat} :
    taggedDot ∈ taggedDotsOfRows rows ↔
      ∃ row ∈ rows, taggedDot ∈ row.taggedDots := by
  induction rows with
  | nil => simp [taggedDotsOfRows]
  | cons row rows ih => simp [taggedDotsOfRows, ih]

private theorem taggedDotsOfRows_append
    (left right : List CanonicalStationRow) :
    taggedDotsOfRows (left ++ right) =
      taggedDotsOfRows left ∪ taggedDotsOfRows right := by
  induction left with
  | nil => simp [taggedDotsOfRows]
  | cons row rows ih =>
      simp [taggedDotsOfRows, ih, Finset.union_assoc]

@[simp]
theorem mem_taggedDots_iff {frame : CanonicalFrame}
    {station dot : Nat} :
    (station, dot) ∈ frame.taggedDots ↔
      ∃ row ∈ frame.rows,
        station = row.station.val ∧ dot ∈ row.row.dots := by
  rw [taggedDots, mem_taggedDotsOfRows_iff]
  simp only [CanonicalStationRow.mem_taggedDots_iff]

/-- Strict station order makes a station row unique inside its frame. -/
theorem row_eq_of_mem_of_station_eq (frame : CanonicalFrame)
    {left right : CanonicalStationRow}
    (leftMember : left ∈ frame.rows) (rightMember : right ∈ frame.rows)
    (stationEq : left.station.val = right.station.val) :
    left = right := by
  have unique : ∀ {rows : List CanonicalStationRow},
      rows.IsChain StationSeparated →
      ∀ {left right : CanonicalStationRow}, left ∈ rows → right ∈ rows →
        left.station.val = right.station.val → left = right := by
    intro rows ordered
    induction rows with
    | nil => simp
    | cons head tail induction =>
        intro left right leftMember rightMember stationEq
        simp only [List.mem_cons] at leftMember rightMember
        rcases leftMember with rfl | leftTail
        · rcases rightMember with rfl | rightTail
          · rfl
          · have separated :=
              MinervaExtract.ListChain.relCons ordered rightTail
            unfold StationSeparated at separated
            exact False.elim (Nat.ne_of_lt separated stationEq)
        · rcases rightMember with rfl | rightTail
          · have separated :=
              MinervaExtract.ListChain.relCons ordered leftTail
            unfold StationSeparated at separated
            exact False.elim (Nat.ne_of_lt separated stationEq.symm)
          · exact induction (MinervaExtract.ListChain.tail ordered)
              leftTail rightTail stationEq
  exact unique frame.ordered leftMember rightMember stationEq

/-- Strict ordering makes the serialized station sequence duplicate-free. -/
theorem station_values_nodup (frame : CanonicalFrame) :
    (frame.rows.map fun row => row.station.val).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (MinervaExtract.ListChain.pairwise frame.ordered).imp
    fun separated stationEq => by
    unfold StationSeparated at separated
    omega

private theorem head_taggedDots_disjoint
    {head : CanonicalStationRow} {tail : List CanonicalStationRow}
    (ordered : (head :: tail).IsChain StationSeparated) :
    Disjoint head.taggedDots (taggedDotsOfRows tail) := by
  rw [Finset.disjoint_left]
  intro taggedDot headMember tailMember
  rw [mem_taggedDotsOfRows_iff] at tailMember
  obtain ⟨row, rowMember, taggedMember⟩ := tailMember
  have separated := MinervaExtract.ListChain.relCons ordered rowMember
  rcases taggedDot with ⟨station, dot⟩
  rw [CanonicalStationRow.mem_taggedDots_iff] at headMember taggedMember
  unfold StationSeparated at separated
  omega

private theorem card_taggedDotsOfRows
    (rows : List CanonicalStationRow)
    (ordered : rows.IsChain StationSeparated) :
    (taggedDotsOfRows rows).card =
      (rows.map fun row => row.row.dots.card).sum := by
  induction rows with
  | nil => simp [taggedDotsOfRows]
  | cons head tail ih =>
      rw [taggedDotsOfRows,
        Finset.card_union_of_disjoint (head_taggedDots_disjoint ordered),
        List.map_cons, List.sum_cons,
        ih (MinervaExtract.ListChain.tail ordered)]
      have headCard : head.taggedDots.card = head.row.dots.card :=
        Finset.card_image_of_injective head.row.dots
          (f := fun dot => (head.station.val, dot)) fun _ _ equality =>
            congrArg (fun pair : Nat × Nat => pair.2) equality
      rw [headCard]

/-- Frame cardinality is the sum of station-local denotation cardinalities. -/
theorem taggedDots_card (frame : CanonicalFrame) :
    frame.taggedDots.card =
      (frame.rows.map fun row => row.row.dots.card).sum :=
  card_taggedDotsOfRows frame.rows frame.ordered

/-- The unique empty canonical frame. -/
def empty : CanonicalFrame where
  rows := []
  inhabited := by simp
  ordered := .nil

@[simp]
theorem empty_taggedDots : empty.taggedDots = ∅ := rfl

/-- Append one row after proving the two frame-level obligations. -/
def append (frame : CanonicalFrame) (row : CanonicalStationRow)
    (inhabited : row.Inhabited)
    (after : ∀ previous ∈ frame.rows.getLast?,
      StationSeparated previous row) : CanonicalFrame where
  rows := frame.rows ++ [row]
  inhabited := by
    intro member hMember
    simp only [List.mem_append, List.mem_singleton] at hMember
    exact hMember.elim (frame.inhabited member) (fun h => h ▸ inhabited)
  ordered := by
    apply frame.ordered.append (.singleton _)
    intro previous hPrevious successor hSuccessor
    have : row = successor := by simpa using hSuccessor
    subst successor
    exact after previous hPrevious

@[simp]
theorem append_taggedDots (frame : CanonicalFrame)
    (row : CanonicalStationRow) (inhabited after) :
    (frame.append row inhabited after).taggedDots =
      frame.taggedDots ∪ row.taggedDots := by
  simp [append, taggedDots, taggedDotsOfRows_append, taggedDotsOfRows]

/-- Proof-side station headers, with scalar values erased to naturals. -/
def headers (frame : CanonicalFrame) : List (Nat × Nat) :=
  frame.rows.map fun row => (row.station.val, row.row.floor.val)

/-- Proof-side flat run records, preserving their station association. -/
def flatRuns (frame : CanonicalFrame) : List (Nat × Nat × Nat) :=
  frame.rows.flatMap fun row =>
    row.row.runs.map fun run =>
      (row.station.val, run.toWire.start, run.toWire.len)

/-- Total exceptional cost across every station row. -/
def cost (frame : CanonicalFrame) : Nat :=
  (frame.rows.map fun row => Row.cost row.row.runs).sum

/-- The station expected by the next row. -/
def lastStation (frame : CanonicalFrame) : Option Std.U32 :=
  frame.rows.getLast?.map CanonicalStationRow.station

@[simp]
theorem empty_headers : empty.headers = [] := rfl

@[simp]
theorem empty_flatRuns : empty.flatRuns = [] := rfl

@[simp]
theorem empty_cost : empty.cost = 0 := rfl

@[simp]
theorem empty_lastStation : empty.lastStation = none := rfl

@[simp]
theorem append_headers (frame : CanonicalFrame)
    (row : CanonicalStationRow) (inhabited after) :
    (frame.append row inhabited after).headers =
      frame.headers ++ [(row.station.val, row.row.floor.val)] := by
  simp [append, headers]

@[simp]
theorem append_flatRuns (frame : CanonicalFrame)
    (row : CanonicalStationRow) (inhabited after) :
    (frame.append row inhabited after).flatRuns =
      frame.flatRuns ++
        row.row.runs.map fun run =>
          (row.station.val, run.toWire.start, run.toWire.len) := by
  simp [append, flatRuns]

@[simp]
theorem append_cost (frame : CanonicalFrame)
    (row : CanonicalStationRow) (inhabited after) :
    (frame.append row inhabited after).cost =
      frame.cost + Row.cost row.row.runs := by
  simp [append, cost]

@[simp]
theorem append_lastStation (frame : CanonicalFrame)
    (row : CanonicalStationRow) (inhabited after) :
    (frame.append row inhabited after).lastStation = some row.station := by
  simp [append, lastStation]

theorem lastStation_eq_of_mem_getLast (frame : CanonicalFrame)
    {row : CanonicalStationRow} (member : row ∈ frame.rows.getLast?) :
    frame.lastStation = some row.station := by
  unfold lastStation
  generalize hLast : frame.rows.getLast? = last at member
  cases last with
  | none => simp at member
  | some found =>
      simp only [Option.mem_def, Option.some.injEq] at member
      subst found
      rfl

/-- The typed row is inhabited exactly when the accepted station was not the
    forbidden zero-floor empty block. -/
theorem toStationRow_inhabited
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs)
    (nonempty : floor.val ≠ 0 ∨ runs ≠ []) :
    canonical.toStationRow.Inhabited := by
  rcases nonempty with hFloor | hRuns
  · left
    exact hFloor
  · right
    intro hEmpty
    change refinedRuns station runs canonical.1 = [] at hEmpty
    have hLength := congrArg List.length hEmpty
    rw [refinedRuns_length] at hLength
    exact hRuns (List.length_eq_zero_iff.mp hLength)

/-- Append a proved flat block as one typed station row. -/
def appendBlock (frame : CanonicalFrame)
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs)
    (nonempty : floor.val ≠ 0 ∨ runs ≠ [])
    (after : ∀ previous ∈ frame.rows.getLast?,
      previous.station.val < station.val) : CanonicalFrame :=
  frame.append canonical.toStationRow
    (toStationRow_inhabited canonical nonempty) after

@[simp]
theorem appendBlock_headers (frame : CanonicalFrame)
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) (nonempty after) :
    (frame.appendBlock canonical nonempty after).headers =
      frame.headers ++ [(station.val, floor.val)] := by
  simp [appendBlock, CanonicalBlock.toStationRow, CanonicalBlock.toRow]

@[simp]
theorem appendBlock_flatRuns (frame : CanonicalFrame)
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) (nonempty after) :
    (frame.appendBlock canonical nonempty after).flatRuns =
      frame.flatRuns ++ flatRunValues runs := by
  rw [appendBlock, append_flatRuns]
  have hStations :
      runs.map (fun run =>
        (station.val, run.2.1.val, run.2.2.val)) = flatRunValues runs := by
    unfold flatRunValues
    apply List.map_congr_left
    intro run hMember
    rw [(canonical.1 run hMember).1]
  have hWire := congrArg
    (List.map fun wire : WireRun =>
      (station.val, wire.start, wire.len))
    canonical.toStationRow_toWire
  rw [← hStations]
  simp only [List.map_map] at hWire
  change
    canonical.toRow.runs.map (fun run =>
      (station.val, run.toWire.start, run.toWire.len)) =
    runs.map (fun run =>
      (station.val, run.2.1.val, run.2.2.val)) at hWire
  exact congrArg (frame.flatRuns ++ ·) hWire

@[simp]
theorem appendBlock_cost (frame : CanonicalFrame)
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) (nonempty after) :
    (frame.appendBlock canonical nonempty after).cost =
      frame.cost + blockCost runs := by
  rw [appendBlock, append_cost]
  change frame.cost + Row.cost (canonical.toRow).runs =
    frame.cost + blockCost runs
  rw [CanonicalBlock.toRow_cost]

end CanonicalFrame

end pure

/-! The frame accumulator reaches no generated external. -/

/-- info: 'pure.flatStationValues_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.flatStationValues_injective

/-- info: 'pure.flatRunValues_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.flatRunValues_injective

/-- info: 'pure.CanonicalStationRow.dots_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalStationRow.dots_nonempty

/-- info: 'pure.CanonicalStationRow.inhabited_of_dots_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalStationRow.inhabited_of_dots_nonempty

/-- info: 'pure.CanonicalStationRow.mem_taggedDots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalStationRow.mem_taggedDots_iff

/-- info: 'pure.CanonicalFrame.mem_taggedDots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.mem_taggedDots_iff

/-- info: 'pure.CanonicalFrame.row_eq_of_mem_of_station_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.row_eq_of_mem_of_station_eq

/-- info: 'pure.CanonicalFrame.station_values_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.station_values_nodup

/-- info: 'pure.CanonicalFrame.taggedDots_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.taggedDots_card

/-- info: 'pure.CanonicalFrame.empty_taggedDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.empty_taggedDots

/-- info: 'pure.CanonicalFrame.append_taggedDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.append_taggedDots

/-- info: 'pure.CanonicalFrame.empty_headers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.empty_headers

/-- info: 'pure.CanonicalFrame.empty_flatRuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.empty_flatRuns

/-- info: 'pure.CanonicalFrame.empty_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.empty_cost

/-- info: 'pure.CanonicalFrame.empty_lastStation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.empty_lastStation

/-- info: 'pure.CanonicalFrame.append_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.append_headers

/-- info: 'pure.CanonicalFrame.append_flatRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.append_flatRuns

/-- info: 'pure.CanonicalFrame.append_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.append_cost

/-- info: 'pure.CanonicalFrame.append_lastStation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.append_lastStation

/-- info: 'pure.CanonicalFrame.lastStation_eq_of_mem_getLast' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.CanonicalFrame.lastStation_eq_of_mem_getLast

/-- info: 'pure.CanonicalFrame.toStationRow_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.toStationRow_inhabited

/-- info: 'pure.CanonicalFrame.appendBlock_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.appendBlock_headers

/-- info: 'pure.CanonicalFrame.appendBlock_flatRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.appendBlock_flatRuns

/-- info: 'pure.CanonicalFrame.appendBlock_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalFrame.appendBlock_cost
