/- Canonical ordered-row semantics for the VersionVector wire decoder. -/
import VersionVector.Funs
import WireWords

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace VersionVector.Wire

abbrev Key := Std.U32
abbrev Value := Std.U64
abbrev Map := alloc.collections.btree.map.BTreeMap Key Value Global
abbrev EntryBytes := Array Std.U8 12#usize

/-- Primitive-model interpretation of one fixed-width wire row. -/
def RowRep (bytes : EntryBytes) (station : Key) (counter : Value) : Prop :=
  ∃ s0 s1 s2 s3 c0 c1 c2 c3 c4 c5 c6 c7,
    s0 = bytes.val[0] ∧
    s1 = bytes.val[1] ∧
    s2 = bytes.val[2] ∧
    s3 = bytes.val[3] ∧
    c0 = bytes.val[4] ∧
    c1 = bytes.val[5] ∧
    c2 = bytes.val[6] ∧
    c3 = bytes.val[7] ∧
    c4 = bytes.val[8] ∧
    c5 = bytes.val[9] ∧
    c6 = bytes.val[10] ∧
    c7 = bytes.val[11] ∧
    station = core.num.U32.from_be_bytes
      (Array.make 4#usize [s0, s1, s2, s3]) ∧
    counter = core.num.U64.from_be_bytes
      (Array.make 8#usize [c0, c1, c2, c3, c4, c5, c6, c7])

private theorem rowRep_bytes_eq (left right : EntryBytes)
    (station : Key) (counter : Value)
    (leftRep : RowRep left station counter)
    (rightRep : RowRep right station counter) : left.val = right.val := by
  rcases leftRep with
    ⟨ls0, ls1, ls2, ls3, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7,
      ls0Eq, ls1Eq, ls2Eq, ls3Eq, lc0Eq, lc1Eq, lc2Eq, lc3Eq,
      lc4Eq, lc5Eq, lc6Eq, lc7Eq, leftStation, leftCounter⟩
  rcases rightRep with
    ⟨rs0, rs1, rs2, rs3, rc0, rc1, rc2, rc3, rc4, rc5, rc6, rc7,
      rs0Eq, rs1Eq, rs2Eq, rs3Eq, rc0Eq, rc1Eq, rc2Eq, rc3Eq,
      rc4Eq, rc5Eq, rc6Eq, rc7Eq, rightStation, rightCounter⟩
  have stations := MinervaExtract.BigEndian.u32_from_be_components_injective
    ls0 ls1 ls2 ls3 rs0 rs1 rs2 rs3 (leftStation.symm.trans rightStation)
  have counters := MinervaExtract.BigEndian.u64_from_be_components_injective
    lc0 lc1 lc2 lc3 lc4 lc5 lc6 lc7 rc0 rc1 rc2 rc3 rc4 rc5 rc6 rc7
    (leftCounter.symm.trans rightCounter)
  apply (List.eq_iff_forall_eq_getElem! left.val right.val).2
  constructor
  · simp
  · intro index within
    have leftLength : left.val.length = 12 := by simp_all
    rw [leftLength] at within
    have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨
        index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨
        index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 := by
      omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp_all

/-- One accepted row, including its exact bytes and local canonicality. -/
structure CanonicalRow where
  bytes : EntryBytes
  station : Key
  counter : Value
  decoded : RowRep bytes station counter
  positive : 0 < counter.val

def StationSeparated (left right : CanonicalRow) : Prop :=
  left.station.val < right.station.val

instance : Trans StationSeparated StationSeparated StationSeparated where
  trans leftBefore middleBefore := by
    unfold StationSeparated at *
    omega

/-- Ordered rows retain the unique canonical wire spelling and map order. -/
structure CanonicalRows where
  rows : List CanonicalRow
  ordered : rows.IsChain StationSeparated

namespace CanonicalRows

def empty : CanonicalRows where
  rows := []
  ordered := .nil

def bytes (frame : CanonicalRows) : List Std.U8 :=
  frame.rows.flatMap fun row => row.bytes.val

def entries (frame : CanonicalRows) : List (Key × Value) :=
  frame.rows.map fun row => (row.station, row.counter)

def lastStation (frame : CanonicalRows) : Option Key :=
  frame.rows.getLast?.map CanonicalRow.station

private theorem rows_bytes_eq_of_entries_eq
    (left right : List CanonicalRow)
    (equal : left.map (fun row => (row.station, row.counter)) =
      right.map (fun row => (row.station, row.counter))) :
    left.flatMap (fun row => row.bytes.val) =
      right.flatMap (fun row => row.bytes.val) := by
  induction left generalizing right with
  | nil =>
      cases right <;> simp_all
  | cons leftRow leftRows ih =>
      cases right with
      | nil => simp at equal
      | cons rightRow rightRows =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at equal
          have rightDecoded :
              RowRep rightRow.bytes leftRow.station leftRow.counter := by
            simpa only [equal.1.1, equal.1.2] using rightRow.decoded
          have rowBytes := rowRep_bytes_eq leftRow.bytes rightRow.bytes
            leftRow.station leftRow.counter leftRow.decoded rightDecoded
          simp only [List.flatMap_cons]
          rw [rowBytes, ih rightRows equal.2]

/-- Canonical row bytes are determined by their semantic ordered entries. -/
theorem bytes_eq_of_entries_eq (left right : CanonicalRows)
    (equal : left.entries = right.entries) : left.bytes = right.bytes := by
  exact rows_bytes_eq_of_entries_eq left.rows right.rows equal

/-- Each canonical row contributes exactly its fixed twelve-byte width. -/
theorem bytes_length (frame : CanonicalRows) :
    frame.bytes.length = frame.rows.length * 12 := by
  unfold bytes
  induction frame.rows with
  | nil => simp
  | cons row rows ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have rowLength : row.bytes.val.length = 12 := by
        simp_all
      omega

def append (frame : CanonicalRows) (row : CanonicalRow)
    (after : ∀ previous ∈ frame.rows.getLast?,
      StationSeparated previous row) : CanonicalRows where
  rows := frame.rows ++ [row]
  ordered := by
    apply frame.ordered.append (.singleton _)
    intro previous hPrevious successor hSuccessor
    have : row = successor := by simpa using hSuccessor
    subst successor
    exact after previous hPrevious

@[simp]
theorem empty_bytes : empty.bytes = [] := rfl

@[simp]
theorem empty_entries : empty.entries = [] := rfl

@[simp]
theorem empty_lastStation : empty.lastStation = none := rfl

@[simp]
theorem append_bytes (frame : CanonicalRows) (row : CanonicalRow) after :
    (frame.append row after).bytes = frame.bytes ++ row.bytes.val := by
  simp [append, bytes]

@[simp]
theorem append_entries (frame : CanonicalRows) (row : CanonicalRow) after :
    (frame.append row after).entries =
      frame.entries ++ [(row.station, row.counter)] := by
  simp [append, entries]

@[simp]
theorem append_lastStation (frame : CanonicalRows) (row : CanonicalRow) after :
    (frame.append row after).lastStation = some row.station := by
  simp [append, lastStation]

theorem lastStation_eq_of_mem_getLast (frame : CanonicalRows)
    {row : CanonicalRow} (member : row ∈ frame.rows.getLast?) :
    frame.lastStation = some row.station := by
  unfold lastStation
  generalize hLast : frame.rows.getLast? = last at member
  cases last with
  | none => simp at member
  | some found =>
      simp only [Option.mem_def, Option.some.injEq] at member
      subst found
      rfl

theorem rows_before_append (frame : CanonicalRows) (row : CanonicalRow)
    (after : ∀ previous ∈ frame.rows.getLast?,
      StationSeparated previous row) :
    ∀ held ∈ frame.rows, StationSeparated held row := by
  have ordered : (frame.rows ++ [row]).Pairwise StationSeparated :=
    (frame.append row after).ordered.pairwise
  have cross := (List.pairwise_append.mp ordered).2.2
  intro held member
  exact cross held member row (by simp)

theorem entries_before_append (frame : CanonicalRows) (row : CanonicalRow)
    (after : ∀ previous ∈ frame.rows.getLast?,
      StationSeparated previous row) :
    ∀ pair ∈ frame.entries, pair.1.val < row.station.val := by
  intro pair member
  rcases List.mem_map.mp member with ⟨held, heldMember, heldEntry⟩
  subst pair
  exact rows_before_append frame row after held heldMember

end CanonicalRows

/-- Every modeled key precedes a new canonical station. -/
theorem seek_after (entries : List (Key × Value)) (station : Key)
    (after : ∀ pair ∈ entries, pair.1.val < station.val) :
    VersionVector.CollectionModel.seek core.cmp.OrdU32 station entries =
      ok (entries, none, []) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldStation, heldCounter⟩
      have heldBefore : heldStation.val < station.val :=
        after (heldStation, heldCounter) (by simp)
      have restBefore : ∀ pair ∈ rest, pair.1.val < station.val := by
        intro pair member
        exact after pair (by simp [member])
      have compared : compare station.val heldStation.val = .gt :=
        Nat.compare_eq_gt.mpr heldBefore
      simp [VersionVector.CollectionModel.seek, core.cmp.OrdU32,
        core.cmp.impls.OrdU32.cmp, compared, ih restBefore]

/-- Insertion after every held key is exact ordered append. -/
theorem insert_after (entries : List (Key × Value)) (station : Key)
    (counter : Value)
    (after : ∀ pair ∈ entries, pair.1.val < station.val) :
    alloc.collections.btree.map.BTreeMap.insert
        core.core.clone.CloneGlobal core.cmp.OrdU32 { entries := entries }
        station counter =
      ok (none, { entries := entries ++ [(station, counter)] }) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_after entries station after]
  simp

/-- A loop state has consumed exactly one canonical row prefix. -/
def ActiveRowsState (source remaining : Slice Std.U8) (map : Map)
    (previous : Option Key) : Prop :=
  ∃ frame : CanonicalRows,
    source.val = frame.bytes ++ remaining.val ∧
      map.entries = frame.entries ∧
      previous = frame.lastStation ∧
      ∃ rowCount, remaining.length = rowCount * 12

/-- Exact row semantics returned by a successful generated loop. -/
def RowsSem (source : Slice Std.U8)
    (vector : minerva.metis.version_vector.VersionVector) : Prop :=
  ∃ frame : CanonicalRows,
    source.val = frame.bytes ∧ vector.counters.entries = frame.entries

set_option maxHeartbeats 1000000 in
theorem from_prefix_loop_rows (entries tail : Slice Std.U8)
    (rowCount : Nat) (rowsLength : entries.length = rowCount * 12) :
    minerva.metis.version_vector.wire.VersionVector.from_prefix_loop
        entries tail { entries := [] } none
      ⦃ result =>
        match result with
        | core.result.Result.Ok (vector, suffix) =>
            suffix = tail ∧ RowsSem entries vector
        | core.result.Result.Err _ => True ⦄ := by
  unfold minerva.metis.version_vector.wire.VersionVector.from_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun state : Slice Std.U8 × Map × Option Key =>
      state.1.length)
    (inv := fun state =>
      ActiveRowsState entries state.1 state.2.1 state.2.2)
    (post := fun result =>
      match result with
      | core.result.Result.Ok (vector, suffix) =>
          suffix = tail ∧ RowsSem entries vector
      | core.result.Result.Err _ => True)
    (body := fun state =>
      minerva.metis.version_vector.wire.VersionVector.from_prefix_loop.body
        tail state.1 state.2.1 state.2.2)
    (x := (entries, { entries := [] }, none))
  · intro state active
    rcases state with ⟨remaining, map, previous⟩
    rcases active with
      ⟨frame, sourceBytes, mapEntries, lastStation, count, remainingLength⟩
    simp only at sourceBytes mapEntries lastStation remainingLength ⊢
    have mapExact : map = { entries := frame.entries } := by
      cases map
      simp_all
    rw [mapExact]
    unfold minerva.metis.version_vector.wire.VersionVector.from_prefix_loop.body
    unfold core.slice.Slice.split_first_chunk
    split
    · rename_i splitWithin
      simp only [bind_tc_ok]
      step* +splitIte +splitMatch
      all_goals
        have stationValue : station = core.num.U32.from_be_bytes
            (Array.make 4#usize [s0, s1, s2, s3]) := by
          apply U32.bv_eq_imp_eq
          simpa only [core.num.U32.from_be_bytes] using station_post
        have counterValue : counter = core.num.U64.from_be_bytes
            (Array.make 8#usize [c0, c1, c2, c3, c4, c5, c6, c7]) := by
          apply U64.bv_eq_imp_eq
          simpa only [core.num.U64.from_be_bytes] using counter_post
        let rowBytes :=
          MinervaExtract.SliceModel.chunk remaining 12#usize splitWithin
        have decoded : RowRep rowBytes station counter := by
          refine ⟨s0, s1, s2, s3, c0, c1, c2, c3, c4, c5, c6, c7,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            stationValue, counterValue⟩
          all_goals
            simp only [rowBytes]
            assumption
        have counterPositive : 0 < counter.val := by scalar_tac
        let row : CanonicalRow := {
          bytes := rowBytes
          station := station
          counter := counter
          decoded := decoded
          positive := counterPositive
        }
        have within : 12 ≤ remaining.length := by
          simpa using splitWithin
        let rest := MinervaExtract.SliceModel.dropView remaining 12#usize
        have remainingDecomposition :
            remaining.val = rowBytes.val ++ rest.val := by
          simp [rowBytes, rest, MinervaExtract.SliceModel.chunk,
            MinervaExtract.SliceModel.dropView, List.take_append_drop]
        have restLength : rest.length + 12 = remaining.length := by
          dsimp [rest, MinervaExtract.SliceModel.dropView]
          simp only [List.length_drop]
          change remaining.length - 12 + 12 = remaining.length
          omega
        have countPositive : 0 < count := by
          omega
        have nextLength : rest.length = (count - 1) * 12 := by omega
      · have after : ∀ prior ∈ frame.rows.getLast?,
            StationSeparated prior row := by
          intro prior member
          have priorLast := frame.lastStation_eq_of_mem_getLast member
          simp_all
        let next := frame.append row after
        rw [insert_after frame.entries station counter
          (frame.entries_before_append row after)]
        simp only [bind_tc_ok]
        constructor
        · refine ⟨next, ?_, ?_, ?_, count - 1, nextLength⟩
          · calc
              entries.val = frame.bytes ++ remaining.val := sourceBytes
              _ = frame.bytes ++ rowBytes.val ++ rest.val := by
                rw [remainingDecomposition, List.append_assoc]
              _ = next.bytes ++ rest.val := by simp [next, row]
          · simp [next, row]
          · simp [next, row]
        · change rest.length < remaining.length
          omega
      · have after : ∀ prior ∈ frame.rows.getLast?,
            StationSeparated prior row := by
          intro prior member
          have priorLast := frame.lastStation_eq_of_mem_getLast member
          unfold StationSeparated
          simp_all
          scalar_tac
        let next := frame.append row after
        rw [insert_after frame.entries station counter
          (frame.entries_before_append row after)]
        simp only [bind_tc_ok]
        constructor
        · refine ⟨next, ?_, ?_, ?_, count - 1, nextLength⟩
          · calc
              entries.val = frame.bytes ++ remaining.val := sourceBytes
              _ = frame.bytes ++ rowBytes.val ++ rest.val := by
                rw [remainingDecomposition, List.append_assoc]
              _ = next.bytes ++ rest.val := by simp [next, row]
          · simp [next, row]
          · simp [next, row]
        · change rest.length < remaining.length
          omega
    · rename_i tooShort
      simp only [bind_tc_ok]
      simp
      change ¬12 ≤ remaining.length at tooShort
      have countZero : count = 0 := by omega
      have remainingEmpty : remaining.val = [] := by
        apply List.length_eq_zero_iff.mp
        change remaining.length = 0
        omega
      refine ⟨frame, ?_, by simp⟩
      simpa [remainingEmpty] using sourceBytes
  · unfold ActiveRowsState
    refine ⟨CanonicalRows.empty, ?_, ?_, ?_, rowCount, rowsLength⟩ <;> simp

/-- info: 'VersionVector.Wire.from_prefix_loop_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_loop_rows

/-- info: 'VersionVector.Wire.CanonicalRows.bytes_eq_of_entries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.bytes_eq_of_entries_eq

/-- info: 'VersionVector.Wire.CanonicalRows.bytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.bytes_length

/-- info: 'VersionVector.Wire.CanonicalRows.empty_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.empty_bytes

/-- info: 'VersionVector.Wire.CanonicalRows.empty_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.empty_entries

/-- info: 'VersionVector.Wire.CanonicalRows.empty_lastStation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.empty_lastStation

/-- info: 'VersionVector.Wire.CanonicalRows.append_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.append_bytes

/-- info: 'VersionVector.Wire.CanonicalRows.append_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.append_entries

/-- info: 'VersionVector.Wire.CanonicalRows.append_lastStation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.append_lastStation

/-- info: 'VersionVector.Wire.CanonicalRows.lastStation_eq_of_mem_getLast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.CanonicalRows.lastStation_eq_of_mem_getLast

/-- info: 'VersionVector.Wire.CanonicalRows.rows_before_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.rows_before_append

/-- info: 'VersionVector.Wire.CanonicalRows.entries_before_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.entries_before_append

/-- info: 'VersionVector.Wire.seek_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.seek_after

/-- info: 'VersionVector.Wire.insert_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.insert_after

end VersionVector.Wire
