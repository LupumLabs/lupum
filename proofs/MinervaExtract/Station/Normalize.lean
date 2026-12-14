/- Canonical row construction for generated station states. -/
import Span.Normalize
import Station.Grades
import ListChain

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open MinervaExtract.CanonicalRows

namespace Station

/-- Erase a canonical generated row into proof-carrying ordered exceptions. -/
def orderedExceptions (station : State) (canonical : Canonical station) :
    OrderedExceptions Std.U64.max where
  floor := ⟨station.floor.val, by scalar_tac⟩
  values := station.above.entries.map UScalar.val
  ordered := by
    exact canonical.2.map _ fun _ _ ordered => ordered
  aboveFloor := by
    intro value valueMember
    simp only [List.mem_map] at valueMember
    obtain ⟨counter, counterMember, rfl⟩ := valueMember
    exact canonical.1 counter counterMember
  bounded := by
    intro value valueMember
    simp only [List.mem_map] at valueMember
    obtain ⟨counter, _, rfl⟩ := valueMember
    scalar_tac

/-- The canonical proof-side row for one generated station state. -/
def canonicalRow (station : State) (canonical : Canonical station) :
    Row Std.U64.max :=
  (orderedExceptions station canonical).toRow

/-- The constructed row has the generated state's exact denotation. -/
theorem canonicalRow_dots (station : State) (canonical : Canonical station) :
    (canonicalRow station canonical).dots = denote station := by
  rw [canonicalRow, OrderedExceptions.toRow_dots]
  rfl

/-- Every canonical generated station has a canonical row representative. -/
theorem canonicalRow_refines (station : State) (canonical : Canonical station) :
    RefinesRow station (canonicalRow station canonical) := by
  exact ⟨canonical,
    (orderedExceptions station canonical).toRow_canonical,
    (canonicalRow_dots station canonical).symm⟩

/-- Canonical run cost is exactly the number of stored exceptions. -/
theorem canonicalRow_cost (station : State) (canonical : Canonical station) :
    Row.cost (canonicalRow station canonical).runs =
      station.above.entries.length := by
  have valuesOrdered :
      (station.above.entries.map UScalar.val).Pairwise (fun left right =>
        left < right) := canonical.2.map _ fun _ _ ordered => ordered
  have valuesNodup : (station.above.entries.map UScalar.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact valuesOrdered.imp Nat.ne_of_lt
  calc
    Row.cost (canonicalRow station canonical).runs =
        (Row.exceptionDots (canonicalRow station canonical).runs).card := by
      symm
      exact Row.card_exceptionDots_eq_cost
        (canonicalRow_refines station canonical).2.1.2
    _ = (station.above.entries.map UScalar.val).toFinset.card := by
      change (Row.exceptionDots
        (orderedExceptions station canonical).runs).card = _
      rw [OrderedExceptions.exceptionDots_runs]
      rfl
    _ = (station.above.entries.map UScalar.val).length :=
      List.toFinset_card_of_nodup valuesNodup
    _ = station.above.entries.length := by simp

/-- Package one generated station entry as a canonical frame row. -/
def canonicalStationRow (station : Std.U32) (row : State)
    (canonical : Canonical row) : pure.CanonicalStationRow where
  station := station
  row := canonicalRow row canonical
  canonical := (canonicalRow_refines row canonical).2.1

/-- Nonempty generated denotation supplies the frame's structural witness. -/
theorem canonicalStationRow_inhabited (station : Std.U32) (row : State)
    (canonical : Canonical row) (nonempty : (denote row).Nonempty) :
    (canonicalStationRow station row canonical).Inhabited := by
  apply pure.CanonicalStationRow.inhabited_of_dots_nonempty
  rwa [canonicalStationRow, canonicalRow_dots]

private def EntryValid (entry : Std.U32 × State) : Prop :=
  Canonical entry.2 ∧ (denote entry.2).Nonempty

private def canonicalRows (entries : List (Std.U32 × State))
    (valid : ∀ entry ∈ entries, EntryValid entry) :
    List pure.CanonicalStationRow :=
  entries.pmap
    (P := EntryValid)
    (fun entry entryValid =>
      canonicalStationRow entry.1 entry.2 entryValid.1)
    valid

private theorem entries_chain_of_rowsOrdered
    {entries : List (Std.U32 × State)} (ordered : RowsOrdered entries) :
    entries.IsChain
      (fun left right => left.1.val < right.1.val) := by
  apply MinervaExtract.ListChain.ofMap
    (fun entry : Std.U32 × State => entry.1.val)
  exact MinervaExtract.ListChain.ofPairwise ordered

private theorem canonicalRows_chain
    (entries : List (Std.U32 × State))
    (valid : ∀ entry ∈ entries, EntryValid entry)
    (ordered : RowsOrdered entries) :
    (canonicalRows entries valid).IsChain pure.StationSeparated := by
  unfold canonicalRows
  apply MinervaExtract.ListChain.pmap
    (R := fun left right : Std.U32 × State =>
      left.1.val < right.1.val)
    (S := pure.StationSeparated)
  · intro left right _leftValid _rightValid separated
    exact separated
  · exact entries_chain_of_rowsOrdered ordered

/-- Construct the normalized frame view of a canonical generated state. -/
def canonicalFrame (dots : WholeState) (canonical : WholeCanonical dots) :
    pure.CanonicalFrame where
  rows := canonicalRows dots.stations.entries canonical.2
  inhabited := by
    intro framed framedMember
    rw [canonicalRows, List.mem_pmap] at framedMember
    obtain ⟨entry, entryMember, rfl⟩ := framedMember
    exact canonicalStationRow_inhabited entry.1 entry.2
      (canonical.2 entry entryMember).1
      (canonical.2 entry entryMember).2
  ordered := canonicalRows_chain dots.stations.entries canonical.2 canonical.1

private theorem canonicalRows_headers
    (entries : List (Std.U32 × State))
    (valid : ∀ entry ∈ entries, EntryValid entry) :
    (canonicalRows entries valid).map (fun row =>
        (row.station.val, row.row.floor.val)) =
      entries.map fun entry => (entry.1.val, entry.2.floor.val) := by
  unfold canonicalRows
  rw [List.map_pmap]
  calc
    entries.pmap
        (fun entry entryValid =>
          let row := canonicalStationRow entry.1 entry.2 entryValid.1
          (row.station.val, row.row.floor.val)) valid =
      entries.pmap
        (fun entry _ => (entry.1.val, entry.2.floor.val)) valid := by
          apply List.pmap_congr_left
          intro entry _ _ _
          rfl
    _ = entries.map (fun entry => (entry.1.val, entry.2.floor.val)) :=
      List.pmap_eq_map _

private theorem canonicalRows_flatRuns
    (entries : List (Std.U32 × State))
    (valid : ∀ entry ∈ entries, EntryValid entry) :
    (canonicalRows entries valid).flatMap (fun row =>
        row.row.runs.map fun run =>
          (row.station.val, run.toWire.start, run.toWire.len)) =
      (entries.pmap
        (P := fun entry : Std.U32 × State =>
          Canonical entry.2 ∧ (denote entry.2).Nonempty)
        (fun (entry : Std.U32 × State) entryValid =>
          (canonicalRow entry.2 entryValid.1).runs.map fun
              (run : Run Std.U64.max) =>
            (entry.1.val, run.toWire.start, run.toWire.len))
        valid).flatten := by
  unfold canonicalRows
  rw [List.flatMap_def, List.map_pmap]
  apply congrArg List.flatten
  apply List.pmap_congr_left
  intro entry _ _ _
  rfl

/-- The constructed frame retains every generated station header exactly. -/
theorem canonicalFrame_headers (dots : WholeState)
    (canonical : WholeCanonical dots) :
    (canonicalFrame dots canonical).headers =
      dots.stations.entries.map fun entry =>
        (entry.1.val, entry.2.floor.val) :=
  canonicalRows_headers dots.stations.entries canonical.2

/-- The constructed frame retains every generated canonical run exactly. -/
theorem canonicalFrame_flatRuns (dots : WholeState)
    (canonical : WholeCanonical dots) :
    (canonicalFrame dots canonical).flatRuns =
      (dots.stations.entries.pmap
        (P := fun entry : Std.U32 × State =>
          Canonical entry.2 ∧ (denote entry.2).Nonempty)
        (fun (entry : Std.U32 × State) valid =>
          (canonicalRow entry.2 valid.1).runs.map fun
              (run : Run Std.U64.max) =>
            (entry.1.val, run.toWire.start, run.toWire.len))
        canonical.2).flatten :=
  canonicalRows_flatRuns dots.stations.entries canonical.2

/-- Frame construction preserves station identity and exact row denotation. -/
theorem canonicalFrame_represents (dots : WholeState)
    (canonical : WholeCanonical dots) :
    RepresentsFrame dots (canonicalFrame dots canonical) := by
  apply pure.FrameSupport.ext
  ext tagged
  rw [denoteWhole, pure.FrameSupport.ofFrame_dots,
    pure.CanonicalFrame.mem_taggedDots_iff, mem_denoteRows_iff]
  constructor
  · rintro ⟨station, row, entryMember, stationEq, dotMember⟩
    let entryValid := canonical.2 (station, row) entryMember
    refine ⟨canonicalStationRow station row entryValid.1, ?_, stationEq, ?_⟩
    · change canonicalStationRow station row entryValid.1 ∈
        canonicalRows dots.stations.entries canonical.2
      unfold canonicalRows
      rw [List.mem_pmap]
      exact ⟨(station, row), entryMember, rfl⟩
    · rwa [canonicalStationRow, canonicalRow_dots]
  · rintro ⟨framed, framedMember, stationEq, dotMember⟩
    change framed ∈ canonicalRows dots.stations.entries canonical.2 at framedMember
    unfold canonicalRows at framedMember
    rw [List.mem_pmap] at framedMember
    obtain ⟨entry, entryMember, framedEq⟩ := framedMember
    subst framed
    refine ⟨entry.1, entry.2, entryMember, stationEq, ?_⟩
    rwa [canonicalStationRow, canonicalRow_dots] at dotMember

/-- Every canonical generated whole state has a canonical frame refinement. -/
theorem canonicalFrame_refines (dots : WholeState)
    (canonical : WholeCanonical dots) :
    RefinesFrame dots (canonicalFrame dots canonical) :=
  ⟨canonical, canonicalFrame_represents dots canonical⟩

/-- Generated merge constructs a bounded canonical output representative. -/
theorem dot_set_merge_codec_bound
    (left right : WholeState)
    (leftFrame rightFrame : pure.CanonicalFrame)
    (leftRefines : RefinesFrame left leftFrame)
    (rightRefines : RefinesFrame right rightFrame) :
    minerva.metis.dot_set.algebra.dot_set_merge_extraction_root left right
      ⦃ output =>
        ∃ outputFrame : pure.CanonicalFrame,
          RefinesFrame output outputFrame ∧
            (pure.FrameGrade.ofFrame outputFrame).codec ≤
              (pure.FrameGrade.ofFrame leftFrame).codec +
                (pure.FrameGrade.ofFrame rightFrame).codec ⦄ := by
  step with (dot_set_merge_codec_transport left right leftFrame rightFrame
    leftRefines rightRefines) as ⟨output, outputCanonical, outputBound⟩
  let outputFrame := canonicalFrame output outputCanonical
  exact ⟨outputFrame, canonicalFrame_refines output outputCanonical,
    outputBound outputFrame
      (canonicalFrame_represents output outputCanonical)⟩

end Station

/-! Generated-row normalization adds no axioms beyond finite collection views. -/

/-- info: 'Station.canonicalRow_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalRow_cost

/-- info: 'Station.canonicalFrame_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalFrame_headers

/-- info: 'Station.canonicalFrame_flatRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalFrame_flatRuns

/-- info: 'Station.canonicalRow_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalRow_dots

/-- info: 'Station.canonicalRow_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalRow_refines

/-- info: 'Station.canonicalStationRow_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalStationRow_inhabited

/-- info: 'Station.canonicalFrame_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalFrame_represents

/-- info: 'Station.canonicalFrame_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.canonicalFrame_refines

/-- info: 'Station.dot_set_merge_codec_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_merge_codec_bound
