/- Source-linked finite-schedule model for generic `DotSet::restrict`. -/
import Station.Proofs

open Aeneas Aeneas.Std Result
open minerva

namespace Station

/-- Source rows selected by a finite station schedule. Filtering the source
    makes duplicate and order independence structural. -/
def selectedRows (source : List (Std.U32 × State)) (roster : Finset Std.U32) :
    List (Std.U32 × State) :=
  source.filter fun entry => entry.1 ∈ roster

/-- One exact generated lookup, clone, and ordered-map insertion. -/
def restrictStep (source accumulator : WholeState) (station : Std.U32) :
    Result WholeState :=
  minerva.metis.dot_set.algebra.dot_set_restrict_step_extraction_root
    source accumulator station

/-- The generic iterator's successful return envelope: a finite consumed
    schedule, starting from the generated empty constructor. -/
def restrictSchedule (source : WholeState) (schedule : List Std.U32) :
    Result WholeState := do
  let empty ← minerva.metis.dot_set.dot_set_new_extraction_root
  schedule.foldlM (restrictStep source) empty

private theorem station_clone_exact (row : State) :
    minerva.metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone row =
      ok row := by
  obtain ⟨floor, ⟨entries⟩⟩ := row
  simp [minerva.metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone,
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem restrictStep_entries
    (sourceEntries accumulatorEntries : List (Std.U32 × State))
    (station : Std.U32) :
    restrictStep
        ({ stations := { entries := sourceEntries } } : WholeState)
        ({ stations := { entries := accumulatorEntries } } : WholeState)
        station =
      ok ({ stations := { entries :=
        (match lookupRow station sourceEntries with
        | none => accumulatorEntries
        | some row => insertRow station row accumulatorEntries) } } :
          WholeState) := by
  unfold restrictStep
    minerva.metis.dot_set.algebra.dot_set_restrict_step_extraction_root
    minerva.metis.dot_set.algebra.DotSet.copy_station_into
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases found : lookupRow station sourceEntries with
  | none => rfl
  | some row =>
      simp only
      rw [station_clone_exact]
      simp only [bind_tc_ok]
      rw [insert_u32_eq_insertRow]
      simp

private theorem selectedRows_cons_absent
    (source : List (Std.U32 × State)) (roster : Finset Std.U32)
    (station : Std.U32)
    (absent : ∀ entry ∈ source, entry.1 ≠ station) :
    selectedRows source (insert station roster) = selectedRows source roster := by
  induction source with
  | nil => rfl
  | cons entry rest ih =>
      have headAbsent := absent entry (by simp)
      have restAbsent : ∀ following ∈ rest, following.1 ≠ station := by
        intro following member
        exact absent following (by simp [member])
      rcases entry with ⟨key, row⟩
      have keyAbsent : key ≠ station := headAbsent
      have restEq := ih restAbsent
      unfold selectedRows at restEq
      simp only [Finset.mem_insert] at restEq
      rw [selectedRows, selectedRows, List.filter_cons, List.filter_cons]
      simp only [Finset.mem_insert, keyAbsent, false_or]
      rw [restEq]

private theorem insertRow_before
    (entries : List (Std.U32 × State)) (station : Std.U32) (row : State)
    (before : ∀ entry ∈ entries, station.val < entry.1.val) :
    insertRow station row entries = (station, row) :: entries := by
  cases entries with
  | nil => rfl
  | cons entry rest =>
      rcases entry with ⟨key, held⟩
      have less := before (key, held) (by simp)
      simp [insertRow, less]

private theorem insertRow_selectedRows
    (source : List (Std.U32 × State)) (roster : Finset Std.U32)
    (station : Std.U32) (ordered : RowsOrdered source) :
    (match lookupRow station source with
      | none => selectedRows source roster
      | some row => insertRow station row (selectedRows source roster)) =
      selectedRows source (insert station roster) := by
  induction source with
  | nil => simp [lookupRow, selectedRows]
  | cons entry rest ih =>
      rcases entry with ⟨key, row⟩
      simp only [RowsOrdered, List.map_cons, List.pairwise_cons] at ordered
      rcases ordered with ⟨keyBefore, restOrdered⟩
      rcases lt_trichotomy station.val key.val with less | equal | greater
      · have absent : ∀ following ∈ (key, row) :: rest,
            following.1 ≠ station := by
          intro following member same
          rcases List.mem_cons.mp member with head | inRest
          · cases head
            have keyEq : key = station := by simpa using same
            have cycle := less
            rw [keyEq] at cycle
            exact (Nat.lt_irrefl _ cycle).elim
          · rcases following with ⟨followingKey, followingRow⟩
            have keyLt := keyBefore followingKey.val
                (List.mem_map.mpr ⟨(followingKey, followingRow), inRest, rfl⟩)
            have followingEq : followingKey = station := by simpa using same
            have cycle : station.val < station.val := by
              simpa [followingEq] using less.trans keyLt
            exact (Nat.lt_irrefl _ cycle).elim
        rw [show lookupRow station ((key, row) :: rest) = none by
          simp [lookupRow, less]]
        exact (selectedRows_cons_absent ((key, row) :: rest) roster station
          absent).symm
      · have same : station = key := UScalar.eq_of_val_eq equal
        subst key
        have restAbsent : ∀ following ∈ rest, following.1 ≠ station := by
          intro following member same
          have stationLt := keyBefore following.1.val
            (List.mem_map.mpr ⟨following, member, rfl⟩)
          rw [same] at stationLt
          omega
        have restUnchanged :=
          selectedRows_cons_absent rest roster station restAbsent
        by_cases selected : station ∈ roster
        · rw [show lookupRow station ((station, row) :: rest) = some row by
            simp [lookupRow]]
          simp only
          rw [show selectedRows ((station, row) :: rest) roster =
              (station, row) :: selectedRows rest roster by
            simp [selectedRows, selected]]
          rw [show insertRow station row
              ((station, row) :: selectedRows rest roster) =
              (station, row) :: selectedRows rest roster by simp [insertRow]]
          rw [show selectedRows ((station, row) :: rest) (insert station roster) =
              (station, row) :: selectedRows rest (insert station roster) by
            simp [selectedRows]]
          exact congrArg (List.cons (station, row)) restUnchanged.symm
        · have restAbove : ∀ following ∈ selectedRows rest roster,
              station.val < following.1.val := by
            intro following member
            exact keyBefore following.1.val
              (List.mem_map.mpr ⟨following,
                List.mem_of_mem_filter member, rfl⟩)
          rw [show lookupRow station ((station, row) :: rest) = some row by
            simp [lookupRow]]
          simp only
          rw [show selectedRows ((station, row) :: rest) roster =
              selectedRows rest roster by simp [selectedRows, selected]]
          rw [insertRow_before _ station row restAbove]
          rw [show selectedRows ((station, row) :: rest) (insert station roster) =
              (station, row) :: selectedRows rest (insert station roster) by
            simp [selectedRows]]
          exact congrArg (List.cons (station, row)) restUnchanged.symm
      · have notLess : ¬station.val < key.val := by omega
        have notEqual : station.val ≠ key.val := by omega
        have keyNeStation : key ≠ station := by
          intro same
          subst station
          omega
        rw [show lookupRow station ((key, row) :: rest) =
            lookupRow station rest by simp [lookupRow, notLess, notEqual]]
        by_cases selected : key ∈ roster
        · rw [show selectedRows ((key, row) :: rest) roster =
              (key, row) :: selectedRows rest roster by
            simp [selectedRows, selected]]
          rw [show selectedRows ((key, row) :: rest) (insert station roster) =
              (key, row) :: selectedRows rest (insert station roster) by
            simp [selectedRows, selected, keyNeStation]]
          cases found : lookupRow station rest with
          | none =>
              have step := ih restOrdered
              rw [found] at step
              exact congrArg (List.cons (key, row)) step
          | some incoming =>
              have step := ih restOrdered
              rw [found] at step
              simp only at step ⊢
              rw [insertRow.eq_def]
              simp only [notLess, notEqual, if_false]
              exact congrArg (List.cons (key, row)) step
        · rw [show selectedRows ((key, row) :: rest) roster =
              selectedRows rest roster by simp [selectedRows, selected]]
          rw [show selectedRows ((key, row) :: rest) (insert station roster) =
              selectedRows rest (insert station roster) by
            simp [selectedRows, selected, keyNeStation]]
          exact ih restOrdered

private theorem selectedRows_canonical
    (source : List (Std.U32 × State)) (roster : Finset Std.U32)
    (canonical : WholeCanonical
      ({ stations := { entries := source } } : WholeState)) :
    WholeCanonical ({ stations := { entries := selectedRows source roster } } :
      WholeState) := by
  induction source with
  | nil => simp [selectedRows, WholeCanonical, RowsOrdered]
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      simp only [WholeCanonical, RowsOrdered, List.map_cons,
        List.pairwise_cons] at canonical
      rcases canonical with ⟨⟨before, restOrdered⟩, valid⟩
      have restValid : ∀ entry ∈ rest,
          Canonical entry.2 ∧ (denote entry.2).Nonempty := by
        intro following member
        exact valid following (by simp [member])
      have restCanonical : WholeCanonical
          ({ stations := { entries := rest } } : WholeState) :=
        ⟨restOrdered, restValid⟩
      have filteredRest := ih restCanonical
      by_cases selected : station ∈ roster
      · simp only [selectedRows, List.filter_cons, selected, decide_true,
          if_true, WholeCanonical, RowsOrdered, List.map_cons,
          List.pairwise_cons]
        refine ⟨⟨?_, filteredRest.1⟩, ?_⟩
        · intro value member
          rcases List.mem_map.mp member with ⟨following, inFiltered, rfl⟩
          exact before following.1.val
            (List.mem_map.mpr ⟨following, List.mem_of_mem_filter inFiltered, rfl⟩)
        · intro following member
          rcases List.mem_cons.mp member with rfl | inRest
          · exact valid (station, row) (by simp)
          · exact filteredRest.2 following inRest
      · simpa [selectedRows, selected] using filteredRest

private theorem restrictFold_exact
    (sourceEntries : List (Std.U32 × State))
    (schedule : List Std.U32) (consumed : Finset Std.U32)
    (ordered : RowsOrdered sourceEntries) :
    List.foldlM
        (restrictStep
          ({ stations := { entries := sourceEntries } } : WholeState))
        ({ stations := { entries := selectedRows sourceEntries consumed } } :
          WholeState)
        schedule =
      ok ({ stations := { entries :=
        (selectedRows sourceEntries (consumed ∪ schedule.toFinset)) } } :
          WholeState) := by
  induction schedule generalizing consumed with
  | nil => simp [List.foldlM_nil, pure]
  | cons station rest ih =>
      simp only [List.foldlM_cons]
      rw [restrictStep_entries]
      simp only [bind_tc_ok]
      rw [insertRow_selectedRows sourceEntries consumed station ordered]
      rw [ih (insert station consumed)]
      congr 4
      ext key
      simp

/-- Every finite successful schedule returns exactly the source rows named by
    the schedule, independent of order and multiplicity. -/
theorem restrictSchedule_exact (source : WholeState) (schedule : List Std.U32)
    (canonical : WholeCanonical source) :
    restrictSchedule source schedule =
      ok ({ stations := { entries :=
        (selectedRows source.stations.entries schedule.toFinset) } } : WholeState) := by
  rcases source with ⟨⟨sourceEntries⟩⟩
  unfold restrictSchedule
  rw [show minerva.metis.dot_set.dot_set_new_extraction_root =
      ok ({ stations := { entries := [] } } : WholeState) by rfl]
  simp only [bind_tc_ok]
  simpa [selectedRows] using
    restrictFold_exact sourceEntries schedule ∅ canonical.1

/-- Restriction preserves ordered canonical nonempty rows. -/
theorem restrictSchedule_canonical (source : WholeState)
    (schedule : List Std.U32) (canonical : WholeCanonical source) :
    restrictSchedule source schedule ⦃ WholeCanonical ⦄ := by
  rw [restrictSchedule_exact source schedule canonical]
  exact selectedRows_canonical source.stations.entries schedule.toFinset canonical

/-- Exact station-fiber denotation for a finite consumed schedule. -/
theorem mem_restrictSchedule_iff (source result : WholeState)
    (schedule : List Std.U32) (run : restrictSchedule source schedule = ok result)
    (canonical : WholeCanonical source)
    (tagged : Nat × Nat) :
    tagged ∈ (denoteWhole result).dots ↔
      tagged ∈ (denoteWhole source).dots ∧
        ∃ station ∈ schedule, tagged.1 = station.val := by
  rw [restrictSchedule_exact source schedule canonical] at run
  cases run
  change tagged ∈ (denoteRows
      (selectedRows source.stations.entries schedule.toFinset)).dots ↔ _
  change _ ↔ tagged ∈ (denoteRows source.stations.entries).dots ∧ _
  rw [mem_denoteRows_iff, mem_denoteRows_iff]
  simp only [selectedRows, List.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨station, row, ⟨inSource, inSchedule⟩, sameStation, inRow⟩
    exact ⟨⟨station, row, inSource, sameStation, inRow⟩,
      station, of_decide_eq_true inSchedule, sameStation⟩
  · rintro ⟨⟨station, row, inSource, sameStation, inRow⟩,
      selected, inSchedule, selectedEq⟩
    have same : station = selected := UScalar.eq_of_val_eq
      (sameStation.symm.trans selectedEq)
    subst selected
    exact ⟨station, row, ⟨inSource, decide_eq_true inSchedule⟩,
      sameStation, inRow⟩

/-- Semantic station-fiber selection over the proof carrier. -/
def restrictSupport (support : WholeSupport) (roster : Finset Std.U32) :
    WholeSupport :=
  ⟨support.dots.filter fun tagged =>
    ∃ station ∈ roster, tagged.1 = station.val⟩

/-- The schedule result denotes exactly semantic station-fiber selection. -/
theorem denote_restrictSchedule (source result : WholeState)
    (schedule : List Std.U32) (run : restrictSchedule source schedule = ok result)
    (canonical : WholeCanonical source) :
    denoteWhole result = restrictSupport (denoteWhole source) schedule.toFinset := by
  apply pure.FrameSupport.ext
  ext tagged
  rw [mem_restrictSchedule_iff source result schedule run canonical]
  simp [restrictSupport]

/-- Selection distributes over station-tagged union. -/
theorem restrictSupport_merge (left right : WholeSupport)
    (roster : Finset Std.U32) :
    restrictSupport (pure.FrameSupport.merge left right) roster =
      pure.FrameSupport.merge (restrictSupport left roster)
        (restrictSupport right roster) := by
  apply pure.FrameSupport.ext
  ext tagged
  simp only [restrictSupport, pure.FrameSupport.merge_dots,
    Finset.mem_filter, Finset.mem_union]
  aesop

/-- Selection distributes over station-tagged intersection. -/
theorem restrictSupport_intersection (left right : WholeSupport)
    (roster : Finset Std.U32) :
    restrictSupport (pure.FrameSupport.intersection left right) roster =
      pure.FrameSupport.intersection (restrictSupport left roster)
        (restrictSupport right roster) := by
  apply pure.FrameSupport.ext
  ext tagged
  simp [restrictSupport, pure.FrameSupport.intersection_dots, and_assoc]

/-- Repeated selection composes by roster intersection. -/
theorem restrictSupport_compose (support : WholeSupport)
    (first second : Finset Std.U32) :
    restrictSupport (restrictSupport support first) second =
      restrictSupport support (first ∩ second) := by
  apply pure.FrameSupport.ext
  ext tagged
  simp only [restrictSupport, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨⟨member, station, inFirst, stationEq⟩,
      selected, inSecond, selectedEq⟩
    have same : station = selected := UScalar.eq_of_val_eq
      (stationEq.symm.trans selectedEq)
    subst selected
    exact ⟨member, station, ⟨inFirst, inSecond⟩, stationEq⟩
  · rintro ⟨member, station, ⟨inFirst, inSecond⟩, stationEq⟩
    exact ⟨⟨member, station, inFirst, stationEq⟩,
      station, inSecond, stationEq⟩

def rosterContains (roster : Finset Std.U32) (station : Nat) : Prop :=
  ∃ key ∈ roster, station = key.val

noncomputable instance rosterContainsDecidable
    (roster : Finset Std.U32) (station : Nat) :
    Decidable (rosterContains roster station) :=
  Classical.propDecidable _

/-- Selection preserves a named station fiber exactly and clears every other
    fiber. This entails exact floor, high-water, and hole projection. -/
theorem atStation_restrictSupport (support : WholeSupport)
    (roster : Finset Std.U32) (station : Nat) :
    pure.FrameSupport.atStation (restrictSupport support roster) station =
      if rosterContains roster station then
        pure.FrameSupport.atStation support station
      else ∅ := by
  apply Finset.ext
  intro counter
  by_cases selected : rosterContains roster station
  · rw [if_pos selected]
    rw [pure.FrameSupport.mem_atStation_iff,
      pure.FrameSupport.mem_atStation_iff]
    simp only [restrictSupport, Finset.mem_filter]
    exact and_iff_left selected
  · rw [if_neg selected]
    rw [pure.FrameSupport.mem_atStation_iff]
    simp only [restrictSupport, Finset.mem_filter]
    constructor
    · rintro ⟨_, witness⟩
      exact (selected witness).elim
    · intro impossible
      simp at impossible

theorem floorAt_restrictSupport (support : WholeSupport)
    (roster : Finset Std.U32) (station : Nat) :
    pure.FrameSupport.floorAt (restrictSupport support roster) station =
      if rosterContains roster station then
        pure.FrameSupport.floorAt support station
      else 0 := by
  unfold pure.FrameSupport.floorAt
  rw [atStation_restrictSupport]
  split <;> simp [MinervaOrder.FiniteSupport.floor]

/-- High water uses zero for a missing station, matching the Rust vector read. -/
def highWaterAt (support : WholeSupport) (station : Nat) : Nat :=
  (pure.FrameSupport.atStation support station).sup id

theorem highWaterAt_restrictSupport (support : WholeSupport)
    (roster : Finset Std.U32) (station : Nat) :
    highWaterAt (restrictSupport support roster) station =
      if rosterContains roster station then highWaterAt support station else 0 := by
  unfold highWaterAt
  rw [atStation_restrictSupport]
  split <;> simp

/-- Restricting witnessed embedding selects exactly the scheduled cut fibers. -/
theorem restrictSchedule_witnessed_denotation
    (cut : minerva.metis.attest.Cut) (source result : WholeState)
    (schedule : List Std.U32) (sourceCanonical : WholeCanonical source)
    (sourceMeaning : denoteWhole source = CutSupport cut)
    (run : restrictSchedule source schedule = ok result) :
    denoteWhole result = restrictSupport (CutSupport cut) schedule.toFinset := by
  rw [denote_restrictSchedule source result schedule run sourceCanonical,
    sourceMeaning]

/-- Exact source-row selection preserves witnessed embedding's empty
    exception sets. -/
theorem restrictSchedule_witnessed_no_exceptions
    (cut : minerva.metis.attest.Cut) (source result : WholeState)
    (schedule : List Std.U32) (sourceCanonical : WholeCanonical source)
    (embedded : EmbedsCut cut source)
    (run : restrictSchedule source schedule = ok result) :
    ∀ entry ∈ result.stations.entries, entry.2.above.entries = [] := by
  rw [restrictSchedule_exact source schedule sourceCanonical] at run
  cases run
  intro entry member
  have inSource : entry ∈ source.stations.entries :=
    List.mem_of_mem_filter member
  rw [embedded] at inSource
  rcases List.mem_map.mp inSource with ⟨cutEntry, _, same⟩
  rw [← same]

/-- Schedule order and duplicates are observationally irrelevant. -/
theorem restrictSchedule_eq_of_toFinset_eq (source : WholeState)
    (left right : List Std.U32) (canonical : WholeCanonical source)
    (sameRoster : left.toFinset = right.toFinset) :
    restrictSchedule source left = restrictSchedule source right := by
  rw [restrictSchedule_exact source left canonical,
    restrictSchedule_exact source right canonical, sameRoster]

end Station

/-! Finite-schedule restriction adds no axioms beyond executable collections. -/

/-- info: 'Station.restrictStep_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictStep_entries

/-- info: 'Station.restrictSupport_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSupport_merge

/-- info: 'Station.restrictSupport_intersection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSupport_intersection

/-- info: 'Station.atStation_restrictSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.atStation_restrictSupport

/-- info: 'Station.floorAt_restrictSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.floorAt_restrictSupport

/-- info: 'Station.highWaterAt_restrictSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.highWaterAt_restrictSupport

/-- info: 'Station.restrictSchedule_witnessed_denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSchedule_witnessed_denotation

/-- info: 'Station.restrictSchedule_witnessed_no_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSchedule_witnessed_no_exceptions

/-- info: 'Station.restrictSchedule_eq_of_toFinset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSchedule_eq_of_toFinset_eq

/-- info: 'Station.restrictSchedule_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSchedule_exact

/-- info: 'Station.restrictSchedule_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSchedule_canonical

/-- info: 'Station.mem_restrictSchedule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.mem_restrictSchedule_iff

/-- info: 'Station.denote_restrictSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.denote_restrictSchedule

/-- info: 'Station.restrictSupport_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.restrictSupport_compose
