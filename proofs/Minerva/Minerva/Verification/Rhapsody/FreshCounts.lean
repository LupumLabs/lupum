import Station.Observations
import Station.Extensionality
import Minerva.Verification.DotSetNextDot
import Minerva.Verification.Rhapsody.Context

/-! Exact stored counts for actual fresh insertion. Nat counts, native length
representability and allocation/translation adequacy are distinct obligations.
The proofs do not enumerate compact prefixes. -/

open Aeneas Aeneas.Std Result
open minerva Station

set_option maxHeartbeats 3000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.Rhapsody.FreshCounts
open Context
open Minerva.Verification.DotSetNextDot
open Minerva.Order.FiniteSupportConstructors

attribute [local simp] mem_unionNat mem_interval mem_ofNatList ofNatList_nil
  unionNat_empty MinervaExtract.ScalarLiterals.zeroU64

def missingWriter (context : WholeState) (station : U32) : Bool :=
  (lookupRow station context.stations.entries).isNone

def sparseWriter (context : WholeState) (station : U32) : Bool :=
  match lookupRow station context.stations.entries with
  | none => false
  | some row => decide (row.floor.val < (highWaterWord row).val)

def Fresh (context : WholeState) (dot : metis.dot.Dot) : Prop :=
  dot.counter.val.val = (highWater context dot.station).val + 1

theorem row_sparse_iff (row : State) (canonical : Canonical row) :
    row.floor.val < (highWaterWord row).val ↔ row.above.entries ≠ [] := by
  by_cases empty : row.above.entries = []
  · simp [highWaterWord, empty]
  · let last := row.above.entries.getLast empty
    have lastOption : row.above.entries.getLast? = some last :=
      List.getLast?_eq_some_getLast empty
    have lastMember : last ∈ row.above.entries := List.getLast_mem _
    have above := canonical.1 last lastMember
    simp only [highWaterWord, lastOption, Option.getD_some]
    exact iff_of_true (by omega) empty

/-- Stored canonical rows are inhabited, including sparse rows with zero floor. -/
theorem stored_row_nonempty (context : WholeState) (station : U32) (row : State)
    (canonical : WholeCanonical context)
    (found : lookupRow station context.stations.entries = some row) :
    Canonical row ∧ (denote row).Nonempty := by
  exact canonical.2 (station, row)
    (lookupRow_eq_some_mem station row context.stations.entries found)

/-- A dense stored row cannot be the empty zero row. -/
theorem stored_dense_floor_positive (context : WholeState) (station : U32) (row : State)
    (canonical : WholeCanonical context)
    (found : lookupRow station context.stations.entries = some row)
    (empty : row.above.entries = []) : 0 < row.floor.val := by
  obtain ⟨counter, member⟩ := (stored_row_nonempty context station row canonical found).2
  simp [denote, exceptionDots, empty] at member
  omega

private theorem member_le_high (row : State) (canonical : Canonical row)
    (counter : Counter) (member : counter ∈ row.above.entries) :
    counter.val ≤ (highWaterWord row).val := by
  have above := canonical.1 counter member
  exact (highWaterWord_spec row canonical).1 counter.val
    ((counter_mem_denote counter row (by omega)).mpr (Or.inr member))

private def extendedRow (row : State) (counter : NonzeroCounter) : State :=
  if row.above.entries = [] then
    { floor := counter.val, above := { entries := [] } }
  else
    { floor := row.floor, above := { entries := row.above.entries ++ [counter.val] } }

private theorem extended_canonical (row : State) (counter : NonzeroCounter)
    (canonical : Canonical row)
    (fresh : counter.val.val = (highWaterWord row).val + 1) :
    Canonical (extendedRow row counter) := by
  by_cases empty : row.above.entries = []
  · simp [extendedRow, empty, Canonical, Ordered]
  · have highAbove := (row_sparse_iff row canonical).mpr empty
    have allBefore : ∀ held ∈ row.above.entries, held.val < counter.val.val := by
      intro held member
      have bound := member_le_high row canonical held member
      omega
    simp only [extendedRow, empty, if_false, Canonical]
    constructor
    · intro held member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with old | same
      · exact canonical.1 held old
      · subst held
        omega
    · simpa [Ordered, List.pairwise_append] using And.intro canonical.2 allBefore

private theorem extended_denote (row : State) (counter : NonzeroCounter)
    (fresh : counter.val.val = (highWaterWord row).val + 1) :
    denote (extendedRow row counter) = insert counter.val.val (denote row) := by
  by_cases empty : row.above.entries = []
  · have successor : counter.val.val = row.floor.val + 1 := by
      simpa [highWaterWord, empty] using fresh
    ext value
    simp only [extendedRow, empty, if_true, denote, exceptionDots,
      List.map_nil, mem_unionNat, mem_interval, mem_ofNatList, List.not_mem_nil,
      or_false, Finset.mem_insert]
    omega
  · ext value
    simp [extendedRow, empty, denote, exceptionDots, or_assoc, or_left_comm, or_comm]

private theorem method_normal (row : State) (counter : NonzeroCounter)
    (canonical : Canonical row) :
    ∃ novel output,
      metis.dot_set.station.StationDots.insert row counter = ok (novel, output) ∧
      Canonical output ∧ denote output = insert counter.val.val (denote row) ∧
      novel = decide (counter.val.val ∉ denote row) := by
  have spec := insert_spec row counter canonical
  unfold metis.dot_set.station.station_dots_insert_extraction_root at spec
  cases call : metis.dot_set.station.StationDots.insert row counter with
  | fail error => simp [call] at spec
  | div => simp [call] at spec
  | ok result =>
      rcases result with ⟨novel, output⟩
      simp only [call, bind_tc_ok, WP.spec_ok] at spec
      change Canonical output ∧ denote output = insert counter.val.val (denote row) ∧
        novel = decide (counter.val.val ∉ denote row) ∧ row.floor.val ≤ output.floor.val at spec
      exact ⟨novel, output, rfl, spec.1, spec.2.1, spec.2.2.1⟩

/-- The actual row insertion adds no exception to a dense row, and one exception
above the old maximum to a sparse row. It removes no old exception. -/
theorem row_fresh_counts (row : State) (counter : NonzeroCounter)
    (canonical : Canonical row)
    (fresh : counter.val.val = (highWaterWord row).val + 1) :
    ∃ output,
      metis.dot_set.station.StationDots.insert row counter = ok (true, output) ∧
      Canonical output ∧
      output.above.entries.length = row.above.entries.length +
        if row.above.entries = [] then 0 else 1 := by
  obtain ⟨novel, output, call, outputCanonical, outputMeaning, novelty⟩ :=
    method_normal row counter canonical
  have missing : counter.val.val ∉ denote row := by
    intro member
    have bound := (highWaterWord_spec row canonical).1 counter.val.val member
    omega
  have same : output = extendedRow row counter :=
    Station.eq_of_denote_eq outputCanonical (extended_canonical row counter canonical fresh)
      (outputMeaning.trans (extended_denote row counter fresh).symm)
  subst output
  have novelTrue : novel = true := by simpa [missing] using novelty
  refine ⟨extendedRow row counter, ?_, extended_canonical row counter canonical fresh, ?_⟩
  · simpa [novelTrue] using call
  by_cases empty : row.above.entries = [] <;> simp [extendedRow, empty]


private theorem length_insertRow (station : U32) (row : State)
    (entries : List (U32 × State)) :
    (insertRow station row entries).length = entries.length +
      if (lookupRow station entries).isNone then 1 else 0 := by
  induction entries with
  | nil => simp [insertRow, lookupRow]
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      by_cases less : station.val < key.val
      · simp [insertRow, lookupRow, less]
      · by_cases equal : station.val = key.val
        · simp [insertRow, lookupRow, less, equal]
        · simp only [insertRow, lookupRow, less, equal, if_false, List.length_cons, ih]
          omega

private def exceptionSum (entries : List (U32 × State)) : Nat :=
  (entries.map fun entry => entry.2.above.entries.length).sum

private theorem sum_insertRow (station : U32) (row : State)
    (entries : List (U32 × State)) :
    exceptionSum (insertRow station row entries) +
      ((lookupRow station entries).getD
        { floor := 0#u64, above := { entries := [] } }).above.entries.length =
      exceptionSum entries + row.above.entries.length := by
  induction entries with
  | nil => simp [insertRow, lookupRow, exceptionSum]
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      by_cases less : station.val < key.val
      · simp [insertRow, lookupRow, less, exceptionSum, Nat.add_comm, Nat.add_left_comm]
      · by_cases equal : station.val = key.val
        · simp [insertRow, lookupRow, less, equal, exceptionSum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · simp only [insertRow, lookupRow, less, equal, if_false]
          simp only [exceptionSum, List.map_cons, List.sum_cons] at ih ⊢
          omega

/-- Actual whole insertion constructs the exact stored-count increments for a
fresh local event. Canonicality includes ordered unique keys and nonempty rows. -/
theorem insert_fresh_counts (context : WholeState) (dot : metis.dot.Dot)
    (canonical : WholeCanonical context) (fresh : Fresh context dot) :
    ∃ projected,
      metis.dot_set.DotSet.insert context dot = ok (true, projected) ∧
      WholeCanonical projected ∧
      storedStations projected = storedStations context +
        (if missingWriter context dot.station then 1 else 0) ∧
      storedExceptions projected = storedExceptions context +
        (if sparseWriter context dot.station then 1 else 0) := by
  let old : State := (lookupRow dot.station context.stations.entries).getD
    { floor := 0#u64, above := { entries := [] } }
  have oldCanonical : Canonical old := by
    cases found : lookupRow dot.station context.stations.entries with
    | none => simp [old, found, Canonical, Ordered]
    | some row => simpa [old, found] using (stored_row_nonempty context dot.station row canonical found).1
  have oldFresh : dot.counter.val.val = (highWaterWord old).val + 1 := by
    cases found : lookupRow dot.station context.stations.entries <;>
      simpa [Fresh, highWater, old, found, highWaterWord] using fresh
  obtain ⟨row, rowCall, rowCanonical, rowLength⟩ := row_fresh_counts old dot.counter oldCanonical oldFresh
  let projected : WholeState :=
    { stations := { entries := insertRow dot.station row context.stations.entries } }
  have insertCall : metis.dot_set.DotSet.insert context dot = ok (true, projected) := by
    rw [dot_set_insert_decompose]
    change (do
      let (novel, result) ← metis.dot_set.station.StationDots.insert old dot.counter
      ok (novel, ({ stations := { entries := insertRow dot.station result context.stations.entries } } : WholeState))) = _
    simp [rowCall, projected]
  have insertedSpec := dot_set_insert_method_spec context dot canonical
  simp only [insertCall, WP.spec_ok] at insertedSpec
  refine ⟨projected, insertCall, insertedSpec.1, ?_, ?_⟩
  · exact length_insertRow dot.station row context.stations.entries
  · have sumEq := sum_insertRow dot.station row context.stations.entries
    have oldSparse : (if old.above.entries = [] then 0 else 1) =
        (if sparseWriter context dot.station then 1 else 0) := by
      cases found : lookupRow dot.station context.stations.entries with
      | none => simp [old, sparseWriter, found]
      | some held =>
          have heldCanonical := (stored_row_nonempty context dot.station held canonical found).1
          have sparse := row_sparse_iff held heldCanonical
          by_cases empty : held.above.entries = [] <;>
            simp [old, sparseWriter, found, empty, sparse]
    change exceptionSum (insertRow dot.station row context.stations.entries) =
      exceptionSum context.stations.entries + _
    change exceptionSum (insertRow dot.station row context.stations.entries) + old.above.entries.length =
      exceptionSum context.stations.entries + row.above.entries.length at sumEq
    omega

/-- A fresh U64 counter cannot extend an already maximal high water. -/
theorem fresh_below_max (context : WholeState) (dot : metis.dot.Dot)
    (fresh : Fresh context dot) : (highWater context dot.station).val < U64.max := by
  have bound : dot.counter.val.val ≤ U64.max := by scalar_tac
  change dot.counter.val.val = (highWater context dot.station).val + 1 at fresh
  omega

/-- info: 'Minerva.Verification.Rhapsody.FreshCounts.insert_fresh_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.FreshCounts.insert_fresh_counts
/-- info: 'Minerva.Verification.Rhapsody.FreshCounts.fresh_below_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.FreshCounts.fresh_below_max

/-- info: 'Minerva.Verification.Rhapsody.FreshCounts.row_sparse_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.FreshCounts.row_sparse_iff
/-- info: 'Minerva.Verification.Rhapsody.FreshCounts.stored_row_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.FreshCounts.stored_row_nonempty
/-- info: 'Minerva.Verification.Rhapsody.FreshCounts.stored_dense_floor_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.FreshCounts.stored_dense_floor_positive
/-- info: 'Minerva.Verification.Rhapsody.FreshCounts.row_fresh_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.FreshCounts.row_fresh_counts
end Minerva.Verification.Rhapsody.FreshCounts
