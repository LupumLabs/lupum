import Station.StructuralReaders
import CollectionBounds
import ScalarSaturation
import Minerva.Verification.Rhapsody.Context

/-! Actual structural readers over the existing executable collection models.
Native collection realization, borrowing and translation adequacy remain separate. -/

namespace Minerva.Verification.Rhapsody.StructuralReaders

open Aeneas Aeneas.Std Result ControlFlow
open minerva Station Context

/-- Each native collection len can be represented, without requiring the sum to fit. -/
def RowsWithin (entries : List (U32 × State)) : Prop :=
  ∀ entry ∈ entries, entry.2.above.entries.length ≤ Usize.max

def Within (context : WholeState) : Prop :=
  storedStations context ≤ Usize.max ∧ RowsWithin context.stations.entries

private theorem cap_add (cap left right tail : Nat) :
    min cap (min cap (left + right) + tail) = min cap (left + (right + tail)) := by
  omega

/-- The captured loop normally returns the saturated sum under individual len
premises. The total is a Nat count and need not fit usize. -/
theorem exceptions_loop_complete (entries : List (U32 × State)) (count : Usize)
    (within : RowsWithin entries) :
    ∃ output,
      metis.dot_set.reads.DotSet.exceptions_len_loop { remaining := entries } count = ok output ∧
      output.val = min Usize.max (count.val + (entries.map fun entry => entry.2.above.entries.length).sum) := by
  induction entries generalizing count with
  | nil =>
      refine ⟨count, ?_, ?_⟩
      · unfold metis.dot_set.reads.DotSet.exceptions_len_loop
        rw [loop]
        simp [metis.dot_set.reads.DotSet.exceptions_len_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
      · simp only [List.map_nil, List.sum_nil, Nat.add_zero]
        exact (min_eq_right (by scalar_tac)).symm
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      have rowWithin := within (station, row) (by simp)
      obtain ⟨length, lengthCall, lengthValue⟩ := WP.spec_imp_exists
        (MinervaExtract.CollectionBounds.btree_set_len_exact row.above rowWithin)
      let next := core.num.Usize.saturating_add count length
      obtain ⟨output, completed, outputValue⟩ := ih next (fun other member => within other (by simp [member]))
      refine ⟨output, ?_, ?_⟩
      · have body : metis.dot_set.reads.DotSet.exceptions_len_loop.body
            { remaining := (station, row) :: rest } count = ok (cont ({ remaining := rest }, next)) := by
          simp [metis.dot_set.reads.DotSet.exceptions_len_loop.body,
            alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
            lengthCall, next, lift]
        unfold metis.dot_set.reads.DotSet.exceptions_len_loop
        rw [loop]
        simp only [body]
        unfold metis.dot_set.reads.DotSet.exceptions_len_loop at completed
        exact completed
      · rw [outputValue]
        simp only [List.map_cons, List.sum_cons]
        change min Usize.max ((UScalar.saturating_add count length).val + _) = _
        rw [MinervaExtract.ScalarSaturation.usize_saturating_add_val, lengthValue, cap_add]

/-- Exact actual map length under representability. -/
theorem station_count_complete (context : WholeState) (within : storedStations context ≤ Usize.max) :
    ∃ count, metis.dot_set.reads.DotSet.station_count context = ok count ∧
      count.val = storedStations context := by
  simpa [metis.dot_set.reads.DotSet.station_count, storedStations] using
    WP.spec_imp_exists (MinervaExtract.CollectionBounds.btree_map_len_exact context.stations within)

/-- Exact actual saturated exception count, rather than unconditional Nat equality. -/
theorem exceptions_len_complete (context : WholeState) (within : RowsWithin context.stations.entries) :
    ∃ count, metis.dot_set.reads.DotSet.exceptions_len context = ok count ∧
      count.val = min (storedExceptions context) Usize.max := by
  obtain ⟨count, call, value⟩ := exceptions_loop_complete context.stations.entries 0#usize within
  refine ⟨count, ?_, ?_⟩
  · simpa [metis.dot_set.reads.DotSet.exceptions_len,
      SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter] using call
  · simpa [storedExceptions, min_comm] using value

/-- Both actual consuming reader contacts retain the literal input context and
report the connected Nat observations under separate collection-len premises. -/
theorem complete (context : WholeState) (within : Within context) :
    ∃ stations exceptions,
      metis.dot_set.reads.dot_set_station_count_extraction_root context = ok (context, stations) ∧
      metis.dot_set.reads.dot_set_exceptions_len_extraction_root context = ok (context, exceptions) ∧
      stations.val = storedStations context ∧
      exceptions.val = min (storedExceptions context) Usize.max := by
  obtain ⟨stations, stationCall, stationValue⟩ := station_count_complete context within.1
  obtain ⟨exceptions, exceptionCall, exceptionValue⟩ := exceptions_len_complete context within.2
  exact ⟨stations, exceptions, by simp [metis.dot_set.reads.dot_set_station_count_extraction_root, stationCall],
    by simp [metis.dot_set.reads.dot_set_exceptions_len_extraction_root, exceptionCall],
    stationValue, exceptionValue⟩

/-- Unsupported model lengths fail in Aeneas before an ordinary Rust limit Result. -/
theorem station_count_model_failure (context : WholeState)
    (tooLarge : Usize.max < storedStations context) :
    metis.dot_set.reads.DotSet.station_count context = fail .maximumSizeExceeded := by
  change Usize.max < context.stations.entries.length at tooLarge
  simp [metis.dot_set.reads.DotSet.station_count, alloc.collections.btree.map.BTreeMap.len,
    Nat.not_le.mpr tooLarge]

/-- An unrepresentable row length fails before the saturating step; it is not
ordinary Rust LimitExceeded and does not model a realizable huge native set. -/
theorem exception_head_model_failure (entry : U32 × State) (rest : List (U32 × State))
    (count : Usize) (tooLarge : Usize.max < entry.2.above.entries.length) :
    metis.dot_set.reads.DotSet.exceptions_len_loop.body { remaining := entry :: rest } count =
      fail .maximumSizeExceeded := by
  rcases entry with ⟨station, row⟩
  simp [metis.dot_set.reads.DotSet.exceptions_len_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    alloc.collections.btree.set.BTreeSet.len, Nat.not_le.mpr tooLarge]

/-- Every nonmax exception ceiling tests the unsaturated Nat sum exactly. -/
theorem nonmax_exception_ceiling (total : Nat) (limit : Usize) (nonmax : limit.val < Usize.max) :
    min total Usize.max ≤ limit.val ↔ total ≤ limit.val := by
  omega

/-- At MAX, the observed saturated value always fits; this does not imply the
Nat sum fits, nor does it assert native realization of oversized model containers. -/
theorem max_exception_ceiling (total : Nat) :
    min total Usize.max ≤ Usize.max := min_le_right _ _

end Minerva.Verification.Rhapsody.StructuralReaders

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.exceptions_loop_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.exceptions_loop_complete

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.station_count_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.station_count_complete

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.exceptions_len_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.exceptions_len_complete

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.complete

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.station_count_model_failure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.station_count_model_failure

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.exception_head_model_failure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.exception_head_model_failure

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.nonmax_exception_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.nonmax_exception_ceiling

/-- info: 'Minerva.Verification.Rhapsody.StructuralReaders.max_exception_ceiling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.StructuralReaders.max_exception_ceiling
