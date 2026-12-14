import Minerva.Verification.DotSetInplace
import Minerva.Order.FiniteSupportCompatibility

/-! Returned-value and backward-fragment controls for the generated in-place merge. -/

open Aeneas Aeneas.Std Result ControlFlow
open minerva Station
open Minerva.Verification.DotSetInplace
open alloc.collections.btree.map alloc.collections.btree.map.entry

set_option maxHeartbeats 2000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.DotSetInplaceExamples

attribute [local simp] Minerva.Order.FiniteSupportCompatibility.unionNat_exact
  Minerva.Order.FiniteSupportCompatibility.unionPair_exact
  Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
  Minerva.Order.FiniteSupportCompatibility.interval_exact
  Minerva.Order.FiniteSupportCompatibility.tag_exact

def empty : WholeState := { stations := { entries := [] } }
def rowOne : State := { floor := 1#u64, above := { entries := [] } }
def rowTwo : State := { floor := 2#u64, above := { entries := [] } }
def rowFive : State := { floor := 5#u64, above := { entries := [] } }
def gapLeft : State := { floor := 1#u64, above := { entries := [3#u64, 5#u64] } }
def gapRight : State := { floor := 2#u64, above := { entries := [4#u64] } }
def singleton (station : Std.U32) (row : State) : WholeState :=
  { stations := { entries := [(station, row)] } }

private theorem expected_return (left right expected : WholeState)
    (leftCanonical : WholeCanonical left) (rightCanonical : WholeCanonical right)
    (expectedCanonical : WholeCanonical expected)
    (same : denoteWhole expected = pure.FrameSupport.merge (denoteWhole left) (denoteWhole right)) :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root left right = ok expected := by
  obtain ⟨output, call, canonical, meaning⟩ :=
    WP.spec_imp_exists (Minerva.Verification.DotSetInplace.merge_from_spec left right leftCanonical rightCanonical)
  have equal : output = expected :=
    whole_eq_of_denote_eq canonical expectedCanonical (meaning.trans same.symm)
  simpa only [equal] using call

theorem empty_right (left : WholeState) :
    metis.dot_set.algebra.DotSet.merge_from left empty = ok left := by
  unfold metis.dot_set.algebra.DotSet.merge_from empty
  simp only [SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    bind_tc_ok]
  unfold metis.dot_set.algebra.DotSet.merge_from_loop
  rw [loop]
  simp [metis.dot_set.algebra.DotSet.merge_from_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

theorem empty_inputs :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root empty empty = ok empty := by
  exact empty_right empty

theorem vacant_new_station :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root
        (singleton 2#u32 rowOne) (singleton 7#u32 rowOne) =
      ok ({ stations := { entries := [(2#u32, rowOne), (7#u32, rowOne)] } } : WholeState) := by
  apply expected_return
  · norm_num [singleton, rowOne, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [singleton, rowOne, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [rowOne, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · apply pure.FrameSupport.ext
    simp [singleton, rowOne, denoteWhole, denoteRows, taggedRow, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]

theorem occupied_existing_station :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root
        (singleton 2#u32 rowOne) (singleton 2#u32 rowTwo) =
      ok (singleton 2#u32 rowTwo) := by
  apply expected_return
  · norm_num [singleton, rowOne, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [singleton, rowTwo, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [singleton, rowTwo, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · apply pure.FrameSupport.ext
    ext tagged
    rcases tagged with ⟨station, counter⟩
    simp [singleton, rowOne, rowTwo, denoteWhole, denoteRows, taggedRow, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]

theorem overlapping_gapped_rows :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root
        (singleton 2#u32 gapLeft) (singleton 2#u32 gapRight) =
      ok (singleton 2#u32 rowFive) := by
  apply expected_return
  · norm_num [singleton, gapLeft, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [singleton, gapRight, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [singleton, rowFive, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · apply pure.FrameSupport.ext
    ext tagged
    rcases tagged with ⟨station, counter⟩
    simp [singleton, gapLeft, gapRight, rowFive, denoteWhole, denoteRows, taggedRow, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]
    omega

/-- The logical right-input observation remains the identical supplied value.
    Native shared-loan/resource conformance remains an independent boundary. -/
theorem right_input_retained :
    (do
      let output ← metis.dot_set.algebra.DotSet.merge_from
        (singleton 2#u32 gapLeft) (singleton 2#u32 gapRight)
      ok (output, singleton 2#u32 gapRight)) =
    ok (singleton 2#u32 rowFive, singleton 2#u32 gapRight) := by
  have returned := overlapping_gapped_rows
  unfold metis.dot_set.algebra.dot_set_merge_from_extraction_root at returned
  simp only [returned, bind_tc_ok]

private def faultyVacantInsert {K V A : Type}
    (cursor : VacantEntry K V A) (value : V) : Result (V × (V → VacantEntry K V A)) :=
  ok (value, fun _ => cursor)

private def emptyCursor : VacantEntry Std.U32 State Global :=
  { before := [], key := 7#u32, after := [] }

theorem faulty_identity_loses_station :
    (do
      let (value, back) ← faultyVacantInsert emptyCursor rowOne
      ok (VersionVector.CollectionModel.rebuild (.Vacant (back value)))) =
    ok ({ entries := [] } : Map) := rfl

theorem faulty_identity_distinguished :
    (do
      let (value, back) ← VacantEntry.insert core.cmp.OrdU32 core.core.clone.CloneGlobal emptyCursor rowOne
      ok (VersionVector.CollectionModel.rebuild (.Vacant (back value)))) ≠
    (do
      let (value, back) ← faultyVacantInsert emptyCursor rowOne
      ok (VersionVector.CollectionModel.rebuild (.Vacant (back value)))) := by
  simp [VacantEntry.insert, faultyVacantInsert, emptyCursor, VersionVector.CollectionModel.rebuild]

theorem occupied_old_value_and_writeback :
    (do
      let (old, changed, back) ← OccupiedEntry.insert core.cmp.OrdU32 core.core.clone.CloneGlobal
        ({ before := [], key := 2#u32, value := rowOne, after := [] } : OccupiedEntry Std.U32 State Global) rowTwo
      ok (old, VersionVector.CollectionModel.rebuild (.Occupied (back changed)))) =
    ok (rowOne, (singleton 2#u32 rowTwo).stations) := rfl

end Minerva.Verification.DotSetInplaceExamples

/-- info: 'Minerva.Verification.DotSetInplaceExamples.empty_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.empty_right
/-- info: 'Minerva.Verification.DotSetInplaceExamples.empty_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.empty_inputs
/-- info: 'Minerva.Verification.DotSetInplaceExamples.vacant_new_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.vacant_new_station
/-- info: 'Minerva.Verification.DotSetInplaceExamples.occupied_existing_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.occupied_existing_station
/-- info: 'Minerva.Verification.DotSetInplaceExamples.overlapping_gapped_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.overlapping_gapped_rows
/-- info: 'Minerva.Verification.DotSetInplaceExamples.right_input_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.right_input_retained
/-- info: 'Minerva.Verification.DotSetInplaceExamples.faulty_identity_loses_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.faulty_identity_loses_station
/-- info: 'Minerva.Verification.DotSetInplaceExamples.faulty_identity_distinguished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.faulty_identity_distinguished
/-- info: 'Minerva.Verification.DotSetInplaceExamples.occupied_old_value_and_writeback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotSetInplaceExamples.occupied_old_value_and_writeback
