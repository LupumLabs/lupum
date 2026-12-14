import Minerva.Verification.DotFunObserved
import Minerva.Order.FiniteSupportCompatibility

open Aeneas Aeneas.Std Result
open minerva Station Minerva.Verification.DotFunObserved

set_option maxHeartbeats 2000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.DotFunObservedExamples

attribute [local simp] Minerva.Order.FiniteSupportCompatibility.unionNat_exact
  Minerva.Order.FiniteSupportCompatibility.unionPair_exact
  Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
  Minerva.Order.FiniteSupportCompatibility.interval_exact
  Minerva.Order.FiniteSupportCompatibility.tag_exact

def one : metis.dot.Dot := ⟨7#u32, ⟨1#u64, by decide⟩⟩
def two : metis.dot.Dot := ⟨7#u32, ⟨2#u64, by decide⟩⟩
def three : metis.dot.Dot := ⟨7#u32, ⟨3#u64, by decide⟩⟩
def high : metis.dot.Dot := ⟨7#u32, ⟨18446744073709551615#u64, by decide⟩⟩
def other : metis.dot.Dot := ⟨2#u32, ⟨2#u64, by decide⟩⟩

def emptyStore : Store Std.U8 := { entries := { entries := [] } }
def concurrent : Store Std.U8 :=
  { entries := { entries := [(other, 7#u8), (one, 7#u8), (three, 7#u8)] } }
def changedPayload : Store Std.U8 :=
  { entries := { entries := [(other, 70#u8), (one, 71#u8), (three, 73#u8)] } }
def sparse : Store Std.U8 := { entries := { entries := [(three, 8#u8), (high, 9#u8)] } }
def dense : Store Std.U8 :=
  { entries := { entries := [(one, 1#u8), (two, 2#u8), (three, 3#u8)] } }

def emptyContext : WholeState := { stations := { entries := [] } }
def row (floor : U64) (above : List U64) : WholeState :=
  { stations := { entries := [(7#u32, { floor, above := { entries := above } })] } }
def concurrentContext : WholeState := { stations := { entries := [
  (2#u32, { floor := 0#u64, above := { entries := [2#u64] } }),
  (7#u32, { floor := 1#u64, above := { entries := [3#u64] } })] } }
def heldWithTombstone : WholeState := { stations := { entries := [
  (2#u32, { floor := 0#u64, above := { entries := [2#u64] } }),
  (7#u32, { floor := 3#u64, above := { entries := [] } })] } }

private theorem expected_return (store : Store Std.U8) (expected : WholeState)
    (canonical : WholeCanonical expected) (meaning : (denoteWhole expected).dots = support store) :
    metis.dot_fun.dot_fun_observed_extraction_root store = ok (store, expected) := by
  obtain ⟨actual, call, actualCanonical, actualSupport⟩ := complete store
  have same := whole_eq_of_denote_eq actualCanonical canonical
    (pure.FrameSupport.ext (actualSupport.trans meaning.symm))
  simpa [same] using call

theorem empty_return :
    metis.dot_fun.dot_fun_observed_extraction_root emptyStore = ok (emptyStore, emptyContext) := by
  apply expected_return
  · simp [emptyContext, WholeCanonical, RowsOrdered]
  · simp [emptyContext, emptyStore, support, keys, denoteWhole, denoteRows,
      pure.FrameSupport.empty]

theorem concurrent_returns :
    metis.dot_fun.dot_fun_observed_extraction_root concurrent = ok (concurrent, concurrentContext) := by
  apply expected_return
  · norm_num [concurrentContext, WholeCanonical, RowsOrdered, Canonical, Ordered, denote,
      exceptionDots]
  · norm_num [concurrentContext, concurrent, support, keys, other, one, three,
      denoteWhole, denoteRows, taggedRow, taggedDot, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide

theorem sparse_high_returns :
    metis.dot_fun.dot_fun_observed_extraction_root sparse =
      ok (sparse, row 0#u64 [3#u64, 18446744073709551615#u64]) := by
  apply expected_return
  · norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
    decide
  · norm_num [row, sparse, support, keys, three, high,
      denoteWhole, denoteRows, taggedRow, taggedDot, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]

theorem dense_prefix_returns :
    metis.dot_fun.dot_fun_observed_extraction_root dense = ok (dense, row 3#u64 []) := by
  apply expected_return
  · norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [row, dense, support, keys, one, two, three,
      denoteWhole, denoteRows, taggedRow, taggedDot, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide

/-- The selected loop inserts the missing point into an already gapped row. -/
theorem gap_closes_in_selected_loop :
    metis.dot_fun.DotFun.observed_loop ({ remaining := [two] } : Iter Std.U8)
      (row 1#u64 [3#u64]) = ok (row 3#u64 []) := by
  have canonical : WholeCanonical (row 1#u64 [3#u64]) := by
    norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  obtain ⟨actual, call, actualCanonical, actualSupport⟩ :=
    loop_complete [(two, 22#u8)] (row 1#u64 [3#u64]) canonical
  have expectedCanonical : WholeCanonical (row 3#u64 []) := by
    norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  have same := whole_eq_of_denote_eq actualCanonical expectedCanonical (by
    apply pure.FrameSupport.ext
    rw [actualSupport]
    norm_num [row, keys, two, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
      exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide)
  simpa [same] using call

theorem payload_independent_returns :
    metis.dot_fun.dot_fun_observed_extraction_root changedPayload =
      ok (changedPayload, concurrentContext) := by
  obtain ⟨actual, leftCall, rightCall⟩ := payload_independent concurrent changedPayload (by rfl)
  have same : actual = concurrentContext := by
    exact (Prod.mk.inj (Result.ok.inj (leftCall.symm.trans concurrent_returns))).2
  simpa [same] using rightCall

theorem tombstone_absent :
    ∃ observed,
      metis.dot_fun.dot_fun_observed_extraction_root concurrent = ok (concurrent, observed) ∧
      (7, 2) ∉ (denoteWhole observed).dots := by
  refine ⟨concurrentContext, concurrent_returns, ?_⟩
  norm_num [concurrentContext, denoteWhole, denoteRows, taggedRow, denote,
    exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]

theorem omitted_key_refused :
    metis.dot_fun.dot_fun_observed_extraction_root concurrent ≠ ok (concurrent, row 1#u64 []) := by
  intro wrong
  have checked := returned_store concurrent concurrent (row 1#u64 []) wrong
  have member : (7, 3) ∈ support concurrent := by
    norm_num [support, keys, concurrent, other, one, three, taggedDot]
  rw [← checked.2.2] at member
  norm_num [row, denoteWhole, denoteRows, taggedRow, denote, exceptionDots,
    pure.FrameSupport.merge, pure.FrameSupport.empty] at member

theorem whole_held_context_refused :
    metis.dot_fun.dot_fun_observed_extraction_root concurrent ≠ ok (concurrent, heldWithTombstone) := by
  intro wrong
  have checked := returned_store concurrent concurrent heldWithTombstone wrong
  have member : (7, 2) ∈ (denoteWhole heldWithTombstone).dots := by
    norm_num [heldWithTombstone, denoteWhole, denoteRows, taggedRow, denote, exceptionDots,
      pure.FrameSupport.merge, pure.FrameSupport.empty]
  rw [checked.2.2] at member
  norm_num [support, keys, concurrent, other, one, three, taggedDot] at member

end Minerva.Verification.DotFunObservedExamples

/-- info: 'Minerva.Verification.DotFunObservedExamples.empty_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.empty_return
/-- info: 'Minerva.Verification.DotFunObservedExamples.concurrent_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.concurrent_returns
/-- info: 'Minerva.Verification.DotFunObservedExamples.sparse_high_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.sparse_high_returns
/-- info: 'Minerva.Verification.DotFunObservedExamples.dense_prefix_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.dense_prefix_returns
/-- info: 'Minerva.Verification.DotFunObservedExamples.gap_closes_in_selected_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.gap_closes_in_selected_loop
/-- info: 'Minerva.Verification.DotFunObservedExamples.payload_independent_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.payload_independent_returns
/-- info: 'Minerva.Verification.DotFunObservedExamples.tombstone_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.tombstone_absent
/-- info: 'Minerva.Verification.DotFunObservedExamples.omitted_key_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.omitted_key_refused
/-- info: 'Minerva.Verification.DotFunObservedExamples.whole_held_context_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObservedExamples.whole_held_context_refused
