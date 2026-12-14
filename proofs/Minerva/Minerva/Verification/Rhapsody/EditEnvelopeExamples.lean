import Minerva.Verification.Rhapsody.EditEnvelope
import Minerva.Verification.DotFunObservedExamples

/-! Actual-return and premise controls for the emitted Nat storage envelope. -/

namespace Minerva.Verification.Rhapsody.EditEnvelopeExamples

attribute [local simp] Minerva.Order.FiniteSupportCompatibility.unionNat_exact
  Minerva.Order.FiniteSupportCompatibility.unionPair_exact
  Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
  Minerva.Order.FiniteSupportCompatibility.interval_exact
  Minerva.Order.FiniteSupportCompatibility.tag_exact

open Aeneas Aeneas.Std
open minerva Station
open Minerva.Verification.Rhapsody.Context
open Minerva.Verification.Rhapsody.EditEnvelope
open Minerva.Verification.DotFunObserved
open Minerva.Verification.DotFunObservedExamples

private def four : metis.dot.Dot := ⟨7#u32, ⟨4#u64, by decide⟩⟩

private theorem expected_emission (store : Store U8) (dot : metis.dot.Dot) (expected : WholeState)
    (canonical : WholeCanonical expected)
    (meaning : (denoteWhole expected).dots = insert (taggedDot dot) (support store)) :
    ∃ observed novel,
      metis.dot_fun.dot_fun_observed_extraction_root store = .ok (store, observed) ∧
      metis.dot_set.DotSet.insert observed dot = .ok (novel, expected) ∧
      Envelope store dot expected := by
  obtain ⟨observed, novel, emitted, observedCall, insertCall, _, envelope⟩ :=
    EditEnvelope.complete store dot
  have same := whole_eq_of_denote_eq envelope.canonical canonical
    (pure.FrameSupport.ext (envelope.support_eq.trans meaning.symm))
  subst emitted
  exact ⟨observed, novel, observedCall, insertCall, envelope⟩

theorem empty_emission :
    ∃ observed novel,
      metis.dot_fun.dot_fun_observed_extraction_root emptyStore = .ok (emptyStore, observed) ∧
      metis.dot_set.DotSet.insert observed one = .ok (novel, row 1#u64 []) ∧
      Envelope emptyStore one (row 1#u64 []) := by
  apply expected_emission
  · norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [row, emptyStore, one, support, keys, taggedDot, denoteWhole, denoteRows,
      taggedRow, denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]

theorem dense_prefix_emission :
    ∃ observed novel,
      metis.dot_fun.dot_fun_observed_extraction_root dense = .ok (dense, observed) ∧
      metis.dot_set.DotSet.insert observed four = .ok (novel, row 4#u64 []) ∧
      Envelope dense four (row 4#u64 []) := by
  apply expected_emission
  · norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [row, dense, one, two, three, four, support, keys, taggedDot, denoteWhole,
      denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide

private def concurrentEmitted : WholeState := { stations := { entries := [
  (2#u32, { floor := 0#u64, above := { entries := [2#u64] } }),
  (7#u32, { floor := 1#u64, above := { entries := [3#u64, 18446744073709551615#u64] } })] } }

theorem concurrent_sparse_emission :
    ∃ observed novel,
      metis.dot_fun.dot_fun_observed_extraction_root concurrent = .ok (concurrent, observed) ∧
      metis.dot_set.DotSet.insert observed high = .ok (novel, concurrentEmitted) ∧
      Envelope concurrent high concurrentEmitted := by
  apply expected_emission
  · norm_num [concurrentEmitted, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [concurrentEmitted, concurrent, other, one, three, high, support, keys, taggedDot,
      denoteWhole, denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide

/-- MAX is a sparse exception; no compact prefix is enumerated at that value. -/
theorem sparse_max_emission :
    ∃ observed novel,
      metis.dot_fun.dot_fun_observed_extraction_root sparse = .ok (sparse, observed) ∧
      metis.dot_set.DotSet.insert observed one = .ok (novel, row 1#u64 [3#u64, 18446744073709551615#u64]) ∧
      Envelope sparse one (row 1#u64 [3#u64, 18446744073709551615#u64]) := by
  apply expected_emission
  · norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  · norm_num [row, sparse, one, three, high, support, keys, taggedDot, denoteWhole,
      denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide

/-- Duplicate payload-map keys make entry length strictly larger than support.
The actual observer still constructs an envelope; no map-canonicality is asserted. -/
theorem duplicate_payload_entries :
    let duplicate : Store U8 := { entries := { entries := [(one, 1#u8), (one, 2#u8)] } }
    (support duplicate).card < duplicate.entries.entries.length ∧
      ∃ observed novel emitted,
        metis.dot_fun.dot_fun_observed_extraction_root duplicate = .ok (duplicate, observed) ∧
        metis.dot_set.DotSet.insert observed two = .ok (novel, emitted) ∧
        Envelope duplicate two emitted := by
  dsimp only
  constructor
  · norm_num [support, keys]
  · obtain ⟨observed, novel, emitted, observedCall, insertCall, _, envelope⟩ :=
      EditEnvelope.complete ({ entries := { entries := [(one, 1#u8), (one, 2#u8)] } } : Store U8) two
    exact ⟨observed, novel, emitted, observedCall, insertCall, envelope⟩

/-- Canonicality is necessary: duplicate station rows can exceed denotation size. -/
theorem duplicate_rows_refused :
    let malformed : WholeState := { stations := { entries := [
      (7#u32, { floor := 1#u64, above := { entries := [] } }),
      (7#u32, { floor := 1#u64, above := { entries := [] } })] } }
    ¬ WholeCanonical malformed ∧ (denoteWhole malformed).dots.card < storedStations malformed := by
  norm_num [WholeCanonical, RowsOrdered, storedStations, denoteWhole, denoteRows, taggedRow,
    denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]

/-- Zero exceptions are outside the canonical representation and cannot be Dot events. -/
theorem zero_exception_refused : ¬ WholeCanonical (row 0#u64 [0#u64]) := by
  norm_num [row, WholeCanonical, Canonical]

/-- Existing support violates fresh-card growth, while the storage envelope still holds. -/
theorem nonfresh_card_boundary :
    ∃ observed novel emitted,
      metis.dot_fun.dot_fun_observed_extraction_root dense = .ok (dense, observed) ∧
      metis.dot_set.DotSet.insert observed one = .ok (novel, emitted) ∧
      Envelope dense one emitted ∧ (denoteWhole emitted).dots.card = (support dense).card := by
  obtain ⟨observed, novel, emitted, observedCall, insertCall, _, envelope⟩ := EditEnvelope.complete dense one
  refine ⟨observed, novel, emitted, observedCall, insertCall, envelope, ?_⟩
  rw [envelope.support_eq, Finset.insert_eq_of_mem]
  simp [support, keys, dense]

/-- Compact MAX prefixes have one row and no exceptions. This proof uses symbolic
interval cardinality, not reduction over the prefix. -/
theorem max_prefix_counts :
    storedStations (row 18446744073709551615#u64 []) = 1 ∧
      storedExceptions (row 18446744073709551615#u64 []) = 0 ∧
      (denoteWhole (row 18446744073709551615#u64 [])).dots.card = 18446744073709551615 := by
  refine ⟨rfl, rfl, ?_⟩
  change ((taggedRow 7#u32 { floor := 18446744073709551615#u64, above := { entries := [] } }).dots ∪ ∅).card = _
  rw [Finset.union_empty]
  unfold taggedRow
  simp only [Minerva.Order.FiniteSupportCompatibility.tag_exact]
  rw [Finset.card_image_of_injective _ (fun left right equal => (Prod.mk.inj equal).2)]
  simp [denote, exceptionDots]

/-- A represented held history may have more history than live payload entries;
actual subroutine composition retains preflight equality and both final bounds. -/
theorem covered_context_emission :
    ∃ observed projectedNovel projected emittedNovel emitted merged,
      metis.dot_fun.dot_fun_observed_extraction_root concurrent = .ok (concurrent, observed) ∧
      metis.dot_set.DotSet.insert heldWithTombstone high = .ok (projectedNovel, projected) ∧
      metis.dot_set.DotSet.insert observed high = .ok (emittedNovel, emitted) ∧
      metis.dot_set.algebra.dot_set_merge_from_extraction_root heldWithTombstone emitted = .ok merged ∧
      Envelope concurrent high emitted ∧ storedStations emitted ≤ 3 ∧
      storedExceptions emitted ≤ 4 ∧ merged = projected := by
  have canonical : WholeCanonical heldWithTombstone := by
    norm_num [heldWithTombstone, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  have covered : support concurrent ⊆ (denoteWhole heldWithTombstone).dots := by
    norm_num [concurrent, heldWithTombstone, support, keys, other, one, three, taggedDot,
      denoteWhole, denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge, pure.FrameSupport.empty]
    decide
  have fresh : taggedDot high ∉ support concurrent := by
    norm_num [concurrent, support, keys, other, one, three, high, taggedDot]
  obtain ⟨observed, projectedNovel, projected, emittedNovel, emitted, merged,
      observedCall, projectedCall, emittedCall, mergedCall, _, _, _, envelope, stations, _, same⟩ :=
    EditEnvelope.context_complete concurrent heldWithTombstone high canonical covered fresh
  refine ⟨observed, projectedNovel, projected, emittedNovel, emitted, merged,
    observedCall, projectedCall, emittedCall, mergedCall, envelope, ?_, ?_, same⟩
  · simpa [storedStations, heldWithTombstone] using stations
  · simpa [concurrent] using envelope.exceptions_le_entries

/-- Empty rows cannot charge a stored station to a represented dot. -/
theorem empty_row_refused :
    ¬ WholeCanonical (row 0#u64 []) ∧
      (denoteWhole (row 0#u64 [])).dots.card < storedStations (row 0#u64 []) := by
  norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, storedStations,
    denoteWhole, denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge,
    pure.FrameSupport.empty]

/-- Duplicate exceptions invalidate the exception-count bound without canonicality. -/
theorem duplicate_exceptions_refused :
    ¬ WholeCanonical (row 0#u64 [3#u64, 3#u64]) ∧
      (denoteWhole (row 0#u64 [3#u64, 3#u64])).dots.card <
        storedExceptions (row 0#u64 [3#u64, 3#u64]) := by
  norm_num [row, WholeCanonical, RowsOrdered, Canonical, Ordered, storedExceptions,
    denoteWhole, denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge,
    pure.FrameSupport.empty]

private def gapClosed : WholeState := { stations := { entries := [
  (2#u32, { floor := 0#u64, above := { entries := [2#u64] } }),
  (7#u32, { floor := 3#u64, above := { entries := [] } })] } }

/-- Adding the missing point grows support but reduces the actual returned
exception count, so support growth does not imply growth of stored exception counts. -/
theorem gap_closure_reduces_exceptions :
    metis.dot_fun.dot_fun_observed_extraction_root concurrent = .ok (concurrent, concurrentContext) ∧
      ∃ novel,
        metis.dot_set.DotSet.insert concurrentContext two = .ok (novel, gapClosed) ∧
        Envelope concurrent two gapClosed ∧
        storedExceptions gapClosed < storedExceptions concurrentContext := by
  refine ⟨concurrent_returns, ?_⟩
  have canonical : WholeCanonical gapClosed := by
    norm_num [gapClosed, WholeCanonical, RowsOrdered, Canonical, Ordered, denote, exceptionDots]
  have meaning : (denoteWhole gapClosed).dots = insert (taggedDot two) (support concurrent) := by
    norm_num [gapClosed, concurrent, other, one, two, three, support, keys, taggedDot,
      denoteWhole, denoteRows, taggedRow, denote, exceptionDots, pure.FrameSupport.merge,
      pure.FrameSupport.empty]
    decide
  obtain ⟨observed, novel, observedCall, insertCall, envelope⟩ :=
    expected_emission concurrent two gapClosed canonical meaning
  have same : concurrentContext = observed :=
    (Prod.mk.inj (Result.ok.inj (concurrent_returns.symm.trans observedCall))).2
  rw [← same] at insertCall
  refine ⟨novel, insertCall, envelope, ?_⟩
  decide

end Minerva.Verification.Rhapsody.EditEnvelopeExamples

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.empty_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.empty_emission

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.dense_prefix_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.dense_prefix_emission

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.concurrent_sparse_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.concurrent_sparse_emission

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.sparse_max_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.sparse_max_emission

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.duplicate_payload_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.duplicate_payload_entries

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.duplicate_rows_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.duplicate_rows_refused

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.zero_exception_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.zero_exception_refused

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.nonfresh_card_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.nonfresh_card_boundary

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.max_prefix_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.max_prefix_counts

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.covered_context_emission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.covered_context_emission

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.empty_row_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.empty_row_refused

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.duplicate_exceptions_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.duplicate_exceptions_refused

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelopeExamples.gap_closure_reduces_exceptions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelopeExamples.gap_closure_reduces_exceptions
