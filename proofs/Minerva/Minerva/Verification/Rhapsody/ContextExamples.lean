import Minerva.Verification.Rhapsody.Context
import Minerva.Order.FiniteSupportCompatibility

/-! Returned-value controls for canonical preflight/context composition. -/

namespace Minerva.Verification.Rhapsody.ContextExamples

attribute [local simp] Minerva.Order.FiniteSupportCompatibility.unionNat_exact
  Minerva.Order.FiniteSupportCompatibility.unionPair_exact
  Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
  Minerva.Order.FiniteSupportCompatibility.interval_exact
  Minerva.Order.FiniteSupportCompatibility.tag_exact

open Aeneas Aeneas.Std
open Station
open Minerva.Verification.Rhapsody.Context

private def empty : WholeState := { stations := { entries := [] } }

private def row (floor : U64) (above : List U64) : WholeState :=
  { stations := { entries := [(7#u32, { floor, above := { entries := above } })] } }

private def one : minerva.metis.dot.Dot := ⟨7#u32, ⟨1#u64, by decide⟩⟩
private def two : minerva.metis.dot.Dot := ⟨7#u32, ⟨2#u64, by decide⟩⟩
private def three : minerva.metis.dot.Dot := ⟨7#u32, ⟨3#u64, by decide⟩⟩
private def four : minerva.metis.dot.Dot := ⟨7#u32, ⟨4#u64, by decide⟩⟩

private theorem empty_canonical : WholeCanonical empty := by
  simp [empty, WholeCanonical, RowsOrdered]

private theorem canonical_row (floor : U64) (above : List U64)
    (canonical : Canonical ({ floor, above := { entries := above } } : State))
    (nonempty : (denote ({ floor, above := { entries := above } } : State)).Nonempty) :
    WholeCanonical (row floor above) := by
  simp [row, WholeCanonical, RowsOrdered, canonical, nonempty]

private theorem returned_shape (held observed expected : WholeState)
    (dot : minerva.metis.dot.Dot)
    (heldCanonical : WholeCanonical held) (observedCanonical : WholeCanonical observed)
    (expectedCanonical : WholeCanonical expected)
    (covered : (denoteWhole observed).dots ⊆ (denoteWhole held).dots)
    (meaning : (denoteWhole expected).dots =
      insert (taggedDot dot) (denoteWhole held).dots) :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert held dot = .ok (projectedNovel, expected) ∧
      minerva.metis.dot_set.DotSet.insert observed dot = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root held delta = .ok expected := by
  obtain ⟨projectedNovel, projected, deltaNovel, delta, merged,
    projectedCall, deltaCall, mergedCall, projectedCanonical, _, _,
    projectedSupport, _, same⟩ := complete held observed dot heldCanonical observedCanonical covered
  have projectedEq : projected = expected :=
    whole_eq_of_denote_eq projectedCanonical expectedCanonical
      (pure.FrameSupport.ext (projectedSupport.trans meaning.symm))
  rw [projectedEq] at projectedCall
  rw [same.trans projectedEq] at mergedCall
  exact ⟨projectedNovel, deltaNovel, delta, projectedCall, deltaCall, mergedCall⟩

/-- Empty inputs produce one compact station prefix through actual generated calls. -/
theorem empty_returns :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert empty one = .ok (projectedNovel, row 1#u64 []) ∧
      minerva.metis.dot_set.DotSet.insert empty one = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root empty delta =
        .ok (row 1#u64 []) := by
  apply returned_shape empty empty (row 1#u64 []) one empty_canonical empty_canonical
  · apply canonical_row
    · simp [Canonical, Ordered]
    · simp [denote, exceptionDots]
  · exact Finset.Subset.refl _
  · simp [row, empty, one, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
      exceptionDots]

/-- Sparse input preserves its gap and stored exceptions after a fresh point. -/
theorem sparse_returns :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert (row 1#u64 [3#u64]) four =
        .ok (projectedNovel, row 1#u64 [3#u64, 4#u64]) ∧
      minerva.metis.dot_set.DotSet.insert (row 0#u64 [3#u64]) four = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root (row 1#u64 [3#u64]) delta =
        .ok (row 1#u64 [3#u64, 4#u64]) := by
  apply returned_shape (row 1#u64 [3#u64]) (row 0#u64 [3#u64])
    (row 1#u64 [3#u64, 4#u64]) four
  all_goals first
    | (apply canonical_row <;> norm_num [Canonical, Ordered, denote, exceptionDots])
    | (norm_num [row, four, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
        exceptionDots, pure.FrameSupport.merge] <;> decide)

/-- Overlapping observed support can close a gap and eliminate stored exceptions. -/
theorem overlap_closes_gap :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert (row 1#u64 [3#u64]) two =
        .ok (projectedNovel, row 3#u64 []) ∧
      minerva.metis.dot_set.DotSet.insert (row 1#u64 [3#u64]) two = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root (row 1#u64 [3#u64]) delta =
        .ok (row 3#u64 []) := by
  apply returned_shape (row 1#u64 [3#u64]) (row 1#u64 [3#u64]) (row 3#u64 []) two
  all_goals first
    | (apply canonical_row <;> norm_num [Canonical, Ordered, denote, exceptionDots])
    | (exact Finset.Subset.refl _)
    | (norm_num [row, two, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
        exceptionDots, pure.FrameSupport.merge]; decide)

/-- An already-held point still satisfies absorption; freshness is not a premise. -/
theorem duplicate_returns :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert (row 3#u64 []) three =
        .ok (projectedNovel, row 3#u64 []) ∧
      minerva.metis.dot_set.DotSet.insert empty three = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root (row 3#u64 []) delta =
        .ok (row 3#u64 []) := by
  apply returned_shape (row 3#u64 []) empty (row 3#u64 []) three
  all_goals first
    | (exact empty_canonical)
    | (apply canonical_row <;> norm_num [Canonical, Ordered, denote, exceptionDots])
    | (norm_num [row, empty, three, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
        exceptionDots, pure.FrameSupport.merge])

/-- Stored counts distinguish a compact prefix from its equal-cardinality sparse form. -/
theorem stored_counts_use_representation :
    (denoteWhole (row 2#u64 [])).dots.card = (denoteWhole (row 0#u64 [2#u64, 3#u64])).dots.card ∧
      storedStations (row 2#u64 []) = 1 ∧ storedExceptions (row 2#u64 []) = 0 ∧
      storedStations (row 0#u64 [2#u64, 3#u64]) = 1 ∧
      storedExceptions (row 0#u64 [2#u64, 3#u64]) = 2 := by
  exact ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Missing observed-support coverage can change the actual pure-merge result. -/
theorem uncovered_support_changes_result :
    ∃ projectedNovel projected deltaNovel delta merged,
      minerva.metis.dot_set.DotSet.insert empty three = .ok (projectedNovel, projected) ∧
      minerva.metis.dot_set.DotSet.insert (row 1#u64 []) three = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root empty delta = .ok merged ∧
      merged ≠ projected := by
  have observedCanonical : WholeCanonical (row 1#u64 []) := by
    apply canonical_row <;> norm_num [Canonical, Ordered, denote, exceptionDots]
  obtain ⟨⟨projectedNovel, projected⟩, projectedCall, _, projectedSupport⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec empty three empty_canonical)
  obtain ⟨⟨deltaNovel, delta⟩, deltaCall, deltaCanonical, deltaSupport⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec (row 1#u64 []) three observedCanonical)
  obtain ⟨merged, mergedCall, _, mergedSupport⟩ :=
    WP.spec_imp_exists (dot_set_merge_spec empty delta empty_canonical deltaCanonical)
  refine ⟨projectedNovel, projected, deltaNovel, delta, merged,
    projectedCall, deltaCall, mergedCall, ?_⟩
  intro same
  have supportEq := congrArg (fun context => (denoteWhole context).dots) same
  rw [mergedSupport, pure.FrameSupport.merge_dots, deltaSupport, projectedSupport] at supportEq
  have member : (7, 1) ∈ (denoteWhole empty).dots ∪
      insert (taggedDot three) (denoteWhole (row 1#u64 [])).dots := by
    norm_num [row, empty, three, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
      exceptionDots, pure.FrameSupport.merge]
  rw [supportEq] at member
  norm_num [row, empty, three, denoteWhole, denoteRows, taggedRow, taggedDot, denote,
    exceptionDots, pure.FrameSupport.merge] at member

/-- The actual in-place contact realizes the same returned-value control. -/
theorem empty_returns_inplace :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert empty one = .ok (projectedNovel, row 1#u64 []) ∧
      minerva.metis.dot_set.DotSet.insert empty one = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root empty delta =
        .ok (row 1#u64 []) := by
  simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using empty_returns

/-- The actual in-place contact realizes the same returned-value control. -/
theorem sparse_returns_inplace :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert (row 1#u64 [3#u64]) four =
        .ok (projectedNovel, row 1#u64 [3#u64, 4#u64]) ∧
      minerva.metis.dot_set.DotSet.insert (row 0#u64 [3#u64]) four = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root (row 1#u64 [3#u64]) delta =
        .ok (row 1#u64 [3#u64, 4#u64]) := by
  simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using sparse_returns

/-- The actual in-place contact realizes the same returned-value control. -/
theorem overlap_closes_gap_inplace :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert (row 1#u64 [3#u64]) two =
        .ok (projectedNovel, row 3#u64 []) ∧
      minerva.metis.dot_set.DotSet.insert (row 1#u64 [3#u64]) two = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root (row 1#u64 [3#u64]) delta =
        .ok (row 3#u64 []) := by
  simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using overlap_closes_gap

/-- The actual in-place contact realizes the same returned-value control. -/
theorem duplicate_returns_inplace :
    ∃ projectedNovel deltaNovel delta,
      minerva.metis.dot_set.DotSet.insert (row 3#u64 []) three =
        .ok (projectedNovel, row 3#u64 []) ∧
      minerva.metis.dot_set.DotSet.insert empty three = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root (row 3#u64 []) delta =
        .ok (row 3#u64 []) := by
  simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using duplicate_returns

/-- The actual in-place contact realizes the same returned-value control. -/
theorem uncovered_support_changes_result_inplace :
    ∃ projectedNovel projected deltaNovel delta merged,
      minerva.metis.dot_set.DotSet.insert empty three = .ok (projectedNovel, projected) ∧
      minerva.metis.dot_set.DotSet.insert (row 1#u64 []) three = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root empty delta = .ok merged ∧
      merged ≠ projected := by
  simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using uncovered_support_changes_result

end Minerva.Verification.Rhapsody.ContextExamples

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.empty_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.empty_returns

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.sparse_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.sparse_returns

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.overlap_closes_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.overlap_closes_gap

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.duplicate_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.duplicate_returns

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.stored_counts_use_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.stored_counts_use_representation

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.uncovered_support_changes_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.uncovered_support_changes_result

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.empty_returns_inplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.empty_returns_inplace

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.sparse_returns_inplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.sparse_returns_inplace

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.overlap_closes_gap_inplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.overlap_closes_gap_inplace

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.duplicate_returns_inplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.duplicate_returns_inplace

/-- info: 'Minerva.Verification.Rhapsody.ContextExamples.uncovered_support_changes_result_inplace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.ContextExamples.uncovered_support_changes_result_inplace
