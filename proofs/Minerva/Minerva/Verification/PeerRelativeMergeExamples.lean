import Minerva.Verification.PeerRelativeMerge
import Minerva.Verification.DotFunCausalMergeExamples
import Minerva.Verification.DotSetInplace
import Station.Extensionality

open Aeneas Aeneas.Std Result
open minerva metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.PeerRelativeMergeExamples

open DotFunCausalMerge DotFunCausalMergeExamples PeerRelativeMerge

local instance : LinearOrder Dot := dotOrder
private def remoteContext : metis.dot_set.DotSet :=
  { stations := { entries := [(2#u32, { floor := 1#u64, above := { entries := [] } })] } }

/-- The incoming context covers the offered dot. The old receiver bit still
decides whether that offer enters the previously empty payload. -/
theorem absent_stale_offer_changes_return :
    merge_contact.dot_fun_inplace empty removed first removed ≠
      merge_contact.dot_fun_inplace empty noContext first removed := by
  intro same
  have agrees := (causal_merge_from_eq_iff core.clone.CloneU8 clone_u8_normal empty first
    removed noContext removed empty_canonical first_canonical).mp same
  have bit := agrees one (by rfl) (by simp [first, DotFunCausalMergeEntries.read])
  simp only [removed_one, no_context, Bool.true_eq_false] at bit

/-- A receiver history that additionally covers an unoffered dot has the same
complete return for this offer. -/
theorem unoffered_seen_difference_is_harmless :
    contextRead remoteContext remote ≠ contextRead noContext remote ∧
      merge_contact.dot_fun_inplace empty remoteContext first removed =
        merge_contact.dot_fun_inplace empty noContext first removed := by
  constructor
  · change true ≠ false
    decide
  · apply (causal_merge_from_eq_iff core.clone.CloneU8 clone_u8_normal empty first
      remoteContext noContext removed empty_canonical first_canonical).mpr
    intro dot _ offered
    by_cases atOne : dot = one
    · subst dot
      rfl
    · simp [first, DotFunCausalMergeEntries.read, atOne] at offered

/-- The generated API retains the receiver payload at an occupied dot with
conflicting values, independently of the old receiver seen bit. -/
theorem held_conflicting_dot_keeps_left :
    merge_contact.dot_fun_inplace first removed conflict noContext = ok first := by
  have agrees : SeenAgreesOnIncoming first conflict removed noContext := by
    intro dot absent offered
    by_cases atOne : dot = one
    · subst dot
      simp [first, DotFunCausalMergeEntries.read] at absent
    · simp [conflict, DotFunCausalMergeEntries.read, atOne] at offered
  calc
    merge_contact.dot_fun_inplace first removed conflict noContext =
        merge_contact.dot_fun_inplace first noContext conflict noContext :=
      (causal_merge_from_eq_iff core.clone.CloneU8 clone_u8_normal first conflict
        removed noContext noContext first_canonical conflict_canonical).mpr agrees
    _ = ok first := conflicting_payloads_keep_left.1

/-- Both histories obtain the same actual context from a common cover, and
the well-formed offer is suppressed when run from that returned context. -/
theorem common_cover_then_offer_suppresses_both :
    metis.dot_set.algebra.dot_set_merge_from_extraction_root noContext removed = ok removed ∧
      metis.dot_set.algebra.dot_set_merge_from_extraction_root removed removed = ok removed ∧
      merge_contact.dot_fun_inplace empty removed first removed = ok empty := by
  have initial : Station.WholeCanonical noContext := by
    simp [Station.WholeCanonical, Station.RowsOrdered, noContext]
  have cover : Station.WholeCanonical removed := by
    simp [Station.WholeCanonical, Station.RowsOrdered, Station.Canonical, Station.Ordered, removed]
    exact ⟨1, (Station.counter_mem_denote 1#u64 _ (by decide)).mpr (Or.inl (by decide))⟩
  have mergeCover (prior : Station.WholeState) (canonical : Station.WholeCanonical prior)
      (absorbed : pure.FrameSupport.merge (Station.denoteWhole prior) (Station.denoteWhole removed) =
        Station.denoteWhole removed) :
      metis.dot_set.algebra.dot_set_merge_from_extraction_root prior removed = ok removed := by
    obtain ⟨output, returned, exactOutput, meaning⟩ :=
      WP.spec_imp_exists (DotSetInplace.merge_from_spec prior removed canonical cover)
    rw [returned, Station.whole_eq_of_denote_eq exactOutput cover (meaning.trans absorbed)]
  refine ⟨mergeCover noContext initial ?_, mergeCover removed cover ?_, ?_⟩
  · cases result : Station.denoteWhole removed
    simp [Station.denoteWhole, noContext, Station.denoteRows, pure.FrameSupport.empty,
      pure.FrameSupport.merge, ← result]
  · cases Station.denoteWhole removed
    simp [pure.FrameSupport.merge]
  · change causal_merge_from core.clone.CloneU8 empty removed first removed = ok empty
    rw [merge_from_eq_pure _ clone_u8_normal _ _ _ _ empty_canonical first_canonical,
      pure_retain_then_incoming _ clone_u8_normal _ _ _ _ empty_canonical]
    simp [first, empty, DotFunCausalMergeEntries.read, removed_one, pure_loop1_step _ clone_u8_normal,
      pure_loop1_done]

end Minerva.Verification.PeerRelativeMergeExamples

/-- info: 'Minerva.Verification.PeerRelativeMergeExamples.absent_stale_offer_changes_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PeerRelativeMergeExamples.absent_stale_offer_changes_return
/-- info: 'Minerva.Verification.PeerRelativeMergeExamples.unoffered_seen_difference_is_harmless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PeerRelativeMergeExamples.unoffered_seen_difference_is_harmless
/-- info: 'Minerva.Verification.PeerRelativeMergeExamples.held_conflicting_dot_keeps_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PeerRelativeMergeExamples.held_conflicting_dot_keeps_left

/-- info: 'Minerva.Verification.PeerRelativeMergeExamples.common_cover_then_offer_suppresses_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PeerRelativeMergeExamples.common_cover_then_offer_suppresses_both
