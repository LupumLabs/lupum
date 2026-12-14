import Station.Extensionality
import Minerva.Verification.DotSetInplace

/-! Exact canonical context agreement for Rhapsody's assignment preflight.
The composition uses generated point insertion and both pure and actual in-place
merge. Complete frontend and native adequacy correspondence remain separate. -/

namespace Minerva.Verification.Rhapsody.Context

open Aeneas Aeneas.Std
open Station

/-- Number of stored station entries in the executable map model. -/
def storedStations (context : WholeState) : Nat := context.stations.entries.length

/-- Unbounded model count of stored exception entries, excluding compact prefixes.
The native reader's saturating machine-word fold needs separate correspondence. -/
def storedExceptions (context : WholeState) : Nat :=
  (context.stations.entries.map fun entry => entry.2.above.entries.length).sum

private theorem insertion_post (context output : WholeState)
    (dot : minerva.metis.dot.Dot) (novel : Bool)
    (canonical : WholeCanonical context)
    (returned : minerva.metis.dot_set.DotSet.insert context dot = .ok (novel, output)) :
    WholeCanonical output ∧
      (denoteWhole output).dots = insert (taggedDot dot) (denoteWhole context).dots := by
  have checked := dot_set_insert_method_spec context dot canonical
  simpa only [returned, WP.spec_ok] using checked

private theorem merge_post (left right output : WholeState)
    (leftCanonical : WholeCanonical left) (rightCanonical : WholeCanonical right)
    (returned : minerva.metis.dot_set.algebra.dot_set_merge_extraction_root left right =
      .ok output) :
    WholeCanonical output ∧
      denoteWhole output = pure.FrameSupport.merge (denoteWhole left) (denoteWhole right) := by
  have checked := dot_set_merge_spec left right leftCanonical rightCanonical
  simpa only [returned, WP.spec_ok] using checked

/-- Exact represented-context agreement under observed-support coverage.
The dot may already be present; absorption does not require freshness. -/
theorem context_eq (held observed projected delta merged : WholeState)
    (dot : minerva.metis.dot.Dot) (projectedNovel deltaNovel : Bool)
    (heldCanonical : WholeCanonical held) (observedCanonical : WholeCanonical observed)
    (covered : (denoteWhole observed).dots ⊆ (denoteWhole held).dots)
    (projectedCall : minerva.metis.dot_set.DotSet.insert held dot =
      .ok (projectedNovel, projected))
    (deltaCall : minerva.metis.dot_set.DotSet.insert observed dot = .ok (deltaNovel, delta))
    (mergedCall : minerva.metis.dot_set.algebra.dot_set_merge_extraction_root held delta =
      .ok merged) :
    merged = projected := by
  obtain ⟨projectedCanonical, projectedSupport⟩ :=
    insertion_post held projected dot projectedNovel heldCanonical projectedCall
  obtain ⟨deltaCanonical, deltaSupport⟩ :=
    insertion_post observed delta dot deltaNovel observedCanonical deltaCall
  obtain ⟨mergedCanonical, mergedSupport⟩ :=
    merge_post held delta merged heldCanonical deltaCanonical mergedCall
  apply whole_eq_of_denote_eq mergedCanonical projectedCanonical
  apply pure.FrameSupport.ext
  rw [mergedSupport, pure.FrameSupport.merge_dots, deltaSupport, projectedSupport]
  ext key
  simp only [Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro (heldMember | same | observedMember)
    · exact Or.inr heldMember
    · exact Or.inl same
    · exact Or.inr (covered observedMember)
  · rintro (same | heldMember)
    · exact Or.inr (Or.inl same)
    · exact Or.inl heldMember

/-- Canonical inputs construct actual normal insertion and pure-merge returns
whose complete stored contexts agree. -/
theorem complete (held observed : WholeState) (dot : minerva.metis.dot.Dot)
    (heldCanonical : WholeCanonical held) (observedCanonical : WholeCanonical observed)
    (covered : (denoteWhole observed).dots ⊆ (denoteWhole held).dots) :
    ∃ projectedNovel projected deltaNovel delta merged,
      minerva.metis.dot_set.DotSet.insert held dot = .ok (projectedNovel, projected) ∧
      minerva.metis.dot_set.DotSet.insert observed dot = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_extraction_root held delta = .ok merged ∧
      WholeCanonical projected ∧ WholeCanonical delta ∧ WholeCanonical merged ∧
      (denoteWhole projected).dots = insert (taggedDot dot) (denoteWhole held).dots ∧
      (denoteWhole delta).dots = insert (taggedDot dot) (denoteWhole observed).dots ∧
      merged = projected := by
  obtain ⟨⟨projectedNovel, projected⟩, projectedCall, projectedCanonical, projectedSupport⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec held dot heldCanonical)
  obtain ⟨⟨deltaNovel, delta⟩, deltaCall, deltaCanonical, deltaSupport⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec observed dot observedCanonical)
  obtain ⟨merged, mergedCall, mergedCanonical, _⟩ :=
    WP.spec_imp_exists (dot_set_merge_spec held delta heldCanonical deltaCanonical)
  exact ⟨projectedNovel, projected, deltaNovel, delta, merged,
    projectedCall, deltaCall, mergedCall, projectedCanonical, deltaCanonical,
    mergedCanonical, projectedSupport, deltaSupport,
    context_eq held observed projected delta merged dot projectedNovel deltaNovel
      heldCanonical observedCanonical covered projectedCall deltaCall mergedCall⟩

/-- Exact represented-context agreement for the actual generated in-place merge.
Observed support must be covered; the dot need not be fresh. -/
theorem context_eq_inplace (held observed projected delta merged : WholeState)
    (dot : minerva.metis.dot.Dot) (projectedNovel deltaNovel : Bool)
    (heldCanonical : WholeCanonical held) (observedCanonical : WholeCanonical observed)
    (covered : (denoteWhole observed).dots ⊆ (denoteWhole held).dots)
    (projectedCall : minerva.metis.dot_set.DotSet.insert held dot =
      .ok (projectedNovel, projected))
    (deltaCall : minerva.metis.dot_set.DotSet.insert observed dot = .ok (deltaNovel, delta))
    (mergedCall : minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root held delta =
      .ok merged) :
    merged = projected := by
  have pureCall : minerva.metis.dot_set.algebra.dot_set_merge_extraction_root held delta =
      .ok merged := by
    simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using mergedCall
  exact context_eq held observed projected delta merged dot projectedNovel deltaNovel
    heldCanonical observedCanonical covered projectedCall deltaCall pureCall

/-- Canonical inputs construct both insertion returns and the actual generated
in-place merge return, with complete canonical stored-context equality. -/
theorem complete_inplace (held observed : WholeState) (dot : minerva.metis.dot.Dot)
    (heldCanonical : WholeCanonical held) (observedCanonical : WholeCanonical observed)
    (covered : (denoteWhole observed).dots ⊆ (denoteWhole held).dots) :
    ∃ projectedNovel projected deltaNovel delta merged,
      minerva.metis.dot_set.DotSet.insert held dot = .ok (projectedNovel, projected) ∧
      minerva.metis.dot_set.DotSet.insert observed dot = .ok (deltaNovel, delta) ∧
      minerva.metis.dot_set.algebra.dot_set_merge_from_extraction_root held delta = .ok merged ∧
      WholeCanonical projected ∧ WholeCanonical delta ∧ WholeCanonical merged ∧
      (denoteWhole projected).dots = insert (taggedDot dot) (denoteWhole held).dots ∧
      (denoteWhole delta).dots = insert (taggedDot dot) (denoteWhole observed).dots ∧
      merged = projected := by
  simpa only [Minerva.Verification.DotSetInplace.merge_from_eq_pure] using
    complete held observed dot heldCanonical observedCanonical covered

/-- Exact context equality transports both model storage counts.
These observations read entries and do not enumerate compact prefixes. -/
theorem stored_counts_eq {merged projected : WholeState} (same : merged = projected) :
    storedStations merged = storedStations projected ∧
      storedExceptions merged = storedExceptions projected := by
  subst merged
  exact ⟨rfl, rfl⟩

/-- Every supplied Nat ceiling makes the same decision on the two model
storage counts. This is not a native preflight-reader correspondence theorem. -/
theorem ceilings_agree {merged projected : WholeState} (same : merged = projected)
    (stationLimit exceptionLimit : Nat) :
    (storedStations merged ≤ stationLimit ∧ storedExceptions merged ≤ exceptionLimit) ↔
      (storedStations projected ≤ stationLimit ∧ storedExceptions projected ≤ exceptionLimit) := by
  subst merged
  rfl

/-- Exact representation equality preserves any supplied read's complete
outcome, including a saturating read, failure, or divergence. -/
theorem read_eq {α : Sort _} {merged projected : WholeState}
    (same : merged = projected) (read : WholeState → α) :
    read merged = read projected := congrArg read same

end Minerva.Verification.Rhapsody.Context

/-- info: 'Minerva.Verification.Rhapsody.Context.context_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.context_eq

/-- info: 'Minerva.Verification.Rhapsody.Context.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.complete

/-- info: 'Minerva.Verification.Rhapsody.Context.stored_counts_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.stored_counts_eq

/-- info: 'Minerva.Verification.Rhapsody.Context.ceilings_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.ceilings_agree

/-- info: 'Minerva.Verification.Rhapsody.Context.read_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.read_eq

/-- info: 'Minerva.Verification.Rhapsody.Context.context_eq_inplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.context_eq_inplace

/-- info: 'Minerva.Verification.Rhapsody.Context.complete_inplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.Context.complete_inplace
