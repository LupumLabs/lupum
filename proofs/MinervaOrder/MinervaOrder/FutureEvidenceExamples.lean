import MinervaOrder.FutureEvidenceMonad
import MinervaOrder.RestrictedEvidenceSupportedExamples

namespace MinervaOrder.FutureEvidence.Examples

open CategoryTheory RestrictedEvidence Worlds SupportedExamples

private abbrev root : neutralRoot.Elements := ⟨∅, PUnit.unit⟩
private abbrev later : neutralRoot.Elements := ⟨{false}, PUnit.unit⟩

private def birth : root ⟶ later :=
  CategoryOfElements.homMk _ _ (homOfLE (Finset.empty_subset _)) rfl

theorem empty_current_nonempty_future :
    ((classify twoWitnesses.computation).app root PUnit.unit).app (𝟙 root) = ∅ ∧
    ((classify twoWitnesses.computation).app root PUnit.unit).app birth = ({false, true} : Finset Bool) := by
  constructor
  · change twoWitnesses.computation.app ⟨∅, PUnit.unit⟩ = ∅
    rw [twoWitnesses.generated]
    exact aggregate_empty (finite_constant PUnit) witnessType twoWitnesses.seed PUnit.unit
  · exact two_witnesses_preserved false

theorem current_component_does_not_determine_behavior :
    ∃ R S : Behavior witnessType root, R.app (𝟙 root) = S.app (𝟙 root) ∧ R ≠ S := by
  refine ⟨(classify twoWitnesses.computation).app root PUnit.unit, Behavior.empty,
    empty_current_nonempty_future.1, ?_⟩
  intro same
  have h := congrArg (fun R : Behavior witnessType root => R.app birth) same
  rw [empty_current_nonempty_future.2] at h
  exact Finset.nonempty_iff_ne_empty.mp ⟨false, by simp⟩ h

open scoped Classical in
theorem pointwise_strictness_rejected :
    ¬∀ {s t : neutralRoot.Elements} (f : s ⟶ t),
      (twoWitnesses.computation.app s).image (witnessType.map f) =
        twoWitnesses.computation.app t := by
  classical
  intro strict
  have h := strict birth
  change (twoWitnesses.computation.app root).image (witnessType.map birth) =
    twoWitnesses.computation.app later at h
  rw [show twoWitnesses.computation.app root = ∅ from empty_current_nonempty_future.1,
    two_witnesses_preserved false, Finset.image_empty] at h
  exact Finset.nonempty_iff_ne_empty.mp ⟨false, by simp⟩ h.symm

/-- The host unit exists at an inhabited empty root; generated return keeps its own premise. -/
theorem host_return_at_empty_root :
    (Behavior.pure (B := witnessType) (c := root) false).app (𝟙 root) = {false} := by
  change {witnessType.map (𝟙 root) false} = {false}
  rw [witnessType.map_id_apply]
  rfl

theorem late_birth_represented_without_generation :
    decode (classify lateBirth) = lateBirth ∧
    ¬∃ M : Generated (finite_constant Unit) FusionExample.evidence,
      M.computation = decode (classify lateBirth) := by
  rw [decode_classify]
  exact ⟨rfl, late_birth_not_generated⟩

/-- Ambient evidence may have infinite inverse fibres even when a behaviour returns one value. -/
theorem infinite_evidence_transport_admitted :
    ¬FiniteTransport RestrictedEvidence.Examples.infiniteMerging ∧
    (Behavior.pure (B := RestrictedEvidence.Examples.infiniteMerging) (c := 0) (7 : Nat)).app
      RestrictedEvidence.Examples.step = {()} :=
  ⟨RestrictedEvidence.Examples.infinite_merge_rejected, rfl⟩

theorem merging_classification_exact :
    ¬Cartesian mergingSubstitution.map ∧
    classify (twoWitnesses.reindex mergingSubstitution merging_finite).computation =
      (classify twoWitnesses.computation).precompose (CategoryOfElements.map mergingSubstitution.map) ≫
        comparison (CategoryOfElements.map mergingSubstitution.map) witnessType ∧
    decode (classify (twoWitnesses.reindex mergingSubstitution merging_finite).computation) =
      (twoWitnesses.reindex mergingSubstitution merging_finite).computation :=
  ⟨merging_not_cartesian, classification_reindex mergingSubstitution.map twoWitnesses.computation,
    decode_classify _⟩

/-- Classification admits a context map that fails the source's structural lifting test. -/
theorem nonlifting_substitution_classifies
    {B : (product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging).Elements ⥤ Type}
    (M : Computation B) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    classify (M.reindex (diagonal RestrictedEvidence.Examples.merging)) =
      (classify M).precompose (CategoryOfElements.map (diagonal RestrictedEvidence.Examples.merging)) ≫
        comparison (CategoryOfElements.map (diagonal RestrictedEvidence.Examples.merging)) B :=
  ⟨RestrictedEvidence.Examples.merging_rejects_contraction, classification_reindex _ M⟩

end MinervaOrder.FutureEvidence.Examples

/-- info: 'MinervaOrder.FutureEvidence.Examples.empty_current_nonempty_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.empty_current_nonempty_future

/-- info: 'MinervaOrder.FutureEvidence.Examples.current_component_does_not_determine_behavior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.current_component_does_not_determine_behavior

/-- info: 'MinervaOrder.FutureEvidence.Examples.pointwise_strictness_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.pointwise_strictness_rejected

/-- info: 'MinervaOrder.FutureEvidence.Examples.host_return_at_empty_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.host_return_at_empty_root

/-- info: 'MinervaOrder.FutureEvidence.Examples.late_birth_represented_without_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.late_birth_represented_without_generation

/-- info: 'MinervaOrder.FutureEvidence.Examples.infinite_evidence_transport_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.infinite_evidence_transport_admitted

/-- info: 'MinervaOrder.FutureEvidence.Examples.merging_classification_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.merging_classification_exact

/-- info: 'MinervaOrder.FutureEvidence.Examples.nonlifting_substitution_classifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Examples.nonlifting_substitution_classifies
