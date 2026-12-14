import Minerva.Experiments.FutureEvidence.FiniteProfileExtension
import Minerva.Experiments.FutureEvidence.ProfileOrderedTruth

/-! Exact reconstruction of the existing ordered truth action and its observations. -/

namespace Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension FiniteProfileExtension

private instance : FiniteFutures (Fin 5) := FiniteFutures.ofFinite _

noncomputable def truthCriterion :
    Criterion (restrict (ProfileOrderedTruth.algebra (Fin 5)))
      (Joins.ofAlgebra (ProfileOrderedTruth.algebra (Fin 5))) :=
  ofExtension (Extension.ofAlgebra (ProfileOrderedTruth.algebra (Fin 5))) _ (fun _ _ _ => rfl)

theorem reconstruct_truth_action {c : Fin 5}
    (R : Behavior (ProfileOrderedTruth.algebra (Fin 5)).A c) :
    truthCriterion.lifts.evaluate R = (ProfileOrderedTruth.algebra (Fin 5)).a.app c R :=
  congrArg (fun E => E.action.app c R)
    (reconstruct_ofExtension (Extension.ofAlgebra (ProfileOrderedTruth.algebra (Fin 5)))
      _ (fun _ _ _ => rfl))

theorem reconstruct_truth_algebra :
    truthCriterion.extension.algebra = ProfileOrderedTruth.algebra (Fin 5) :=
  congrArg Extension.algebra
    (reconstruct_ofExtension (Extension.ofAlgebra (ProfileOrderedTruth.algebra (Fin 5)))
      _ (fun _ _ _ => rfl))

theorem reconstruct_truth_order {c : Fin 5} (x y : (ProfileOrderedTruth.algebra (Fin 5)).A.obj c) :
    AlgebraOrder.Le truthCriterion.extension.algebra x y ↔
      AlgebraOrder.Le (ProfileOrderedTruth.algebra (Fin 5)) x y :=
  truthCriterion.extension.le_iff _ truthCriterion.extension_joins x y

theorem truth_release_prime {c : Fin 5}
    (R : Behavior (ProfileOrderedTruth.algebra (Fin 5)).A c) :
    (ProfileOrderedTruth.release.f.app c (truthCriterion.lifts.evaluate R)).arrows (𝟙 c) ↔
      ∃ q ∈ R.app (𝟙 c), (ProfileOrderedTruth.release.f.app c q).arrows (𝟙 c) := by
  rw [reconstruct_truth_action]
  exact ProfileOrderedTruth.release_prime R

theorem truth_cleanup_prime {c : Fin 5}
    (R : Behavior (ProfileOrderedTruth.algebra (Fin 5)).A c) :
    (ProfileOrderedTruth.cleanup.f.app c (truthCriterion.lifts.evaluate R)).arrows (𝟙 c) ↔
      ∃ q ∈ R.app (𝟙 c), (ProfileOrderedTruth.cleanup.f.app c q).arrows (𝟙 c) := by
  rw [reconstruct_truth_action]
  exact ProfileOrderedTruth.cleanup_prime R

end Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.truthCriterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.truthCriterion

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.reconstruct_truth_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.reconstruct_truth_action

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.reconstruct_truth_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.reconstruct_truth_algebra

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.reconstruct_truth_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.reconstruct_truth_order

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.truth_release_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.truth_release_prime

/-- info: 'Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.truth_cleanup_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FiniteProfileExtensionExamples.truth_cleanup_prime
