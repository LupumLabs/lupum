import MinervaOrder.FutureEvidenceIndexed
import MinervaOrder.FutureEvidenceExamples

namespace MinervaOrder.FutureEvidence.IndexedExamples

open CategoryTheory RestrictedEvidence Worlds SupportedExamples

/-- The inverse handles every local future profile, including ones not supplied by a global section. -/
theorem merging_profile_recovered (c : merging.Elements)
    (R : Behavior (CategoryOfElements.map mergingSubstitution.map ⋙ witnessType) c) :
    ¬Cartesian mergingSubstitution.map ∧
    (R.extendContext mergingSubstitution.map).precompose
      (CategoryOfElements.map mergingSubstitution.map) = R :=
  ⟨merging_not_cartesian, Behavior.precompose_extendContext _ R⟩

theorem growing_weakening_invertible
    (B : RestrictedEvidence.Examples.stable.Elements ⥤ Type)
    (c : RestrictedEvidence.Examples.growing.Elements)
    (R : Behavior (CategoryOfElements.map (forget RestrictedEvidence.Examples.growing) ⋙ B) c) :
    ¬Lifts (forget RestrictedEvidence.Examples.growing) ∧
    (R.extendContext (forget RestrictedEvidence.Examples.growing)).precompose
      (CategoryOfElements.map (forget RestrictedEvidence.Examples.growing)) = R :=
  ⟨RestrictedEvidence.Examples.growing_rejects_weakening, Behavior.precompose_extendContext _ R⟩

theorem contraction_invertible
    (B : (product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging).Elements ⥤ Type)
    (c : RestrictedEvidence.Examples.merging.Elements)
    (R : Behavior (CategoryOfElements.map (diagonal RestrictedEvidence.Examples.merging) ⋙ B) c) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    (R.extendContext (diagonal RestrictedEvidence.Examples.merging)).precompose
      (CategoryOfElements.map (diagonal RestrictedEvidence.Examples.merging)) = R :=
  ⟨RestrictedEvidence.Examples.merging_rejects_contraction, Behavior.precompose_extendContext _ R⟩

theorem contraction_multiplication
    (B : (product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging).Elements ⥤ Type)
    (c : RestrictedEvidence.Examples.merging.Elements)
    (R : Behavior (diagram B)
      ((CategoryOfElements.map (diagonal RestrictedEvidence.Examples.merging)).obj c)) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    (contextIso (diagonal RestrictedEvidence.Examples.merging) B).hom.app c R.join =
      (((contextIso (diagonal RestrictedEvidence.Examples.merging) (diagram B)).hom.app c R).map
        (contextIso (diagonal RestrictedEvidence.Examples.merging) B).hom).join :=
  ⟨RestrictedEvidence.Examples.merging_rejects_contraction, contextIso_multiplication _ c R⟩

end MinervaOrder.FutureEvidence.IndexedExamples

/-- info: 'MinervaOrder.FutureEvidence.IndexedExamples.merging_profile_recovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IndexedExamples.merging_profile_recovered

/-- info: 'MinervaOrder.FutureEvidence.IndexedExamples.growing_weakening_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IndexedExamples.growing_weakening_invertible

/-- info: 'MinervaOrder.FutureEvidence.IndexedExamples.contraction_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IndexedExamples.contraction_invertible

/-- info: 'MinervaOrder.FutureEvidence.IndexedExamples.contraction_multiplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IndexedExamples.contraction_multiplication
