import MinervaOrder.FutureEvidenceAlgebra
import MinervaOrder.FutureEvidenceExamples

namespace MinervaOrder.FutureEvidence.AlgebraExamples

open CategoryTheory RestrictedEvidence Worlds SupportedExamples

theorem merging_algebra_action (X : Algebra neutralRoot.Elements) (c : merging.Elements)
    (R : Behavior (CategoryOfElements.map mergingSubstitution.map ⋙ X.A) c) :
    ¬Cartesian mergingSubstitution.map ∧
    ((Algebra.reindex mergingSubstitution.map).obj X).a.app c R =
      X.a.app ((CategoryOfElements.map mergingSubstitution.map).obj c)
        (R.extendContext mergingSubstitution.map) :=
  ⟨merging_not_cartesian, Algebra.reindex_action _ X c R⟩

theorem merging_algebra_hom {X Y : Algebra neutralRoot.Elements} (f : X ⟶ Y)
    (c : merging.Elements) (R : Behavior (CategoryOfElements.map mergingSubstitution.map ⋙ X.A) c) :
    ¬Cartesian mergingSubstitution.map ∧
    ((Algebra.reindex mergingSubstitution.map).map f).f.app c
        (((Algebra.reindex mergingSubstitution.map).obj X).a.app c R) =
      ((Algebra.reindex mergingSubstitution.map).obj Y).a.app c
        (R.map ((Algebra.reindex mergingSubstitution.map).map f).f) :=
  ⟨merging_not_cartesian, Algebra.hom_action ((Algebra.reindex mergingSubstitution.map).map f) c R⟩

theorem growing_weakening_algebra (X : Algebra RestrictedEvidence.Examples.stable.Elements)
    (c : RestrictedEvidence.Examples.growing.Elements)
    (R : Behavior (CategoryOfElements.map (forget RestrictedEvidence.Examples.growing) ⋙ X.A) c) :
    ¬Lifts (forget RestrictedEvidence.Examples.growing) ∧
    ((Algebra.reindex (forget RestrictedEvidence.Examples.growing)).obj X).a.app c R =
      X.a.app ((CategoryOfElements.map (forget RestrictedEvidence.Examples.growing)).obj c)
        (R.extendContext (forget RestrictedEvidence.Examples.growing)) :=
  ⟨RestrictedEvidence.Examples.growing_rejects_weakening, Algebra.reindex_action _ X c R⟩

theorem contraction_free_counit
    (X : Algebra (product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging).Elements) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    (Algebra.freeReindex (diagonal RestrictedEvidence.Examples.merging)).inv.app X.A ≫
        (Algebra.reindex (diagonal RestrictedEvidence.Examples.merging)).map (monad.adj.counit.app X) =
      monad.adj.counit.app ((Algebra.reindex (diagonal RestrictedEvidence.Examples.merging)).obj X) :=
  ⟨RestrictedEvidence.Examples.merging_rejects_contraction, Algebra.adjunction_counit_reindex _ X⟩

private abbrev input : neutralRoot.Elements ⥤ Type := (Functor.const _).obj PUnit
private abbrev root : neutralRoot.Elements := ⟨∅, PUnit.unit⟩
private abbrev later : neutralRoot.Elements := ⟨{false}, PUnit.unit⟩

private def birth : root ⟶ later :=
  CategoryOfElements.homMk _ _ (homOfLE (Finset.empty_subset _)) rfl

private noncomputable def twoWitnessHom : monad.free.obj input ⟶ monad.free.obj witnessType :=
  (Algebra.homEquiv input (monad.free.obj witnessType)).symm (classify twoWitnesses.computation)

theorem free_transpose_preserves_future :
    (twoWitnessHom.f.app root (Behavior.pure PUnit.unit)).app (𝟙 root) = ∅ ∧
    (twoWitnessHom.f.app root (Behavior.pure PUnit.unit)).app birth = ({false, true} : Finset Bool) := by
  have returned := congrArg (fun α => α.app root PUnit.unit)
    ((Algebra.homEquiv input (monad.free.obj witnessType)).apply_symm_apply
      (classify twoWitnesses.computation))
  change twoWitnessHom.f.app root (Behavior.pure PUnit.unit) =
    (classify twoWitnesses.computation).app root PUnit.unit at returned
  rw [returned]
  exact Examples.empty_current_nonempty_future

theorem merging_free_transpose :
    Algebra.homEquiv (CategoryOfElements.map mergingSubstitution.map ⋙ input)
        ((Algebra.reindex mergingSubstitution.map).obj (monad.free.obj witnessType))
        ((Algebra.freeReindex mergingSubstitution.map).inv.app input ≫
          (Algebra.reindex mergingSubstitution.map).map twoWitnessHom) =
      Functor.whiskerLeft (CategoryOfElements.map mergingSubstitution.map)
        (classify twoWitnesses.computation) := by
  rw [Algebra.homEquiv_reindex]
  exact congrArg (Functor.whiskerLeft (CategoryOfElements.map mergingSubstitution.map))
    ((Algebra.homEquiv input (monad.free.obj witnessType)).apply_symm_apply _)

theorem merging_free_inverse_transpose :
    (Algebra.homEquiv (CategoryOfElements.map mergingSubstitution.map ⋙ input)
        ((Algebra.reindex mergingSubstitution.map).obj (monad.free.obj witnessType))).symm
        (Functor.whiskerLeft (CategoryOfElements.map mergingSubstitution.map)
          (classify twoWitnesses.computation)) =
      (Algebra.freeReindex mergingSubstitution.map).inv.app input ≫
        (Algebra.reindex mergingSubstitution.map).map twoWitnessHom :=
  Algebra.homEquiv_symm_reindex mergingSubstitution.map input (monad.free.obj witnessType)
    (classify twoWitnesses.computation)

theorem merging_composite_free_comparison :
    ¬Cartesian (diagonal merging ≫ forget (product merging merging)) ∧
    (Algebra.freeReindex (diagonal merging ≫ forget (product merging merging))).hom.app witnessType =
      (Algebra.reindexComposition (diagonal merging) (forget (product merging merging))).hom.app
          (monad.free.obj witnessType) ≫
        (Algebra.reindex (diagonal merging)).map
          ((Algebra.freeReindex (forget (product merging merging))).hom.app witnessType) ≫
        (Algebra.freeReindex (diagonal merging)).hom.app
          (CategoryOfElements.map (forget (product merging merging)) ⋙ witnessType) :=
  ⟨merging_not_cartesian,
    Algebra.freeReindex_composition (diagonal merging) (forget (product merging merging)) witnessType⟩

end MinervaOrder.FutureEvidence.AlgebraExamples

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.merging_algebra_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.merging_algebra_action

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.merging_algebra_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.merging_algebra_hom

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.growing_weakening_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.growing_weakening_algebra

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.contraction_free_counit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.contraction_free_counit

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.free_transpose_preserves_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.free_transpose_preserves_future

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.merging_free_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.merging_free_transpose

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.merging_free_inverse_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.merging_free_inverse_transpose

/-- info: 'MinervaOrder.FutureEvidence.AlgebraExamples.merging_composite_free_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraExamples.merging_composite_free_comparison
