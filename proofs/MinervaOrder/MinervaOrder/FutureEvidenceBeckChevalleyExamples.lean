import MinervaOrder.FutureEvidenceBeckChevalley
import MinervaOrder.FutureEvidenceExamples

namespace MinervaOrder.FutureEvidence.BeckChevalleyExamples

open CategoryTheory RestrictedEvidence Worlds SupportedExamples FunctorToTypesSlice

private abbrev arguments := witnessType
private abbrev projection := totalProjection arguments
private abbrev values := CategoryOfElements.map projection ⋙ witnessType
private abbrev inputs : neutralRoot.Elements ⥤ Type := (Functor.const _).obj PUnit
private noncomputable abbrev computation := monad.free.obj values
private abbrev pulledArguments := RestrictedEvidence.reindex mergingSubstitution.map arguments
private abbrev pulledProjection := totalProjection pulledArguments

private noncomputable def witnessFunction :
    inputs ⟶ (Algebra.valueDependentProduct projection).obj (diagram values) :=
  (Algebra.valueDependentProductAdjunction projection).homEquiv _ _
    (classify (twoWitnesses.computation.reindex projection))

private theorem witnessFunction_at (c : neutralRoot.Elements)
    {d : (totalFunctor arguments).Elements}
    (f : c ⟶ (CategoryOfElements.map projection).obj d) :
    (Algebra.dependentFamilyEquiv projection (diagram values) c
      (witnessFunction.app c PUnit.unit)).app f =
        (classify (twoWitnesses.computation.reindex projection)).app d PUnit.unit := by
  rw [Algebra.dependentFamilyEquiv_apply]
  have natural := witnessFunction.naturality_apply f PUnit.unit
  change witnessFunction.app ((CategoryOfElements.map projection).obj d) PUnit.unit =
    ((Algebra.valueDependentProduct projection).obj (diagram values)).map f
      (witnessFunction.app c PUnit.unit) at natural
  rw [← natural]
  have beta := ((Algebra.valueDependentProductAdjunction projection).homEquiv
    inputs (diagram values)).symm_apply_apply
      (classify (twoWitnesses.computation.reindex projection))
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun α => α.app d PUnit.unit) beta

private abbrev root : merging.Elements := ⟨∅, false⟩
private abbrev current : (totalFunctor pulledArguments).Elements := ⟨∅, ⟨false, false⟩⟩
private abbrev later : (totalFunctor pulledArguments).Elements := ⟨{false}, ⟨false, false⟩⟩

private def atCurrent : root ⟶ (CategoryOfElements.map pulledProjection).obj current :=
  CategoryOfElements.homMk _ _ (𝟙 _) rfl

private def atLater : root ⟶ (CategoryOfElements.map pulledProjection).obj later :=
  CategoryOfElements.homMk _ _ (homOfLE (Finset.empty_subset _)) rfl

private noncomputable def sourceFunction := witnessFunction.app ⟨∅, PUnit.unit⟩ PUnit.unit

private noncomputable def movedFunction :=
  ((Algebra.comprehensionBeckChevalleyIso mergingSubstitution.map arguments).hom.app computation).f.app
    root sourceFunction

theorem merging_preserves_future_witnesses :
    ¬Cartesian mergingSubstitution.map ∧
    let family := Algebra.dependentFamilyEquiv pulledProjection
      ((Algebra.reindex (RestrictedEvidence.extensionMap mergingSubstitution.map arguments)).obj computation).A
      root movedFunction
    (family.app atCurrent).app (𝟙 _) = ∅ ∧
      (family.app atLater).app (𝟙 _) = ({false, true} : Finset Bool) := by
  refine ⟨merging_not_cartesian, ?_⟩
  dsimp only
  change ((Algebra.dependentFamilyEquiv _ _ root
    (((Algebra.comprehensionBeckChevalley mergingSubstitution.map arguments).app computation).f.app
      root sourceFunction)).app atCurrent).app (𝟙 _) = ∅ ∧
    ((Algebra.dependentFamilyEquiv _ _ root
      (((Algebra.comprehensionBeckChevalley mergingSubstitution.map arguments).app computation).f.app
        root sourceFunction)).app atLater).app (𝟙 _) = _
  rw [Algebra.comprehensionBeckChevalley_family, Algebra.comprehensionBeckChevalley_family]
  change ((Algebra.dependentFamilyEquiv projection (diagram values) _
    (witnessFunction.app _ PUnit.unit)).app _).app _ = ∅ ∧
    ((Algebra.dependentFamilyEquiv projection (diagram values) _
      (witnessFunction.app _ PUnit.unit)).app _).app _ = _
  rw [witnessFunction_at, witnessFunction_at]
  exact ⟨FutureEvidence.Examples.empty_current_nonempty_future.1, two_witnesses_preserved false⟩

theorem merging_inverse_recovers_future_witnesses :
    ((Algebra.comprehensionBeckChevalleyIso mergingSubstitution.map arguments).inv.app computation).f.app
      root movedFunction =
        (Algebra.valuePullbackEquiv (Algebra.comprehension_isPullback mergingSubstitution.map arguments)
          computation.A root).symm movedFunction ∧
    (Algebra.valuePullbackEquiv (Algebra.comprehension_isPullback mergingSubstitution.map arguments)
      computation.A root).symm movedFunction = sourceFunction := by
  have formula := Algebra.comprehensionBeckChevalleyIso_inv_apply mergingSubstitution.map arguments
    computation root movedFunction
  refine ⟨formula, formula.symm.trans ?_⟩
  exact congrArg (fun k => k.f.app root sourceFunction)
    ((Algebra.comprehensionBeckChevalleyIso mergingSubstitution.map arguments).app computation).hom_inv_id

private abbrev contractionContext :=
  product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging
private abbrev contractionArguments : contractionContext.Elements ⥤ Type := (Functor.const _).obj Bool
private abbrev contractionProjection := totalProjection contractionArguments
private abbrev contractionValues : (totalFunctor contractionArguments).Elements ⥤ Type :=
  (Functor.const _).obj Bool

private def returnFamily (c : contractionContext.Elements) (b : Bool) :
    FutureFamily (CategoryOfElements.map contractionProjection) (diagram contractionValues) c where
  app _ := Behavior.pure b
  naturality _ _ := rfl

theorem contraction_preserves_return_family (c : RestrictedEvidence.Examples.merging.Elements)
    (b : Bool)
    {d : (totalFunctor (RestrictedEvidence.reindex (diagonal RestrictedEvidence.Examples.merging)
      contractionArguments)).Elements}
    (f : c ⟶ (CategoryOfElements.map (totalProjection
      (RestrictedEvidence.reindex (diagonal RestrictedEvidence.Examples.merging) contractionArguments))).obj d) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    (Algebra.dependentFamilyEquiv _ _ c
      (((Algebra.comprehensionBeckChevalleyIso (diagonal RestrictedEvidence.Examples.merging)
        contractionArguments).hom.app (monad.free.obj contractionValues)).f.app c
        ((Algebra.dependentFamilyEquiv contractionProjection (diagram contractionValues) _).symm
          (returnFamily _ b)))).app f = Behavior.pure b := by
  refine ⟨RestrictedEvidence.Examples.merging_rejects_contraction, ?_⟩
  rw [Algebra.comprehensionBeckChevalleyIso_hom, Algebra.comprehensionBeckChevalley_family]
  exact congrArg (fun family => family.app (FunctorToTypesFuturePullback.mapArrow
    (Algebra.comprehension_isPullback (diagonal RestrictedEvidence.Examples.merging)
      contractionArguments).w f))
    ((Algebra.dependentFamilyEquiv contractionProjection (diagram contractionValues) _).apply_symm_apply
      (returnFamily _ b))

end MinervaOrder.FutureEvidence.BeckChevalleyExamples

/-- info: 'MinervaOrder.FutureEvidence.BeckChevalleyExamples.merging_preserves_future_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BeckChevalleyExamples.merging_preserves_future_witnesses

/-- info: 'MinervaOrder.FutureEvidence.BeckChevalleyExamples.merging_inverse_recovers_future_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BeckChevalleyExamples.merging_inverse_recovers_future_witnesses

/-- info: 'MinervaOrder.FutureEvidence.BeckChevalleyExamples.contraction_preserves_return_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BeckChevalleyExamples.contraction_preserves_return_family
