import MinervaOrder.FutureEvidenceBranches
import MinervaOrder.FutureEvidenceExamples

namespace MinervaOrder.FutureEvidence.BranchExamples

open CategoryTheory RestrictedEvidence Worlds SupportedExamples FunctorToTypesSlice FunctorToTypesSum

private abbrev values (K : Type) [Category K] : K ⥤ Type := (Functor.const _).obj Bool

private def negate (K : Type) [Category K] : values K ⟶ values K where
  app _ := ↾Bool.not
  naturality _ _ _ := rfl

private noncomputable def program {C : Type} [Category C] {Γ : C ⥤ Type}
    (A B : Γ.Elements ⥤ Type) :
    monad.free.obj (values (totalFunctor (sum A B)).Elements) ⟶
      monad.free.obj (values (totalFunctor (sum A B)).Elements) :=
  Algebra.branchGlue A B (𝟙 _) ((Algebra.reindex (rightInclusion A B)).map (monad.free.map (negate _)))

private theorem program_left {C : Type} [Category C] {Γ : C ⥤ Type}
    (A B : Γ.Elements ⥤ Type) (c : (totalFunctor A).Elements)
    (R : Behavior (values (totalFunctor (sum A B)).Elements)
      ((CategoryOfElements.map (leftInclusion A B)).obj c)) :
    (program A B).f.app ((CategoryOfElements.map (leftInclusion A B)).obj c) R = R := by
  rcases c with ⟨w, γ, a⟩
  rfl

private theorem program_right_pure {C : Type} [Category C] {Γ : C ⥤ Type}
    (A B : Γ.Elements ⥤ Type) (c : (totalFunctor B).Elements) :
    (program A B).f.app ((CategoryOfElements.map (rightInclusion A B)).obj c)
      (Behavior.pure false) = Behavior.pure true := by
  rcases c with ⟨w, γ, b⟩
  apply Behavior.ext
  intro d f
  change ({false} : Finset Bool).image Bool.not = {true}
  simp

private abbrev arguments := witnessType
private abbrev sumContext := totalFunctor (sum arguments arguments)
private abbrev pulledSum := totalFunctor
  (sum (RestrictedEvidence.reindex mergingSubstitution.map arguments)
    (RestrictedEvidence.reindex mergingSubstitution.map arguments))
private abbrev root : sumContext.Elements := ⟨∅, PUnit.unit, Sum.inl false⟩
private abbrev later : sumContext.Elements := ⟨{false}, PUnit.unit, Sum.inl false⟩
private abbrev leftRoot : pulledSum.Elements := ⟨∅, false, Sum.inl false⟩
private abbrev rightRoot : pulledSum.Elements := ⟨∅, false, Sum.inr false⟩

private def birth : root ⟶ later :=
  CategoryOfElements.homMk _ _ (homOfLE (Finset.empty_subset _)) rfl

private noncomputable def witnesses : Behavior (values sumContext.Elements) root :=
  (classify (twoWitnesses.computation.reindex (totalProjection (sum arguments arguments)))).app
    root PUnit.unit

private noncomputable def mergingProgram :=
  (Algebra.reindex (RestrictedEvidence.extensionMap mergingSubstitution.map (sum arguments arguments))).map
    (program arguments arguments)

theorem merging_preserves_branch_observations :
    ¬Cartesian mergingSubstitution.map ∧
    (mergingProgram.f.app leftRoot witnesses).app (𝟙 root) = ∅ ∧
    (mergingProgram.f.app leftRoot witnesses).app birth = ({false, true} : Finset Bool) ∧
    mergingProgram.f.app rightRoot (Behavior.pure false) = Behavior.pure true := by
  refine ⟨merging_not_cartesian, ?_, ?_, ?_⟩
  · exact FutureEvidence.Examples.empty_current_nonempty_future.1
  · exact two_witnesses_preserved false
  · exact program_right_pure arguments arguments ⟨∅, PUnit.unit, false⟩

private noncomputable abbrev computation := monad.free.obj (values sumContext.Elements)

private noncomputable def regluedMergingProgram :=
  Algebra.branchGlue (RestrictedEvidence.reindex mergingSubstitution.map arguments)
    (RestrictedEvidence.reindex mergingSubstitution.map arguments)
    ((Algebra.leftBranchReindex arguments arguments mergingSubstitution.map).hom.app computation ≫
      (Algebra.reindex (RestrictedEvidence.extensionMap mergingSubstitution.map arguments)).map
        (𝟙 ((Algebra.reindex (leftInclusion arguments arguments)).obj computation)) ≫
      (Algebra.leftBranchReindex arguments arguments mergingSubstitution.map).inv.app computation)
    ((Algebra.rightBranchReindex arguments arguments mergingSubstitution.map).hom.app computation ≫
      (Algebra.reindex (RestrictedEvidence.extensionMap mergingSubstitution.map arguments)).map
        ((Algebra.reindex (rightInclusion arguments arguments)).map (monad.free.map (negate _))) ≫
      (Algebra.rightBranchReindex arguments arguments mergingSubstitution.map).inv.app computation)

theorem regluing_merging_branches_recovers_observations :
    regluedMergingProgram.f.app leftRoot witnesses = witnesses ∧
    regluedMergingProgram.f.app rightRoot (Behavior.pure false) = Behavior.pure true := by
  have same := Algebra.branchGlue_reindex arguments arguments mergingSubstitution.map
    (𝟙 ((Algebra.reindex (leftInclusion arguments arguments)).obj computation))
    ((Algebra.reindex (rightInclusion arguments arguments)).map (monad.free.map (negate _)))
  change mergingProgram = regluedMergingProgram at same
  rw [← same]
  exact ⟨rfl, merging_preserves_branch_observations.2.2.2⟩

private abbrev contractionContext := product RestrictedEvidence.Examples.merging RestrictedEvidence.Examples.merging
private abbrev contractionArguments : contractionContext.Elements ⥤ Type := (Functor.const _).obj Bool

private noncomputable def contractionProgram :=
  (Algebra.reindex (RestrictedEvidence.extensionMap (diagonal RestrictedEvidence.Examples.merging)
    (sum contractionArguments contractionArguments))).map (program contractionArguments contractionArguments)

theorem contraction_keeps_branches_distinct (w : RestrictedEvidence.Examples.World)
    (x : RestrictedEvidence.Examples.merging.obj w) :
    ¬Lifts (diagonal RestrictedEvidence.Examples.merging) ∧
    contractionProgram.f.app ⟨w, x, Sum.inl false⟩ (Behavior.pure false) = Behavior.pure false ∧
    contractionProgram.f.app ⟨w, x, Sum.inr false⟩ (Behavior.pure false) = Behavior.pure true :=
  ⟨RestrictedEvidence.Examples.merging_rejects_contraction,
    program_left contractionArguments contractionArguments ⟨w, (x, x), false⟩ _,
    program_right_pure contractionArguments contractionArguments ⟨w, (x, x), false⟩⟩

private abbrev growthContext : RestrictedEvidence.Examples.World ⥤ Type := (Functor.const _).obj PUnit
private abbrev growth : growthContext.Elements ⥤ Type :=
  CategoryOfElements.π growthContext ⋙ RestrictedEvidence.Examples.growing
private abbrev stable : growthContext.Elements ⥤ Type := (Functor.const _).obj PUnit

theorem branch_born_after_empty_fibre :
    IsEmpty (growth.obj ⟨0, PUnit.unit⟩) ∧
    (program growth stable).f.app ⟨0, PUnit.unit, Sum.inr PUnit.unit⟩
      (Behavior.pure false) = Behavior.pure true ∧
    (program growth stable).f.app ⟨1, PUnit.unit, Sum.inl ()⟩
      (Behavior.pure false) = Behavior.pure false :=
  ⟨by change IsEmpty Empty; infer_instance, program_right_pure growth stable ⟨0, PUnit.unit, PUnit.unit⟩,
    program_left growth stable ⟨1, PUnit.unit, ()⟩ _⟩

theorem empty_branch_stacks_unique {C : Type} [Category C] {Γ : C ⥤ Type}
    (X Y : Algebra (totalFunctor (FunctorToTypesSum.zero : Γ.Elements ⥤ Type)).Elements)
    (f g : X ⟶ Y) : f = g :=
  (Algebra.emptyBranchHomUnique X Y).uniq f |>.trans ((Algebra.emptyBranchHomUnique X Y).uniq g).symm

end MinervaOrder.FutureEvidence.BranchExamples

/-- info: 'MinervaOrder.FutureEvidence.BranchExamples.merging_preserves_branch_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BranchExamples.merging_preserves_branch_observations

/-- info: 'MinervaOrder.FutureEvidence.BranchExamples.regluing_merging_branches_recovers_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BranchExamples.regluing_merging_branches_recovers_observations

/-- info: 'MinervaOrder.FutureEvidence.BranchExamples.contraction_keeps_branches_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BranchExamples.contraction_keeps_branches_distinct

/-- info: 'MinervaOrder.FutureEvidence.BranchExamples.branch_born_after_empty_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BranchExamples.branch_born_after_empty_fibre

/-- info: 'MinervaOrder.FutureEvidence.BranchExamples.empty_branch_stacks_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BranchExamples.empty_branch_stacks_unique
