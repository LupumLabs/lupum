import MinervaOrder.FutureEvidenceDependentFamily
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.FutureEvidence.DependentFamilyExamples

open CategoryTheory RestrictedEvidence FunctorToTypesSlice

private abbrev arguments := RestrictedEvidence.Examples.merging
private abbrev context : RestrictedEvidence.Examples.World ⥤ Type := (Functor.const _).obj PUnit
private abbrev values : arguments.Elements ⥤ Type := (Functor.const _).obj Bool
private abbrev root : context.Elements := ⟨0, PUnit.unit⟩
private abbrev first : arguments.Elements := ⟨0, false⟩
private abbrev second : arguments.Elements := ⟨0, true⟩
private abbrev merged : arguments.Elements := ⟨1, ()⟩

private def atFirst : root ⟶ (CategoryOfElements.map (forget arguments)).obj first :=
  CategoryOfElements.homMk _ _ (𝟙 _) rfl

private def atSecond : root ⟶ (CategoryOfElements.map (forget arguments)).obj second :=
  CategoryOfElements.homMk _ _ (𝟙 _) rfl

private def firstStep : first ⟶ merged :=
  CategoryOfElements.homMk _ _ RestrictedEvidence.Examples.step rfl

private def secondStep : second ⟶ merged :=
  CategoryOfElements.homMk _ _ RestrictedEvidence.Examples.step rfl

theorem merging_family_agrees (b : FutureFamily (CategoryOfElements.map (forget arguments)) values root) :
    b.app atFirst = b.app atSecond := by
  have firstLaw := b.naturality atFirst firstStep
  have secondLaw := b.naturality atSecond secondStep
  change b.app atFirst = b.app (atFirst ≫ (CategoryOfElements.map (forget arguments)).map firstStep)
    at firstLaw
  change b.app atSecond = b.app (atSecond ≫ (CategoryOfElements.map (forget arguments)).map secondStep)
    at secondLaw
  exact firstLaw.trans secondLaw.symm

theorem incompatible_branches_rejected :
    ¬∃ b : FutureFamily (CategoryOfElements.map (forget arguments)) values root,
      b.app atFirst = false ∧ b.app atSecond = true := by
  rintro ⟨b, firstValue, secondValue⟩
  have impossible := (firstValue.symm.trans (merging_family_agrees b)).trans secondValue
  cases impossible

theorem dependent_product_merging_agrees
    (b : ((Algebra.valueDependentProduct (forget arguments)).obj values).obj root) :
    (Algebra.dependentFamilyEquiv (forget arguments) values root b).app atFirst =
      (Algebra.dependentFamilyEquiv (forget arguments) values root b).app atSecond :=
  merging_family_agrees _

private abbrev transportedValues := CategoryOfElements.π arguments ⋙ arguments

private abbrev inputs : context.Elements ⥤ Type := (Functor.const _).obj PUnit

private def argumentSelection : CategoryOfElements.map (forget arguments) ⋙ inputs ⟶ transportedValues where
  app d := ↾fun _ => d.2
  naturality _ _ g := by
    ext _
    exact g.property.symm

private noncomputable def argumentFunction :
    inputs ⟶ (Algebra.valueDependentProduct (forget arguments)).obj transportedValues :=
  (Algebra.valueDependentProductAdjunction (forget arguments)).homEquiv _ _ argumentSelection

private theorem argumentFunction_at {d : arguments.Elements}
    (f : root ⟶ (CategoryOfElements.map (forget arguments)).obj d) :
    (Algebra.dependentFamilyEquiv (forget arguments) transportedValues root
      (argumentFunction.app root PUnit.unit)).app f = d.2 := by
  rw [Algebra.dependentFamilyEquiv_apply]
  have natural := argumentFunction.naturality_apply f PUnit.unit
  change argumentFunction.app ((CategoryOfElements.map (forget arguments)).obj d) PUnit.unit =
    ((Algebra.valueDependentProduct (forget arguments)).obj transportedValues).map f
      (argumentFunction.app root PUnit.unit) at natural
  rw [← natural]
  have beta := ((Algebra.valueDependentProductAdjunction (forget arguments)).homEquiv
    inputs transportedValues).symm_apply_apply argumentSelection
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun α => α.app d PUnit.unit) beta

theorem distinct_values_merge_under_transport :
    let family := Algebra.dependentFamilyEquiv (forget arguments) transportedValues root
      (argumentFunction.app root PUnit.unit)
    family.app atFirst = false ∧ family.app atSecond = true ∧
      transportedValues.map firstStep (family.app atFirst) =
        family.app (atSecond ≫ (CategoryOfElements.map (forget arguments)).map secondStep) := by
  dsimp only
  rw [argumentFunction_at, argumentFunction_at, argumentFunction_at]
  exact ⟨rfl, rfl, rfl⟩

private abbrev emptyArguments : RestrictedEvidence.Examples.World ⥤ Type :=
  (Functor.const _).obj PEmpty

@[implicit_reducible]
def emptyFamilyUnique (B : emptyArguments.Elements ⥤ Type)
    (c : context.Elements) : Unique (FutureFamily (CategoryOfElements.map (forget emptyArguments)) B c) := by
  refine ⟨⟨{ app := fun {d} _ => d.2.elim, naturality := fun {d} _ _ => d.2.elim }⟩, ?_⟩
  intro b
  apply FutureFamily.ext
  intro d _
  exact d.2.elim

@[implicit_reducible]
noncomputable def emptyDependentProductUnique (B : emptyArguments.Elements ⥤ Type)
    (c : context.Elements) : Unique (((Algebra.valueDependentProduct (forget emptyArguments)).obj B).obj c) := by
  letI := emptyFamilyUnique B c
  exact Equiv.unique (Algebra.dependentFamilyEquiv (forget emptyArguments) B c)

end MinervaOrder.FutureEvidence.DependentFamilyExamples

/-- info: 'MinervaOrder.FutureEvidence.DependentFamilyExamples.merging_family_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentFamilyExamples.merging_family_agrees

/-- info: 'MinervaOrder.FutureEvidence.DependentFamilyExamples.incompatible_branches_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentFamilyExamples.incompatible_branches_rejected

/-- info: 'MinervaOrder.FutureEvidence.DependentFamilyExamples.dependent_product_merging_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentFamilyExamples.dependent_product_merging_agrees

/-- info: 'MinervaOrder.FutureEvidence.DependentFamilyExamples.distinct_values_merge_under_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentFamilyExamples.distinct_values_merge_under_transport

/-- info: 'MinervaOrder.FutureEvidence.DependentFamilyExamples.emptyFamilyUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentFamilyExamples.emptyFamilyUnique

/-- info: 'MinervaOrder.FutureEvidence.DependentFamilyExamples.emptyDependentProductUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentFamilyExamples.emptyDependentProductUnique
