import dCBPVplus.Specification
import MinervaOrder.FutureEvidenceAlgebraicSection
import MinervaOrder.FutureEvidenceAlgebraicPreservation
import MinervaOrder.FutureEvidenceAlgebraicBase
import Minerva.Affect.OrdinarySequencing

/-!
# What the signed profile construction already proves

Fix a dependent tail, its negative restriction, a computation algebra, and
positive algebra transport. The library constructs extension from pure-return
bodies and proves uniqueness among algebraic sections. These declarations reuse
that construction; they do not infer the supplied signed structure.

`extension` fills the independent operation/unit problem for each supplied
`PositiveFamily`. `classification` identifies exactly the algebraic sections
recovered from their pure boundary.
Admitted tail maps satisfy the independent substitution law, including the
family obtained by two successive pullbacks along a composite map.
The canonical empty-tail, constant-free-algebra instance satisfies `OrdinaryLaw`
after removing its unit coordinates through complete-profile comparisons.
Canonical changes of base satisfy the independent cross-base substitution law.
Their identity and composition laws retain the existing motive comparisons.
Kleisli pullback preserves the extensions selected by the signed families.
The remaining model-wide and source-language questions are in README.md.
-/

namespace MinervaChallenge.DcbpvPlus.ExistingModel

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def extension (F : PositiveFamily N P) :
    Specification.DependentExtensionAt (unit A) Θ P.A :=
  ⟨extend F, unit_law F⟩

noncomputable def classification (F : PositiveFamily N P) :
    { s : Section P.A // AlgebraicSection.Algebraic F s } ≃ Body P :=
  AlgebraicSection.restrictEquiv F

theorem extension_is_algebraic (F : PositiveFamily N P) (b : Body P) :
    AlgebraicSection.Algebraic F ((extension F).1 b) :=
  AlgebraicSection.extend_algebraic F b

theorem extension_unique (F : PositiveFamily N P) (b : Body P)
    {s : Section P.A} (algebraic : AlgebraicSection.Algebraic F s)
    (boundary : SectionExtension.restrict (unitLift Θ) P.A s = b) :
    (extension F).1 b = s := by
  rw [← boundary]
  exact AlgebraicSection.algebraic_extend_restrict F algebraic

theorem compatible_motive_map {Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} (k : PositiveMap F G) :
    SectionExtension.MotiveMapLaw (unitLift Θ) (extension F) (extension G) k.map.f :=
  AlgebraicSection.extend_map_of_algebraic k

section Tail

variable {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {M : NegativeTail Ψ} (h : NegativeMap N M)
  {Q : Algebra (totalFunctor Ψ).Elements}

/-- The independent square comparison recovers the construction's pure body. -/
theorem tail_body (b : Body Q) :
    SectionExtension.pullBody (unitLift Ψ) (unitLift Θ)
        (TailSubstitution.onSingleton h) (totalNatTrans h.map)
        (TailSubstitution.singleton_lift h).symm Q.A b =
      TailSubstitution.body h b := rfl

/-- Admitted tail maps satisfy the independent substitution contract. -/
theorem compatible_tail_substitution (F : PositiveFamily M Q) :
    SectionExtension.SubstitutionLaw (unitLift Ψ) (unitLift Θ)
      (TailSubstitution.onSingleton h) (totalNatTrans h.map)
      (TailSubstitution.singleton_lift h).symm Q.A
      (extension F) (extension (h.positiveFamily F)) := by
  intro b
  rw [tail_body]
  exact (AlgebraicSection.extend_pullTail h F b).symm

/-- Sequentially induced families satisfy the composite substitution contract. -/
theorem compatible_tail_composition
    {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (k : NegativeMap M L)
    {R : Algebra (totalFunctor Ω).Elements} (F : PositiveFamily L R) :
    SectionExtension.SubstitutionLaw (unitLift Ω) (unitLift Θ)
      (TailSubstitution.onSingleton (h.comp k)) (totalNatTrans (h.comp k).map)
      (TailSubstitution.singleton_lift (h.comp k)).symm R.A
      (extension F) (extension (h.positiveFamily (k.positiveFamily F))) := by
  intro b
  rw [tail_body]
  have first := AlgebraicSection.extend_pullTail h (k.positiveFamily F)
    (TailSubstitution.body k b)
  rw [AlgebraicSection.extend_pullTail k F b] at first
  exact first.symm

end Tail

section Base

variable {D E : C ⥤ Type u} (θ : D ⟶ E) {V : E.Elements ⥤ Type u}
  {Ξ : (FutureEvidence.diagram V).Elements ⥤ Type u}
  {L : NegativeTail Ξ} {Q : Algebra (totalFunctor Ξ).Elements}

theorem base_body (b : Body Q) :
    SectionExtension.pullBodyOver (CategoryOfElements.map θ)
      (unitLift Ξ) (unitLift (BaseSubstitution.native θ V ⋙ Ξ))
      (BaseSubstitution.singletonLift θ Ξ) (BaseSubstitution.lift θ Ξ)
      (BaseSubstitution.singletonLift_unit θ Ξ).symm Q.A b =
        BaseSubstitution.body θ b := rfl

/-- Canonical changes of base satisfy the independent cross-base contract. -/
theorem compatible_base_substitution (F : PositiveFamily L Q) :
    SectionExtension.SubstitutionLawOver (CategoryOfElements.map θ)
      (unitLift Ξ) (unitLift (BaseSubstitution.native θ V ⋙ Ξ))
      (BaseSubstitution.singletonLift θ Ξ) (BaseSubstitution.lift θ Ξ)
      (BaseSubstitution.singletonLift_unit θ Ξ).symm Q.A
      (extension F) (extension (BaseSubstitution.positiveFamily θ F)) := by
  intro b
  rw [base_body]
  exact (BaseSubstitution.extend_pull θ F b).symm

end Base

section BaseCoherence

variable {D E G : C ⥤ Type u}

/-- Identity base change retains the canonical motive and tail comparisons. -/
theorem compatible_base_identity {V : D.Elements ⥤ Type u}
    {Ξ : (FutureEvidence.diagram V).Elements ⥤ Type u}
    {L : NegativeTail Ξ} {Q : Algebra (totalFunctor Ξ).Elements}
    (F : PositiveFamily L Q) :
    SectionExtension.ExtensionComparisonLaw (unitLift Ξ)
      (unitLift (BaseSubstitution.native (𝟙 D) V ⋙ Ξ))
      Q.A ((BaseSubstitution.motive (𝟙 D) Ξ).obj Q).A
      (CategoryOfElements.map (totalNatTrans (BaseSubstitution.tailIdentity Ξ).hom))
      ((BaseSubstitution.motiveIdentity Ξ).hom.app Q).f
      (extension F) (extension (BaseSubstitution.positiveFamily (𝟙 D) F))
      (fun b => b) (BaseSubstitution.body (𝟙 D)) := by
  intro b
  exact BaseSubstitution.extend_identity F b

/-- Direct and successive base changes agree after the existing motive comparison. -/
theorem compatible_base_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {V : G.Elements ⥤ Type u} {Ξ : (FutureEvidence.diagram V).Elements ⥤ Type u}
    {L : NegativeTail Ξ} {Q : Algebra (totalFunctor Ξ).Elements}
    (F : PositiveFamily L Q) :
    SectionExtension.ExtensionComparisonLaw
      (unitLift (BaseSubstitution.native θ (reindex ρ V) ⋙ BaseSubstitution.native ρ V ⋙ Ξ))
      (unitLift (BaseSubstitution.native (θ ≫ ρ) V ⋙ Ξ))
      ((BaseSubstitution.motive θ (BaseSubstitution.native ρ V ⋙ Ξ)).obj
        ((BaseSubstitution.motive ρ Ξ).obj Q)).A
      ((BaseSubstitution.motive (θ ≫ ρ) Ξ).obj Q).A
      (CategoryOfElements.map (totalNatTrans (BaseSubstitution.tailComposition θ ρ Ξ).hom))
      ((BaseSubstitution.motiveComposition θ ρ Ξ).hom.app Q).f
      (extension (BaseSubstitution.positiveFamily θ (BaseSubstitution.positiveFamily ρ F)))
      (extension (BaseSubstitution.positiveFamily (θ ≫ ρ) F))
      (fun b : Body Q => BaseSubstitution.body θ (BaseSubstitution.body ρ b))
      (BaseSubstitution.body (θ ≫ ρ)) := by
  intro b
  exact BaseSubstitution.extend_composition θ ρ F b

end BaseCoherence

/-- Kleisli pullback preserves the extensions selected by the signed families. -/
theorem compatible_effectful_composition {B : C ⥤ Type u}
    (g : A ⟶ FutureEvidence.diagram B)
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    {L : NegativeTail Ξ} {Q : Algebra (totalFunctor Ξ).Elements}
    (F : PositiveFamily L Q) :
    SectionExtension.ExtensionPullbackLaw (unitLift Ξ)
      (unitLift (reindex (Safety.kleisli g) Ξ)) Q.A
      (CategoryOfElements.map (KleisliRefinement.lift g Ξ))
      (extension F) (extension (KleisliRefinement.positiveFamily g F)) := by
  intro b
  exact AlgebraicSection.composition_of_algebraic g F b

private def mapOfSection {D E : C ⥤ Type u}
    (s : SectionExtension.Section (CategoryOfElements.π D ⋙ E)) : D ⟶ E where
  app c := ↾fun d => s.app ⟨c, d⟩ PUnit.unit
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact s.naturality_apply
      (CategoryOfElements.homMk ⟨c, x⟩ ⟨d, D.map f x⟩ f rfl) PUnit.unit

/-- The same signed extension, through canonical unit-context comparisons. -/
noncomputable def ordinaryExtension (A B : C ⥤ Type u) :
    SectionExtension.ExtensionAt (monad.η.app A)
      (CategoryOfElements.π (monad.obj A) ⋙ monad.obj B) :=
  ⟨fun b => Specification.sectionOfMap
      (Minerva.Affect.OrdinarySequencing.extendMap (mapOfSection b)), by
    intro b
    ext x t
    cases t
    exact congrArg (fun f => f.app x.1 x.2)
      (Minerva.Affect.OrdinarySequencing.unit_extendMap (mapOfSection b))⟩

theorem ordinary_agreement (A B : C ⥤ Type u) :
    Specification.OrdinaryLaw monad A B (ordinaryExtension A B) := by
  intro k
  change Specification.sectionOfMap (Minerva.Affect.OrdinarySequencing.extendMap k) = _
  rw [Minerva.Affect.OrdinarySequencing.extendMap_eq]
  rfl

end MinervaChallenge.DcbpvPlus.ExistingModel

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.extension

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.classification

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.extension_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.extension_unique

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_motive_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_motive_map

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.tail_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.tail_body

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_tail_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_tail_substitution

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_tail_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_tail_composition

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.ordinaryExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.ordinaryExtension

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.ordinary_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.ordinary_agreement

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.base_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.base_body

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_base_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_base_substitution

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_base_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_base_identity

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_base_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_base_composition

/-- info: 'MinervaChallenge.DcbpvPlus.ExistingModel.compatible_effectful_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaChallenge.DcbpvPlus.ExistingModel.compatible_effectful_composition
