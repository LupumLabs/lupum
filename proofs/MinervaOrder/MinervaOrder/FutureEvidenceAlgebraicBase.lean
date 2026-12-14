import MinervaOrder.FutureEvidenceAlgebraicPreservation
import MinervaOrder.FutureEvidenceBaseLaws

/-!
# Algebraic sections under ordinary base substitution

The chosen signed family is transported by the existing base-change maps.
Identity and composition retain their dependent motive comparisons.
-/

namespace MinervaOrder.FutureEvidence.AlgebraicSection

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {D E G : C ⥤ Type u}
  (θ : D ⟶ E) {A : E.Elements ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def pullBase (t : Section P.A) :
    Section ((BaseSubstitution.motive θ Θ).obj P).A :=
  t.precompose (elementsLift (CategoryOfElements.map θ) (BaseSubstitution.lift θ Θ))

theorem pullBase_extend (F : PositiveFamily N P) (b : Body P) :
    pullBase θ (extend F b) =
      extend (BaseSubstitution.positiveFamily θ F) (BaseSubstitution.body θ b) :=
  (BaseSubstitution.extend_pull θ F b).symm

theorem algebraic_pullBase (F : PositiveFamily N P) {t : Section P.A}
    (ht : Algebraic F t) : Algebraic (BaseSubstitution.positiveFamily θ F) (pullBase θ t) := by
  rw [← algebraic_extend_restrict F ht, pullBase_extend]
  exact extend_algebraic _ _

theorem restrict_pullBase (F : PositiveFamily N P) {t : Section P.A} (ht : Algebraic F t) :
    restrict (pullBase θ t) = BaseSubstitution.body θ (restrict t) := by
  rw [← algebraic_extend_restrict F ht, pullBase_extend, restrict_extend, restrict_extend]

noncomputable def baseChange (F : PositiveFamily N P)
    (t : { t : Section P.A // Algebraic F t }) :
    { t : Section ((BaseSubstitution.motive θ Θ).obj P).A //
      Algebraic (BaseSubstitution.positiveFamily θ F) t } :=
  ⟨pullBase θ t.val, algebraic_pullBase θ F t.property⟩

theorem restrictEquiv_baseChange (F : PositiveFamily N P)
    (t : { t : Section P.A // Algebraic F t }) :
    restrictEquiv (BaseSubstitution.positiveFamily θ F) (baseChange θ F t) =
      BaseSubstitution.body θ (restrictEquiv F t) :=
  restrict_pullBase θ F t.property

theorem baseChange_reconstruct (F : PositiveFamily N P) (b : Body P) :
    baseChange θ F ((restrictEquiv F).symm b) =
      (restrictEquiv (BaseSubstitution.positiveFamily θ F)).symm (BaseSubstitution.body θ b) :=
  Subtype.ext (pullBase_extend θ F b)

theorem pullBase_identity {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P)
    {t : Section P.A} (ht : Algebraic F t) :
    pullBase (𝟙 D) t ≫ ((BaseSubstitution.motiveIdentity Θ).hom.app P).f =
      pullTail (BaseSubstitution.negativeIdentity N) t := by
  rw [← algebraic_extend_restrict F ht, pullBase_extend]
  exact BaseSubstitution.extend_identity F (restrict t)

theorem pullBase_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (F : PositiveFamily N P) {t : Section P.A} (ht : Algebraic F t) :
    pullBase (θ ≫ ρ) t ≫ ((BaseSubstitution.motiveComposition θ ρ Θ).hom.app P).f =
      pullTail (BaseSubstitution.negativeComposition θ ρ N) (pullBase θ (pullBase ρ t)) := by
  rw [← algebraic_extend_restrict F ht, pullBase_extend, pullBase_extend, pullBase_extend]
  exact BaseSubstitution.extend_composition θ ρ F (restrict t)

end MinervaOrder.FutureEvidence.AlgebraicSection

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pullBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pullBase

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pullBase_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pullBase_extend

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_pullBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_pullBase

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrict_pullBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrict_pullBase

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.baseChange

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrictEquiv_baseChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrictEquiv_baseChange

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.baseChange_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.baseChange_reconstruct

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pullBase_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pullBase_identity

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pullBase_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pullBase_composition
