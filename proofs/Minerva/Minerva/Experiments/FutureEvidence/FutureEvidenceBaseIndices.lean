import MinervaOrder.FutureEvidenceBaseTail
import MinervaOrder.FutureEvidenceBaseProgram

/-!
# Canonical index equalities for ordinary base substitution

Only comparisons induced by equality identify chosen transport data.
-/

open CategoryTheory

namespace MinervaOrder.FutureEvidence.BaseSubstitution

universe u v

private theorem algebra_eq_of_cast {C : Type u} [Category.{v} C] {T : Monad C}
    {X Y : Monad.Algebra T} (same : X.A = Y.A) (h : X ⟶ Y)
    (carrier : h.f = eqToHom same) : X = Y := by
  rcases X with ⟨A, a, ua, ma⟩
  rcases Y with ⟨B, b, ub, mb⟩
  cases same
  have action : b = a := by simpa [carrier] using h.h
  cases action
  rfl

open MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement

private theorem negative_heq_of_cast {C : Type u} [Category.{u} C]
    {A : C ⥤ Type u} {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ}
    (same : Θ = Ψ) (h : NegativeMap N M)
    (carrier : h.map = eqToHom same) : N ≍ M := by
  cases same
  have restriction : M.restriction = N.restriction := by
    simpa [carrier, RestrictedEvidence.reindex] using h.preserves
  cases N
  cases M
  cases restriction
  rfl

private theorem positive_heq_of_cast {C : Type u} [Category.{u} C]
    {A : C ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q}
    (same : P.A = Q.A) (h : PositiveMap F G)
    (carrier : h.map.f = eqToHom same) : F ≍ G := by
  have motives := algebra_eq_of_cast same h.map carrier
  cases motives
  have identity : h.map = 𝟙 P := by
    apply Monad.Algebra.Hom.ext
    simpa using carrier
  have transport : G.transport = F.transport := by
    simpa [identity] using h.preserves
  cases F
  cases G
  cases transport
  rfl

private theorem motive_cast_heq {C : Type u} [Category.{u} C]
    {A : C ⥤ Type u} {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (same : Θ = Ψ) (map : Θ ⟶ Ψ) (carrier : map = eqToHom same)
    (P : Algebra (totalFunctor Ψ).Elements) :
    (Algebra.reindex (totalNatTrans map)).obj P ≍ P := by
  cases same
  rw [carrier]
  exact heq_of_eq (algebra_eq_of_cast rfl (Algebra.reindexIdentity.hom.app P) rfl)

private theorem positive_cast_heq {C : Type u} [Category.{u} C]
    {A : C ⥤ Type u} {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ}
    (same : Θ = Ψ) (h : NegativeMap N M) (carrier : h.map = eqToHom same)
    {P : Algebra (totalFunctor Ψ).Elements} (F : PositiveFamily M P) :
    h.positiveFamily F ≍ F := by
  have negative := negative_heq_of_cast same h carrier
  cases same
  have sameNegative := eq_of_heq negative
  cases sameNegative
  have identity : h = NegativeMap.id N := by
    cases h
    cases carrier
    rfl
  rw [identity]
  exact positive_heq_of_cast rfl (NegativeMap.positiveIdentity F) rfl

variable {C : Type u} [Category.{u} C]
  {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)

theorem motive_tail_eq (P : Algebra (totalFunctor Ψ).Elements) :
    (motive θ Θ).obj ((Algebra.reindex (totalNatTrans h.map)).obj P) =
      (Algebra.reindex (totalNatTrans (negativeMap θ h).map)).obj
        ((motive θ Ψ).obj P) :=
  algebra_eq_of_cast rfl ((motiveTail θ h).hom.app P)
    (motiveTail_hom θ h P)

theorem positive_tail_heq {P : Algebra (totalFunctor Ψ).Elements}
    (F : PositiveFamily M P) :
    positiveFamily θ (h.positiveFamily F) ≍
      (negativeMap θ h).positiveFamily
        (positiveFamily θ F) :=
  positive_heq_of_cast rfl (positiveTail θ h F)
    (motiveTail_hom θ h P)

theorem negative_program_heq {B : E.Elements ⥤ Type u}
    (g : A ⟶ FutureEvidence.diagram B)
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} (K : NegativeTail Ξ) :
    negativeTail θ (KleisliRefinement.negativeTail g K) ≍
      KleisliRefinement.negativeTail (program θ g)
        (negativeTail θ K) :=
  negative_heq_of_cast
    (congrArg (fun J => J ⋙ Ξ) (native_program θ g))
    (negativeProgram θ g K) rfl

theorem motive_program_heq {B : E.Elements ⥤ Type u}
    (g : A ⟶ FutureEvidence.diagram B)
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    (P : Algebra (totalFunctor Ξ).Elements) :
    (motive θ (reindex (Safety.kleisli g) Ξ)).obj
        ((Algebra.reindex (KleisliRefinement.lift g Ξ)).obj P) ≍
      (Algebra.reindex (KleisliRefinement.lift (program θ g) (native θ B ⋙ Ξ))).obj
        ((motive θ Ξ).obj P) := by
  have aligned := algebra_eq_of_cast _ ((motiveProgram θ g Ξ).hom.app P)
    (motiveProgram_hom θ g Ξ P)
  exact (heq_of_eq aligned).trans (motive_cast_heq
    (congrArg (fun J => J ⋙ Ξ) (native_program θ g)) (tailProgram θ g Ξ).hom rfl _)

theorem positive_program_heq {B : E.Elements ⥤ Type u}
    (g : A ⟶ FutureEvidence.diagram B)
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} {K : NegativeTail Ξ}
    {P : Algebra (totalFunctor Ξ).Elements} (F : PositiveFamily K P) :
    positiveFamily θ (KleisliRefinement.positiveFamily g F) ≍
      KleisliRefinement.positiveFamily (program θ g) (positiveFamily θ F) := by
  have aligned := positive_heq_of_cast _ (positiveProgram θ g F)
    (motiveProgram_hom θ g Ξ P)
  exact aligned.trans (positive_cast_heq
    (congrArg (fun J => J ⋙ Ξ) (native_program θ g)) (negativeProgram θ g K) rfl _)

private theorem section_comp_cast_heq {K : Type u} [Category.{u} K]
    {X Y : K ⥤ Type u} (same : X = Y) (h : X ⟶ Y) (carrier : h = eqToHom same)
    (t : Section X) : t ≫ h ≍ t := by
  cases same
  rw [carrier]
  exact heq_of_eq (Category.comp_id t)

private theorem pullTail_cast_heq {K : Type u} [Category.{u} K]
    {B : K ⥤ Type u} {Θ Ψ : (FutureEvidence.diagram B).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ}
    (same : Θ = Ψ) (h : NegativeMap N M) (carrier : h.map = eqToHom same)
    {P : Algebra (totalFunctor Ψ).Elements} (t : Section P.A) :
    AlgebraicSection.pullTail h t ≍ t := by
  cases same
  unfold AlgebraicSection.pullTail
  rw [carrier]
  rfl

theorem pullBase_program_heq {B : E.Elements ⥤ Type u}
    (g : A ⟶ FutureEvidence.diagram B)
    {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u} (K : NegativeTail Ξ)
    {P : Algebra (totalFunctor Ξ).Elements} (t : Section P.A) :
    AlgebraicSection.pullBase θ (NestedExtension.pulledSection g t) ≍
      NestedExtension.pulledSection (program θ g) (AlgebraicSection.pullBase θ t) :=
  (section_comp_cast_heq _ _ (motiveProgram_hom θ g Ξ P) _).symm.trans
    ((heq_of_eq (pullBase_program θ g K t)).trans (pullTail_cast_heq
      (congrArg (fun J => J ⋙ Ξ) (native_program θ g)) (negativeProgram θ g K) rfl _))

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motive_tail_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motive_tail_eq

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positive_tail_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positive_tail_heq

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negative_program_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negative_program_heq

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motive_program_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motive_program_heq

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positive_program_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positive_program_heq

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_program_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pullBase_program_heq
