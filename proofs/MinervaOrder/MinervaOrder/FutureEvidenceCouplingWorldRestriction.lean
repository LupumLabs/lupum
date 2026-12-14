import MinervaOrder.FutureEvidenceWorldElements
import MinervaOrder.FutureEvidenceMotiveCoupling

/-!
# World restriction of resolved couplings

Unique future lifts reconstruct the full input profile and its selected
trajectory. Coupling therefore commutes with restriction, with the original
index and payload retained by the comparison.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex

open CategoryTheory FunctorToTypesSlice WorldLift

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

theorem total_world {A : C ⥤ Type u} (B : A.Elements ⥤ Type u) :
    totalFunctor (elements J A ⋙ B) = J ⋙ totalFunctor B := rfl

set_option backward.isDefEq.respectTransparency false in
theorem select_precompose {A : C ⥤ Type u} {B : A.Elements ⥤ Type u}
    (x : (J ⋙ A).Elements) (R : Behavior (totalFunctor B) (J.obj x.1)) :
    selectProfile (B := elements J A ⋙ B) x (R.precompose J) =
      (selectProfile ((elements J A).obj x) R).precompose (elements J A) := by
  apply Behavior.ext_mem
  intro y f p
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem select_hull (lifts : UniqueFutureLift J) (exact : Exact J)
    {A : C ⥤ Type u} {B : A.Elements ⥤ Type u} (x : (J ⋙ A).Elements)
    (R : Behavior (totalFunctor (elements J A ⋙ B)) x.1) :
    hullProfile (elements J A) (elements_exact J lifts A).finite (selectProfile x R) =
      selectProfile ((elements J A).obj x) (hullProfile J exact.finite (B := totalFunctor B) R) := by
  apply (profileBijective_of_uniqueFutureLift _ (elements_uniqueFutureLift J lifts A) B x).injective
  have left := precompose_hullProfile _
    (profileBijective_of_uniqueFutureLift _ (elements_uniqueFutureLift J lifts A))
    (elements_exact J lifts A).finite (selectProfile x R)
  have pre := precompose_hullProfile J (profileBijective_of_uniqueFutureLift J lifts)
    exact.finite (B := totalFunctor B) R
  exact left.trans ((congrArg (selectProfile (B := elements J A ⋙ B) x) pre).symm.trans
    (select_precompose J x (hullProfile J exact.finite (B := totalFunctor B) R)))

set_option backward.isDefEq.respectTransparency false in
theorem resolve_world (exact : Exact J) (G : Algebra C) {B : G.A.Elements ⥤ Type u} {d : D}
    (R : Behavior (totalFunctor (elements J G.A ⋙ B)) d) :
    resolve (restrictObj J exact G) R = resolve G (hullProfile J exact.finite (B := totalFunctor B) R) := by
  change G.a.app _ (hullProfile J exact.finite (R.map (totalProjection (elements J G.A ⋙ B)))) =
    G.a.app _ ((hullProfile J exact.finite (B := totalFunctor B) R).map (totalProjection B))
  rw [← hullProfile_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coupling_world_action (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) (K : Algebra G.A.Elements) {d : D}
    (R : Behavior (totalFunctor (elements J G.A ⋙ K.A)) d) :
    (coupling (restrictObj J exact G)
      (restrictObj (elements J G.A) (elements_exact J lifts G.A) K)).a.app d R =
      (restrictObj J exact (coupling G K)).a.app d R := by
  rw [coupling_action]
  change (⟨resolve (restrictObj J exact G) R, K.a.app _
    (hullProfile (elements J G.A) (elements_exact J lifts G.A).finite
      (selectProfile ⟨d, resolve (restrictObj J exact G) R⟩ R))⟩ : (J ⋙ totalFunctor K.A).obj d) = _
  rw [select_hull J lifts exact, resolve_world J exact G]
  rfl

noncomputable def worldRestrictionIso (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) (K : Algebra G.A.Elements) :
    restrictObj J exact (coupling G K) ≅
      coupling (restrictObj J exact G)
        (restrictObj (elements J G.A) (elements_exact J lifts G.A) K) :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext d R
    exact coupling_world_action J lifts exact G K R)

theorem worldRestrictionIso_projection (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) (K : Algebra G.A.Elements) :
    (worldRestrictionIso J lifts exact G K).hom ≫
      projection (restrictObj J exact G)
        (restrictObj (elements J G.A) (elements_exact J lifts G.A) K) =
      (restriction J exact).map (projection G K) := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem worldRestrictionIso_natural (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) {K L : Algebra G.A.Elements} (m : K ⟶ L) :
    (restriction J exact).map (couplingMap G m) ≫ (worldRestrictionIso J lifts exact G L).hom =
      (worldRestrictionIso J lifts exact G K).hom ≫
        couplingMap (restrictObj J exact G)
          ((restriction (elements J G.A) (elements_exact J lifts G.A)).map m) := by
  apply Monad.Algebra.Hom.ext
  rfl

noncomputable def worldRestrictionSection (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) (K : Algebra G.A.Elements) (s : Algebra.FullSection (projection G K)) :
    Algebra.FullSection (projection (restrictObj J exact G)
      (restrictObj (elements J G.A) (elements_exact J lifts G.A) K)) :=
  ⟨(restriction J exact).map s.val ≫ (worldRestrictionIso J lifts exact G K).hom, by
    apply Monad.Algebra.Hom.ext
    ext d a
    exact s.projection_apply (J.obj d) a⟩

theorem worldRestrictionSection_apply (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) (K : Algebra G.A.Elements) (s : Algebra.FullSection (projection G K))
    (d : D) (a : G.A.obj (J.obj d)) :
    (worldRestrictionSection J lifts exact G K s).val.f.app d a = s.val.f.app (J.obj d) a := rfl

theorem worldRestrictionSection_map (lifts : UniqueFutureLift J) (exact : Exact J)
    (G : Algebra C) {K L : Algebra G.A.Elements} (m : K ⟶ L)
    (s : Algebra.FullSection (projection G K)) :
    (worldRestrictionSection J lifts exact G K s).val ≫
      couplingMap (restrictObj J exact G)
        ((restriction (elements J G.A) (elements_exact J lifts G.A)).map m) =
    (worldRestrictionSection J lifts exact G L
      ⟨s.val ≫ couplingMap G m, by rw [Category.assoc, couplingMap_projection, s.property]⟩).val := by
  apply Monad.Algebra.Hom.ext
  rfl

noncomputable def worldRestrictionIdentity (exact : Exact (𝟭 C))
    (G : Algebra C) (K : Algebra G.A.Elements) :
    coupling (restrictObj (𝟭 C) exact G)
      (restrictObj (elements (𝟭 C) G.A) (elements_exact (𝟭 C) uniqueFutureLift_id G.A) K) ≅
      coupling G K :=
  (worldRestrictionIso (𝟭 C) uniqueFutureLift_id exact G K).symm ≪≫
    (restrictionIdentity exact).app (coupling G K)

theorem worldRestrictionSection_identity (exact : Exact (𝟭 C))
    (G : Algebra C) (K : Algebra G.A.Elements) (s : Algebra.FullSection (projection G K)) :
    (worldRestrictionSection (𝟭 C) uniqueFutureLift_id exact G K s).val ≫
      (worldRestrictionIdentity exact G K).hom =
      ((restrictionIdentity exact).app G).hom ≫ s.val := by
  apply Monad.Algebra.Hom.ext
  rfl

variable {E : Type u} [Category.{u} E] (I : E ⥤ D)

/-- Both routes are compared through the specified restriction isomorphisms. -/
noncomputable def worldRestrictionComposition
    (jlifts : UniqueFutureLift J) (ilifts : UniqueFutureLift I)
    (jexact : Exact J) (iexact : Exact I) (G : Algebra C) (K : Algebra G.A.Elements) :
    coupling (restrictObj (I ⋙ J) (jexact.comp J I iexact) G)
      (restrictObj (elements (I ⋙ J) G.A) (elements_exact (I ⋙ J) (jlifts.comp J I ilifts) G.A) K) ≅
    coupling (restrictObj I iexact (restrictObj J jexact G))
      (restrictObj (elements I (restrictObj J jexact G).A)
        (elements_exact I ilifts (restrictObj J jexact G).A)
        (restrictObj (elements J G.A) (elements_exact J jlifts G.A) K)) :=
  (worldRestrictionIso (I ⋙ J) (jlifts.comp J I ilifts) (jexact.comp J I iexact) G K).symm ≪≫
    (restrictionComposition J I jexact iexact).app (coupling G K) ≪≫
    (restriction I iexact).mapIso (worldRestrictionIso J jlifts jexact G K) ≪≫
    worldRestrictionIso I ilifts iexact (restrictObj J jexact G)
      (restrictObj (elements J G.A) (elements_exact J jlifts G.A) K)

theorem worldRestrictionComposition_projection
    (jlifts : UniqueFutureLift J) (ilifts : UniqueFutureLift I)
    (jexact : Exact J) (iexact : Exact I) (G : Algebra C) (K : Algebra G.A.Elements) :
    (worldRestrictionComposition J I jlifts ilifts jexact iexact G K).hom ≫
      projection (restrictObj I iexact (restrictObj J jexact G))
        (restrictObj (elements I (restrictObj J jexact G).A)
          (elements_exact I ilifts (restrictObj J jexact G).A)
          (restrictObj (elements J G.A) (elements_exact J jlifts G.A) K)) =
    projection (restrictObj (I ⋙ J) (jexact.comp J I iexact) G)
        (restrictObj (elements (I ⋙ J) G.A) (elements_exact (I ⋙ J) (jlifts.comp J I ilifts) G.A) K) ≫
      ((restrictionComposition J I jexact iexact).app G).hom := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem worldRestrictionSection_comp
    (jlifts : UniqueFutureLift J) (ilifts : UniqueFutureLift I)
    (jexact : Exact J) (iexact : Exact I) (G : Algebra C) (K : Algebra G.A.Elements)
    (s : Algebra.FullSection (projection G K)) :
    (worldRestrictionSection (I ⋙ J) (jlifts.comp J I ilifts) (jexact.comp J I iexact) G K s).val ≫
      (worldRestrictionComposition J I jlifts ilifts jexact iexact G K).hom =
    ((restrictionComposition J I jexact iexact).app G).hom ≫
      (worldRestrictionSection I ilifts iexact (restrictObj J jexact G)
        (restrictObj (elements J G.A) (elements_exact J jlifts G.A) K)
        (worldRestrictionSection J jlifts jexact G K s)).val := by
  apply Monad.Algebra.Hom.ext
  rfl

end MinervaOrder.FutureEvidence.ResolvedIndex

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.total_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.total_world

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.select_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.select_precompose

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.select_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.select_hull

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.resolve_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.resolve_world

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.coupling_world_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.coupling_world_action

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIso

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIso_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIso_projection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIso_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIso_natural

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_apply

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_map

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionIdentity

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_identity

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionComposition

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionComposition_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionComposition_projection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.worldRestrictionSection_comp
