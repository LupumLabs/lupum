import MinervaOrder.FutureEvidenceDependentFamily
import MinervaOrder.FunctorToTypesComprehension

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {P Q D E : C ⥤ Type u}
  (p : P ⟶ E) (q : Q ⟶ D) (θ : D ⟶ E) (τ : Q ⟶ P) (h : q ≫ θ = τ ≫ p)

noncomputable def reindexSquareIso :
    reindex θ ⋙ reindex q ≅ reindex p ⋙ reindex τ :=
  (reindexComposition q θ).symm ≪≫ eqToIso (congrArg reindex h) ≪≫ reindexComposition τ p

/-- The canonical mate exists for every commuting square; invertibility needs a separate proof. -/
noncomputable def beckChevalley :
    dependentProduct p ⋙ reindex θ ⟶ reindex τ ⋙ dependentProduct q :=
  (mateEquiv (dependentProductAdjunction p) (dependentProductAdjunction q)
    (TwoSquare.mk _ _ _ _ (reindexSquareIso p q θ τ h).hom)).natTrans

theorem beckChevalley_counit (X : Algebra P.Elements) :
    (reindex q).map ((beckChevalley p q θ τ h).app X) ≫
        (dependentProductAdjunction q).counit.app ((reindex τ).obj X) =
      (reindexSquareIso p q θ τ h).hom.app ((dependentProduct p).obj X) ≫
        (reindex τ).map ((dependentProductAdjunction p).counit.app X) :=
  mateEquiv_counit (dependentProductAdjunction p) (dependentProductAdjunction q)
    (TwoSquare.mk _ _ _ _ (reindexSquareIso p q θ τ h).hom) X

theorem beckChevalley_unit (Y : Algebra E.Elements) :
    (reindex θ).map ((dependentProductAdjunction p).unit.app Y) ≫
        (beckChevalley p q θ τ h).app ((reindex p).obj Y) =
      (dependentProductAdjunction q).unit.app ((reindex θ).obj Y) ≫
        (dependentProduct q).map ((reindexSquareIso p q θ τ h).hom.app Y) :=
  unit_mateEquiv (dependentProductAdjunction p) (dependentProductAdjunction q)
    (TwoSquare.mk _ _ _ _ (reindexSquareIso p q θ τ h).hom) Y

variable {p q θ τ}

noncomputable def valuePullbackFamilyEquiv (s : IsPullback q τ θ p)
    (B : P.Elements ⥤ Type u) (c : D.Elements) :
    ((valueDependentProduct p).obj B).obj ((CategoryOfElements.map θ).obj c) ≃
      FutureFamily (CategoryOfElements.map q) (CategoryOfElements.map τ ⋙ B) c :=
  (Types.isLimitEquivSections
    (((CategoryOfElements.map p).isPointwiseRightKanExtensionRanCounit B
      ((CategoryOfElements.map θ).obj c)).whiskerEquivalence
        (FunctorToTypesFuturePullback.indexEquivalence s c))).trans
    (FutureFamily.sectionsEquiv (CategoryOfElements.map q) (CategoryOfElements.map τ ⋙ B) c).symm

noncomputable def valuePullbackEquiv (s : IsPullback q τ θ p)
    (B : P.Elements ⥤ Type u) (c : D.Elements) :
    ((valueDependentProduct p).obj B).obj ((CategoryOfElements.map θ).obj c) ≃
      ((valueDependentProduct q).obj (CategoryOfElements.map τ ⋙ B)).obj c :=
  (valuePullbackFamilyEquiv s B c).trans
    (dependentFamilyEquiv q (CategoryOfElements.map τ ⋙ B) c).symm

theorem valuePullbackEquiv_family (s : IsPullback q τ θ p)
    (B : P.Elements ⥤ Type u) (c : D.Elements)
    (b : ((valueDependentProduct p).obj B).obj ((CategoryOfElements.map θ).obj c))
    {d : Q.Elements} (f : c ⟶ (CategoryOfElements.map q).obj d) :
    (dependentFamilyEquiv q (CategoryOfElements.map τ ⋙ B) c (valuePullbackEquiv s B c b)).app f =
      (dependentFamilyEquiv p B ((CategoryOfElements.map θ).obj c) b).app
        (FunctorToTypesFuturePullback.mapArrow s.w f) := by
  change (dependentFamilyEquiv q _ c ((dependentFamilyEquiv q _ c).symm
    (valuePullbackFamilyEquiv s B c b))).app f = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem reindex_eqToHom_apply {f g : Q ⟶ E} (same : f = g)
    (X : Algebra E.Elements) (x : Q.Elements)
    (v : X.A.obj ((CategoryOfElements.map f).obj x)) :
    ((eqToHom (congrArg reindex same)).app X).f.app x v =
      X.A.map (CategoryOfElements.homMk _ _ (𝟙 x.1) (by
        change E.map (𝟙 x.1) (f.app x.1 x.2) = g.app x.1 x.2
        rw [E.map_id]
        exact congrArg (fun k => k.app x.1 x.2) same)) v := by
  subst g
  change v = X.A.map (𝟙 _) v
  simp

theorem valuePullback_ext (s : IsPullback q τ θ p) (B : P.Elements ⥤ Type u)
    (c : D.Elements)
    {a b : ((valueDependentProduct p).obj B).obj ((CategoryOfElements.map θ).obj c)}
    (values : ∀ (d : Q.Elements) (f : c ⟶ (CategoryOfElements.map q).obj d),
      (dependentFamilyEquiv p B _ a).app (FunctorToTypesFuturePullback.mapArrow s.w f) =
        (dependentFamilyEquiv p B _ b).app (FunctorToTypesFuturePullback.mapArrow s.w f)) : a = b := by
  apply (valuePullbackEquiv s B c).injective
  apply (dependentFamilyEquiv q _ c).injective
  apply FutureFamily.ext
  intro d f
  rw [valuePullbackEquiv_family, valuePullbackEquiv_family]
  exact values d f

theorem reindexSquareIso_apply (X : Algebra E.Elements) (x : Q.Elements)
    (v : X.A.obj ((CategoryOfElements.map θ).obj ((CategoryOfElements.map q).obj x))) :
    ((reindexSquareIso p q θ τ h).hom.app X).f.app x v =
      X.A.map (FunctorToTypesFuturePullback.mapArrow h (𝟙 _)) v := by
  change ((eqToHom (congrArg reindex h)).app X).f.app x v = _
  rw [reindex_eqToHom_apply h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem beckChevalley_evaluation (X : Algebra P.Elements) (x : Q.Elements)
    (v : ((valueDependentProduct p).obj X.A).obj
      ((CategoryOfElements.map θ).obj ((CategoryOfElements.map q).obj x))) :
    (dependentProductEvaluation q ((reindex τ).obj X).A).app x
        (((beckChevalley p q θ τ h).app X).f.app ((CategoryOfElements.map q).obj x) v) =
      (dependentFamilyEquiv p X.A _ v).app
        (FunctorToTypesFuturePullback.mapArrow h (𝟙 _)) := by
  have beta := congrArg (fun k => k.f.app x v) (beckChevalley_counit p q θ τ h X)
  simp only [Monad.Algebra.comp_f, NatTrans.comp_app, types_comp_apply,
    dependentProductAdjunction_counit] at beta
  rw [dependentFamilyEquiv_apply]
  exact beta.trans (congrArg ((dependentProductEvaluation p X.A).app
    ((CategoryOfElements.map τ).obj x))
      (reindexSquareIso_apply h ((dependentProduct p).obj X) x v))

theorem beckChevalley_family (X : Algebra P.Elements) (c : D.Elements)
    (b : ((valueDependentProduct p).obj X.A).obj ((CategoryOfElements.map θ).obj c))
    {d : Q.Elements} (f : c ⟶ (CategoryOfElements.map q).obj d) :
    (dependentFamilyEquiv q ((reindex τ).obj X).A c
      (((beckChevalley p q θ τ h).app X).f.app c b)).app f =
      (dependentFamilyEquiv p X.A ((CategoryOfElements.map θ).obj c) b).app
        (FunctorToTypesFuturePullback.mapArrow h f) := by
  rw [dependentFamilyEquiv_apply]
  have natural := ((beckChevalley p q θ τ h).app X).f.naturality_apply f b
  have evaluated := congrArg (fun v =>
    (dependentProductEvaluation q ((reindex τ).obj X).A).app d v) natural
  refine evaluated.symm.trans ((beckChevalley_evaluation h X d _).trans ?_)
  change (dependentFamilyEquiv p X.A _
    (((valueDependentProduct p).obj X.A).map ((CategoryOfElements.map θ).map f) b)).app _ = _
  rw [dependentFamilyEquiv_restrict]
  apply congrArg (fun k => (dependentFamilyEquiv p X.A
    ((CategoryOfElements.map θ).obj c) b).app k)
  apply Subtype.ext
  exact Category.comp_id _

theorem beckChevalley_apply (s : IsPullback q τ θ p) (X : Algebra P.Elements)
    (c : D.Elements)
    (b : ((valueDependentProduct p).obj X.A).obj ((CategoryOfElements.map θ).obj c)) :
    ((beckChevalley p q θ τ s.w).app X).f.app c b = valuePullbackEquiv s X.A c b := by
  apply (dependentFamilyEquiv q _ c).injective
  apply FutureFamily.ext
  intro d f
  rw [beckChevalley_family]
  exact (valuePullbackEquiv_family s X.A c b f).symm

noncomputable def beckChevalleyIso (s : IsPullback q τ θ p) :
    dependentProduct p ⋙ reindex θ ≅ reindex τ ⋙ dependentProduct q :=
  NatIso.ofComponents (fun X => by
    haveI : ∀ c, IsIso (((beckChevalley p q θ τ s.w).app X).f.app c) := fun c => by
      apply (CategoryTheory.isIso_iff_bijective _).mpr
      have same : (((beckChevalley p q θ τ s.w).app X).f.app c : _ → _) =
          valuePullbackEquiv s X.A c := funext (beckChevalley_apply s X c)
      rw [same]
      exact (valuePullbackEquiv s X.A c).bijective
    haveI : IsIso (((beckChevalley p q θ τ s.w).app X).f) := NatIso.isIso_of_isIso_app _
    haveI : IsIso ((beckChevalley p q θ τ s.w).app X) :=
      Monad.algebra_iso_of_iso monad ((beckChevalley p q θ τ s.w).app X)
    exact asIso ((beckChevalley p q θ τ s.w).app X))
    (by intro X Y f; exact (beckChevalley p q θ τ s.w).naturality f)

theorem beckChevalleyIso_hom (s : IsPullback q τ θ p) :
    (beckChevalleyIso s).hom = beckChevalley p q θ τ s.w := rfl

theorem beckChevalleyIso_inv_family (s : IsPullback q τ θ p) (X : Algebra P.Elements)
    (c : D.Elements) (b : ((valueDependentProduct q).obj ((reindex τ).obj X).A).obj c)
    {d : Q.Elements} (f : c ⟶ (CategoryOfElements.map q).obj d) :
    (dependentFamilyEquiv p X.A ((CategoryOfElements.map θ).obj c)
      (((beckChevalleyIso s).inv.app X).f.app c b)).app
        (FunctorToTypesFuturePullback.mapArrow s.w f) =
      (dependentFamilyEquiv q ((reindex τ).obj X).A c b).app f := by
  have round := congrArg (fun k => k.f.app c b) ((beckChevalleyIso s).app X).inv_hom_id
  exact (beckChevalley_family s.w X c _ f).symm.trans
    (congrArg (fun v => (dependentFamilyEquiv q ((reindex τ).obj X).A c v).app f) round)

theorem comprehension_isPullback (θ : D ⟶ E) (A : E.Elements ⥤ Type u) :
    IsPullback (totalProjection (RestrictedEvidence.reindex θ A))
      (RestrictedEvidence.extensionMap θ A) θ (totalProjection A) :=
  FunctorToTypesComprehension.comprehension_isPullback A θ

noncomputable def comprehensionBeckChevalley (θ : D ⟶ E) (A : E.Elements ⥤ Type u) :
    dependentProduct (totalProjection A) ⋙ reindex θ ⟶
      reindex (RestrictedEvidence.extensionMap θ A) ⋙
        dependentProduct (totalProjection (RestrictedEvidence.reindex θ A)) :=
  beckChevalley (totalProjection A) (totalProjection (RestrictedEvidence.reindex θ A))
    θ (RestrictedEvidence.extensionMap θ A) rfl

theorem comprehensionBeckChevalley_evaluation (θ : D ⟶ E) (A : E.Elements ⥤ Type u)
    (X : Algebra (totalFunctor A).Elements)
    (d : (totalFunctor (RestrictedEvidence.reindex θ A)).Elements)
    (b : ((valueDependentProduct (totalProjection A)).obj X.A).obj
      ((CategoryOfElements.map (totalProjection A)).obj
        ((CategoryOfElements.map (RestrictedEvidence.extensionMap θ A)).obj d))) :
    (dependentProductEvaluation (totalProjection (RestrictedEvidence.reindex θ A))
        ((reindex (RestrictedEvidence.extensionMap θ A)).obj X).A).app d
      (((comprehensionBeckChevalley θ A).app X).f.app
        ((CategoryOfElements.map (totalProjection (RestrictedEvidence.reindex θ A))).obj d) b) =
      (dependentProductEvaluation (totalProjection A) X.A).app
        ((CategoryOfElements.map (RestrictedEvidence.extensionMap θ A)).obj d) b := by
  have beta := congrArg (fun k => k.f)
    (beckChevalley_counit (totalProjection A) (totalProjection (RestrictedEvidence.reindex θ A))
      θ (RestrictedEvidence.extensionMap θ A) rfl X)
  change Functor.whiskerLeft (CategoryOfElements.map (totalProjection (RestrictedEvidence.reindex θ A)))
      (((comprehensionBeckChevalley θ A).app X).f) ≫
        ((dependentProductAdjunction (totalProjection (RestrictedEvidence.reindex θ A))).counit.app
          ((reindex (RestrictedEvidence.extensionMap θ A)).obj X)).f =
    Functor.whiskerLeft (CategoryOfElements.map (RestrictedEvidence.extensionMap θ A))
      (((dependentProductAdjunction (totalProjection A)).counit.app X).f) at beta
  rw [dependentProductAdjunction_counit, dependentProductAdjunction_counit] at beta
  exact congrArg (fun α => α.app d b) beta

theorem comprehensionBeckChevalley_family (θ : D ⟶ E) (A : E.Elements ⥤ Type u)
    (X : Algebra (totalFunctor A).Elements) (c : D.Elements)
    (b : ((valueDependentProduct (totalProjection A)).obj X.A).obj ((CategoryOfElements.map θ).obj c))
    {d : (totalFunctor (RestrictedEvidence.reindex θ A)).Elements}
    (f : c ⟶ (CategoryOfElements.map (totalProjection (RestrictedEvidence.reindex θ A))).obj d) :
    (dependentFamilyEquiv (totalProjection (RestrictedEvidence.reindex θ A))
      ((reindex (RestrictedEvidence.extensionMap θ A)).obj X).A c
        (((comprehensionBeckChevalley θ A).app X).f.app c b)).app f =
      (dependentFamilyEquiv (totalProjection A) X.A ((CategoryOfElements.map θ).obj c) b).app
        (FunctorToTypesFuturePullback.mapArrow (comprehension_isPullback θ A).w f) :=
  beckChevalley_family (p := totalProjection A)
    (q := totalProjection (RestrictedEvidence.reindex θ A))
    (θ := θ) (τ := RestrictedEvidence.extensionMap θ A) rfl X c b f

theorem comprehensionBeckChevalley_apply (θ : D ⟶ E) (A : E.Elements ⥤ Type u)
    (X : Algebra (totalFunctor A).Elements) (c : D.Elements)
    (b : ((valueDependentProduct (totalProjection A)).obj X.A).obj ((CategoryOfElements.map θ).obj c)) :
    ((comprehensionBeckChevalley θ A).app X).f.app c b =
      valuePullbackEquiv (comprehension_isPullback θ A) X.A c b :=
  beckChevalley_apply (comprehension_isPullback θ A) X c b

noncomputable def comprehensionBeckChevalleyIso (θ : D ⟶ E) (A : E.Elements ⥤ Type u) :
    dependentProduct (totalProjection A) ⋙ reindex θ ≅
      reindex (RestrictedEvidence.extensionMap θ A) ⋙
        dependentProduct (totalProjection (RestrictedEvidence.reindex θ A)) :=
  beckChevalleyIso (comprehension_isPullback θ A)

theorem comprehensionBeckChevalleyIso_hom (θ : D ⟶ E) (A : E.Elements ⥤ Type u) :
    (comprehensionBeckChevalleyIso θ A).hom = comprehensionBeckChevalley θ A := rfl

theorem comprehensionBeckChevalleyIso_inv_apply (θ : D ⟶ E) (A : E.Elements ⥤ Type u)
    (X : Algebra (totalFunctor A).Elements) (c : D.Elements)
    (b : ((valueDependentProduct (totalProjection (RestrictedEvidence.reindex θ A))).obj
      ((reindex (RestrictedEvidence.extensionMap θ A)).obj X).A).obj c) :
    ((comprehensionBeckChevalleyIso θ A).inv.app X).f.app c b =
      (valuePullbackEquiv (comprehension_isPullback θ A) X.A c).symm b := by
  apply (valuePullbackEquiv (comprehension_isPullback θ A) X.A c).injective
  rw [Equiv.apply_symm_apply]
  exact (comprehensionBeckChevalley_apply θ A X c
    (((comprehensionBeckChevalleyIso θ A).inv.app X).f.app c b)).symm.trans
      (congrArg (fun k => k.f.app c b) ((comprehensionBeckChevalleyIso θ A).app X).inv_hom_id)

theorem comprehensionBeckChevalley_identity (A : E.Elements ⥤ Type u)
    (X : Algebra (totalFunctor A).Elements) :
    (comprehensionBeckChevalley (𝟙 E) A).app X =
      reindexIdentity.hom.app ((dependentProduct (totalProjection A)).obj X) ≫
        (dependentProduct (totalProjection A)).map (reindexIdentity.inv.app X) := by
  apply Monad.Algebra.Hom.ext
  ext c b
  change ((valueDependentProduct (totalProjection A)).obj X.A).obj c at b
  change ((comprehensionBeckChevalley (𝟙 E) A).app X).f.app c b =
    ((valueDependentProduct (totalProjection A)).map (𝟙 X.A)).app c b
  rw [(valueDependentProduct (totalProjection A)).map_id X.A]
  apply (dependentFamilyEquiv (totalProjection A) X.A c).injective
  apply FutureFamily.ext
  intro d f
  exact comprehensionBeckChevalley_family (𝟙 E) A X c b f

theorem comprehensionBeckChevalley_composition {F : C ⥤ Type u}
    (θ : D ⟶ E) (ρ : E ⟶ F) (A : F.Elements ⥤ Type u)
    (X : Algebra (totalFunctor A).Elements) :
    (comprehensionBeckChevalley (θ ≫ ρ) A).app X =
      (reindexComposition θ ρ).hom.app ((dependentProduct (totalProjection A)).obj X) ≫
        (reindex θ).map ((comprehensionBeckChevalley ρ A).app X) ≫
        (comprehensionBeckChevalley θ (RestrictedEvidence.reindex ρ A)).app
          ((reindex (RestrictedEvidence.extensionMap ρ A)).obj X) ≫
        (dependentProduct (totalProjection (RestrictedEvidence.reindex (θ ≫ ρ) A))).map
          ((reindexComposition (RestrictedEvidence.extensionMap θ (RestrictedEvidence.reindex ρ A))
            (RestrictedEvidence.extensionMap ρ A)).inv.app X) := by
  apply Monad.Algebra.Hom.ext
  ext c b
  change ((valueDependentProduct (totalProjection A)).obj X.A).obj
    ((CategoryOfElements.map (θ ≫ ρ)).obj c) at b
  let y := ((comprehensionBeckChevalley ρ A).app X).f.app ((CategoryOfElements.map θ).obj c) b
  let z := ((comprehensionBeckChevalley θ (RestrictedEvidence.reindex ρ A)).app
    ((reindex (RestrictedEvidence.extensionMap ρ A)).obj X)).f.app c y
  change ((comprehensionBeckChevalley (θ ≫ ρ) A).app X).f.app c b =
    ((valueDependentProduct (totalProjection (RestrictedEvidence.reindex (θ ≫ ρ) A))).map
      (𝟙 (CategoryOfElements.map (RestrictedEvidence.extensionMap (θ ≫ ρ) A) ⋙ X.A))).app c z
  rw [(valueDependentProduct (totalProjection (RestrictedEvidence.reindex (θ ≫ ρ) A))).map_id]
  apply (dependentFamilyEquiv (totalProjection (RestrictedEvidence.reindex (θ ≫ ρ) A))
    (CategoryOfElements.map (RestrictedEvidence.extensionMap (θ ≫ ρ) A) ⋙ X.A) c).injective
  apply FutureFamily.ext
  intro d f
  change (dependentFamilyEquiv _ _ c (((comprehensionBeckChevalley (θ ≫ ρ) A).app X).f.app c b)).app f =
    (dependentFamilyEquiv _ _ c z).app f
  dsimp only [z, y]
  rw [comprehensionBeckChevalley_family, comprehensionBeckChevalley_family,
    comprehensionBeckChevalley_family]
  rfl

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valuePullback_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valuePullback_ext

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindexSquareIso_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindexSquareIso_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalley_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalley_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalley_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalley_family

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalley_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalley_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalleyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalleyIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalleyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalleyIso_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalleyIso_inv_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalleyIso_inv_family

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindexSquareIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindexSquareIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalley

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalley_counit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalley_counit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.beckChevalley_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.beckChevalley_unit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valuePullbackFamilyEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valuePullbackFamilyEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valuePullbackEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valuePullbackEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valuePullbackEquiv_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valuePullbackEquiv_family

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehension_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehension_isPullback

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_family

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalleyIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalleyIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalleyIso_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalleyIso_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalleyIso_inv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalleyIso_inv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_identity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.comprehensionBeckChevalley_composition
