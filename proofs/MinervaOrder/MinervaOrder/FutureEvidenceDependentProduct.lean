import MinervaOrder.FutureEvidenceAlgebra
import MinervaOrder.FunctorToTypesDependentProduct

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice FunctorToTypesDependentProduct

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)

noncomputable def valueDependentProduct : (D.Elements ⥤ Type u) ⥤ (E.Elements ⥤ Type u) :=
  (CategoryOfElements.map θ).ran

noncomputable def valueDependentProductAdjunction : elementsPrecomp θ ⊣ valueDependentProduct θ :=
  (CategoryOfElements.map θ).ranAdjunction (Type u)

theorem valueDependentProduct_to_slices :
    toElements D ⋙ valueDependentProduct θ ⋙ fromElements E = diagramDependentProduct θ := rfl

noncomputable def dependentProductEvaluation (B : D.Elements ⥤ Type u) :
    CategoryOfElements.map θ ⋙ (valueDependentProduct θ).obj B ⟶ B :=
  (valueDependentProductAdjunction θ).counit.app B

private theorem uncurry_eq {B : E.Elements ⥤ Type u} {F : D.Elements ⥤ Type u}
    (f : B ⟶ (valueDependentProduct θ).obj F) :
    ((valueDependentProductAdjunction θ).homEquiv _ _).symm f =
      Functor.whiskerLeft (CategoryOfElements.map θ) f ≫ dependentProductEvaluation θ F :=
  (valueDependentProductAdjunction θ).homEquiv_counit B F f

private def action {K : Type u} [Category.{u} K] (X : Algebra K) : diagram X.A ⟶ X.A := X.a

private theorem map_comp {K : Type u} [Category.{u} K] {A B F : K ⥤ Type u}
    (f : A ⟶ B) (g : B ⟶ F) : map (f ≫ g) = map f ≫ map g := functor.map_comp f g

private theorem comparison_unit (B : E.Elements ⥤ Type u) :
    Functor.whiskerLeft (CategoryOfElements.map θ) (unit B) ≫ (contextIso θ B).hom =
      unit (CategoryOfElements.map θ ⋙ B) := by
  ext c b
  rfl

private theorem comparison_multiplication (B : E.Elements ⥤ Type u) :
    Functor.whiskerLeft (CategoryOfElements.map θ) (multiplication B) ≫ (contextIso θ B).hom =
      (contextIso θ (diagram B)).hom ≫ map (contextIso θ B).hom ≫
        multiplication (CategoryOfElements.map θ ⋙ B) := by
  ext c R
  exact contextIso_multiplication θ c R

private noncomputable def evaluatedAction (X : Algebra D.Elements) :
    CategoryOfElements.map θ ⋙ diagram ((valueDependentProduct θ).obj X.A) ⟶ X.A :=
  (contextIso θ ((valueDependentProduct θ).obj X.A)).hom ≫
    map (dependentProductEvaluation θ X.A) ≫ action X

/-- Transpose evaluation after distributing the future profile through context restriction. -/
noncomputable def dependentProductAction (X : Algebra D.Elements) :
    diagram ((valueDependentProduct θ).obj X.A) ⟶ (valueDependentProduct θ).obj X.A :=
  (valueDependentProductAdjunction θ).homEquiv _ _ (evaluatedAction θ X)

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_action (X : Algebra D.Elements) {B : E.Elements ⥤ Type u}
    (f : B ⟶ (valueDependentProduct θ).obj X.A) :
    ((valueDependentProductAdjunction θ).homEquiv _ _).symm (map f ≫ dependentProductAction θ X) =
      (contextIso θ B).hom ≫
        map (((valueDependentProductAdjunction θ).homEquiv _ _).symm f) ≫ action X := by
  rw [(valueDependentProductAdjunction θ).homEquiv_naturality_left_symm]
  change Functor.whiskerLeft (CategoryOfElements.map θ) (map f) ≫
      ((valueDependentProductAdjunction θ).homEquiv _ _).symm
        ((valueDependentProductAdjunction θ).homEquiv _ _ (evaluatedAction θ X)) = _
  rw [Equiv.symm_apply_apply]
  unfold evaluatedAction
  rw [← Category.assoc, contextIso_natural, Category.assoc]
  rw [uncurry_eq]
  rw [map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem dependentProductAction_unit (X : Algebra D.Elements) :
    unit ((valueDependentProduct θ).obj X.A) ≫ dependentProductAction θ X =
      𝟙 ((valueDependentProduct θ).obj X.A) := by
  apply ((valueDependentProductAdjunction θ).homEquiv _ _).symm.injective
  rw [(valueDependentProductAdjunction θ).homEquiv_naturality_left_symm]
  change Functor.whiskerLeft (CategoryOfElements.map θ) (unit _) ≫
      ((valueDependentProductAdjunction θ).homEquiv _ _).symm
        ((valueDependentProductAdjunction θ).homEquiv _ _ (evaluatedAction θ X)) = _
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_symm_id]
  unfold evaluatedAction
  rw [← Category.assoc, comparison_unit,
    ← reassoc_of% (unit_natural (dependentProductEvaluation θ X.A))]
  rw [show unit X.A ≫ action X = 𝟙 X.A from X.unit, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem dependentProductAction_assoc (X : Algebra D.Elements) :
    multiplication ((valueDependentProduct θ).obj X.A) ≫ dependentProductAction θ X =
      map (dependentProductAction θ X) ≫ dependentProductAction θ X := by
  apply ((valueDependentProductAdjunction θ).homEquiv _ _).symm.injective
  rw [(valueDependentProductAdjunction θ).homEquiv_naturality_left_symm, uncurry_action]
  change Functor.whiskerLeft (CategoryOfElements.map θ) (multiplication _) ≫
      ((valueDependentProductAdjunction θ).homEquiv _ _).symm
        ((valueDependentProductAdjunction θ).homEquiv _ _ (evaluatedAction θ X)) =
    (contextIso θ _).hom ≫ map (((valueDependentProductAdjunction θ).homEquiv _ _).symm
      ((valueDependentProductAdjunction θ).homEquiv _ _ (evaluatedAction θ X))) ≫ action X
  rw [Equiv.symm_apply_apply]
  unfold evaluatedAction
  rw [← Category.assoc, comparison_multiplication]
  simp only [Category.assoc]
  rw [← reassoc_of% (multiplication_natural (dependentProductEvaluation θ X.A))]
  rw [show multiplication X.A ≫ action X = map (action X) ≫ action X from X.assoc]
  simp only [map_comp, Category.assoc]

noncomputable def dependentProductObj (X : Algebra D.Elements) : Algebra E.Elements where
  A := (valueDependentProduct θ).obj X.A
  a := dependentProductAction θ X
  unit := dependentProductAction_unit θ X
  assoc := dependentProductAction_assoc θ X

set_option backward.isDefEq.respectTransparency false in
theorem dependentProduct_hom_iff (X : Algebra D.Elements) (Y : Algebra E.Elements)
    (f : Y.A ⟶ (valueDependentProduct θ).obj X.A) :
    map f ≫ (dependentProductObj θ X).a = Y.a ≫ f ↔
      map (((valueDependentProductAdjunction θ).homEquiv _ _).symm f) ≫ X.a =
        ((reindex θ).obj Y).a ≫ ((valueDependentProductAdjunction θ).homEquiv _ _).symm f := by
  let g : CategoryOfElements.map θ ⋙ Y.A ⟶ X.A :=
    ((valueDependentProductAdjunction θ).homEquiv _ _).symm f
  constructor
  · intro h
    have uncurried := congrArg ((valueDependentProductAdjunction θ).homEquiv _ _).symm h
    change ((valueDependentProductAdjunction θ).homEquiv _ _).symm
        (map f ≫ dependentProductAction θ X) =
      ((valueDependentProductAdjunction θ).homEquiv _ _).symm (Y.a ≫ f) at uncurried
    rw [uncurry_action, (valueDependentProductAdjunction θ).homEquiv_naturality_left_symm] at uncurried
    have square : (contextIso θ Y.A).hom ≫ map g ≫ action X =
        Functor.whiskerLeft (CategoryOfElements.map θ) (action Y) ≫ g := uncurried
    have inverted := congrArg (fun k => (contextIso θ Y.A).inv ≫ k) square
    change map g ≫ action X = (contextIso θ Y.A).inv ≫
      Functor.whiskerLeft (CategoryOfElements.map θ) (action Y) ≫ g
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using inverted
  · intro h
    have square : map g ≫ action X = (contextIso θ Y.A).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (action Y) ≫ g := h
    apply ((valueDependentProductAdjunction θ).homEquiv _ _).symm.injective
    change ((valueDependentProductAdjunction θ).homEquiv _ _).symm
        (map f ≫ dependentProductAction θ X) =
      ((valueDependentProductAdjunction θ).homEquiv _ _).symm (Y.a ≫ f)
    rw [uncurry_action, (valueDependentProductAdjunction θ).homEquiv_naturality_left_symm]
    change (contextIso θ Y.A).hom ≫ map g ≫ action X =
      Functor.whiskerLeft (CategoryOfElements.map θ) (action Y) ≫ g
    rw [square]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem dependentProductAction_natural {X Y : Algebra D.Elements} (f : X ⟶ Y) :
    map ((valueDependentProduct θ).map f.f) ≫ dependentProductAction θ Y =
      dependentProductAction θ X ≫ (valueDependentProduct θ).map f.f := by
  apply ((valueDependentProductAdjunction θ).homEquiv _ _).symm.injective
  rw [uncurry_action, (valueDependentProductAdjunction θ).homEquiv_naturality_right_symm]
  change (contextIso θ _).hom ≫
      map (((valueDependentProductAdjunction θ).homEquiv _ _).symm ((valueDependentProduct θ).map f.f)) ≫
        action Y =
    ((valueDependentProductAdjunction θ).homEquiv _ _).symm
      ((valueDependentProductAdjunction θ).homEquiv _ _ (evaluatedAction θ X)) ≫ f.f
  rw [Equiv.symm_apply_apply, uncurry_eq]
  have natural : Functor.whiskerLeft (CategoryOfElements.map θ) ((valueDependentProduct θ).map f.f) ≫
      dependentProductEvaluation θ Y.A = dependentProductEvaluation θ X.A ≫ f.f :=
    (valueDependentProductAdjunction θ).counit.naturality f.f
  rw [natural, map_comp]
  unfold evaluatedAction
  simp only [Category.assoc]
  rw [show map f.f ≫ action Y = action X ≫ f.f from f.h]

noncomputable def dependentProduct : Algebra D.Elements ⥤ Algebra E.Elements where
  obj := dependentProductObj θ
  map f := { f := (valueDependentProduct θ).map f.f, h := dependentProductAction_natural θ f }
  map_id X := by
    apply Monad.Algebra.Hom.ext
    exact (valueDependentProduct θ).map_id X.A
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    exact (valueDependentProduct θ).map_comp f.f g.f

noncomputable def dependentProductHomEquiv (Y : Algebra E.Elements) (X : Algebra D.Elements) :
    ((reindex θ).obj Y ⟶ X) ≃ (Y ⟶ (dependentProduct θ).obj X) where
  toFun f := {
    f := (valueDependentProductAdjunction θ).homEquiv _ _ f.f
    h := by
      apply (dependentProduct_hom_iff θ X Y _).mpr
      rw [Equiv.symm_apply_apply]
      exact f.h
  }
  invFun f := {
    f := ((valueDependentProductAdjunction θ).homEquiv _ _).symm f.f
    h := (dependentProduct_hom_iff θ X Y f.f).mp f.h
  }
  left_inv f := by
    apply Monad.Algebra.Hom.ext
    exact ((valueDependentProductAdjunction θ).homEquiv _ _).symm_apply_apply f.f
  right_inv f := by
    apply Monad.Algebra.Hom.ext
    exact ((valueDependentProductAdjunction θ).homEquiv _ _).apply_symm_apply f.f

noncomputable def dependentProductAdjunction : reindex θ ⊣ dependentProduct θ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := dependentProductHomEquiv θ
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply Monad.Algebra.Hom.ext
      exact (valueDependentProductAdjunction θ).homEquiv_naturality_left_symm f.f g.f
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply Monad.Algebra.Hom.ext
      exact (valueDependentProductAdjunction θ).homEquiv_naturality_right f.f g.f
  }

theorem dependentProduct_forget :
    dependentProduct θ ⋙ monad.forget = monad.forget ⋙ valueDependentProduct θ := rfl

theorem dependentProductHomEquiv_apply (Y : Algebra E.Elements) (X : Algebra D.Elements)
    (f : (reindex θ).obj Y ⟶ X) :
    (dependentProductHomEquiv θ Y X f).f =
      (valueDependentProductAdjunction θ).homEquiv Y.A X.A f.f := rfl

theorem dependentProductHomEquiv_symm_apply (Y : Algebra E.Elements) (X : Algebra D.Elements)
    (f : Y ⟶ (dependentProduct θ).obj X) :
    ((dependentProductHomEquiv θ Y X).symm f).f =
      ((valueDependentProductAdjunction θ).homEquiv Y.A X.A).symm f.f := rfl

theorem dependentProductAdjunction_unit (Y : Algebra E.Elements) :
    ((dependentProductAdjunction θ).unit.app Y).f =
      (valueDependentProductAdjunction θ).unit.app Y.A :=
  (valueDependentProductAdjunction θ).homEquiv_id Y.A

theorem dependentProductAdjunction_counit (X : Algebra D.Elements) :
    ((dependentProductAdjunction θ).counit.app X).f = dependentProductEvaluation θ X.A :=
  (valueDependentProductAdjunction θ).homEquiv_symm_id X.A

theorem dependentProduct_left_triangle (Y : Algebra E.Elements) :
    (reindex θ).map ((dependentProductAdjunction θ).unit.app Y) ≫
        (dependentProductAdjunction θ).counit.app ((reindex θ).obj Y) =
      𝟙 ((reindex θ).obj Y) :=
  (dependentProductAdjunction θ).left_triangle_components Y

theorem dependentProduct_right_triangle (X : Algebra D.Elements) :
    (dependentProductAdjunction θ).unit.app ((dependentProduct θ).obj X) ≫
        (dependentProduct θ).map ((dependentProductAdjunction θ).counit.app X) =
      𝟙 ((dependentProduct θ).obj X) :=
  (dependentProductAdjunction θ).right_triangle_components X

noncomputable def dependentProductIdentity :
    dependentProduct (𝟙 D) ≅ 𝟭 (Algebra D.Elements) :=
  conjugateIsoEquiv (dependentProductAdjunction (𝟙 D)) Adjunction.id reindexIdentity.symm

noncomputable def dependentProductComposition {F : C ⥤ Type u} (ρ : E ⟶ F) :
    dependentProduct (θ ≫ ρ) ≅ dependentProduct θ ⋙ dependentProduct ρ :=
  conjugateIsoEquiv (dependentProductAdjunction (θ ≫ ρ))
    ((dependentProductAdjunction ρ).comp (dependentProductAdjunction θ))
    (reindexComposition θ ρ).symm

noncomputable def dependentProductCongr {p q : D ⟶ E} (h : p = q) :
    dependentProduct p ≅ dependentProduct q := eqToIso (congrArg dependentProduct h)

private theorem conjugate_dependentProductCongr {p q : D ⟶ E} (h : p = q) :
    (conjugateEquiv (dependentProductAdjunction p) (dependentProductAdjunction q)).symm
        (dependentProductCongr h).hom =
      (eqToIso (congrArg (fun k : D ⟶ E => reindex k) h)).inv := by
  subst q
  simp [dependentProductCongr]

private theorem dependentProductCongr_hom {p q : D ⟶ E} (h : p = q) :
    (dependentProductCongr h).hom =
      conjugateEquiv (dependentProductAdjunction p) (dependentProductAdjunction q)
        (eqToIso (congrArg (fun k : D ⟶ E => reindex k) h)).inv := by
  apply (conjugateEquiv (dependentProductAdjunction p) (dependentProductAdjunction q)).symm.injective
  rw [Equiv.symm_apply_apply, conjugate_dependentProductCongr]

private theorem conjugate_rightUnitor_inv {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    conjugateEquiv (adj.comp Adjunction.id) adj (Functor.rightUnitor L).inv =
      (Functor.leftUnitor R).hom := by
  rw [← cancel_epi (Functor.leftUnitor R).inv]
  rw [← conjugateEquiv_rightUnitor_hom adj, conjugateEquiv_comp]
  simp [conjugateEquiv_rightUnitor_hom]

private theorem conjugate_leftUnitor_inv {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    conjugateEquiv (Adjunction.id.comp adj) adj (Functor.leftUnitor L).inv =
      (Functor.rightUnitor R).hom := by
  rw [← cancel_epi (Functor.rightUnitor R).inv]
  rw [← conjugateEquiv_leftUnitor_hom adj, conjugateEquiv_comp]
  simp [conjugateEquiv_leftUnitor_hom]

theorem dependentProductComposition_identity_left :
    dependentProductComposition (𝟙 D) θ ≪≫
        Functor.isoWhiskerRight dependentProductIdentity (dependentProduct θ) ≪≫
        Functor.leftUnitor (dependentProduct θ) = dependentProductCongr (Category.id_comp θ) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, dependentProductComposition,
    dependentProductIdentity, conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_whiskerLeft,
    ← conjugate_rightUnitor_inv (dependentProductAdjunction θ),
    conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv (dependentProductAdjunction (𝟙 D ≫ θ))
    (dependentProductAdjunction θ)).symm.injective
  rw [Equiv.symm_apply_apply, conjugate_dependentProductCongr]
  apply NatTrans.ext
  funext X
  apply Monad.Algebra.Hom.ext
  ext c b
  rfl

theorem dependentProductComposition_identity_right :
    dependentProductComposition θ (𝟙 E) ≪≫
        Functor.isoWhiskerLeft (dependentProduct θ) dependentProductIdentity ≪≫
        Functor.rightUnitor (dependentProduct θ) = dependentProductCongr (Category.comp_id θ) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, dependentProductComposition,
    dependentProductIdentity, conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_whiskerRight,
    ← conjugate_leftUnitor_inv (dependentProductAdjunction θ),
    conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv (dependentProductAdjunction (θ ≫ 𝟙 E))
    (dependentProductAdjunction θ)).symm.injective
  rw [Equiv.symm_apply_apply, conjugate_dependentProductCongr]
  apply NatTrans.ext
  funext X
  apply Monad.Algebra.Hom.ext
  ext c b
  rfl

theorem dependentProductComposition_associativity {F G : C ⥤ Type u}
    (ρ : E ⟶ F) (σ : F ⟶ G) :
    dependentProductComposition (θ ≫ ρ) σ ≪≫
        Functor.isoWhiskerRight (dependentProductComposition θ ρ) (dependentProduct σ) ≪≫
        Functor.associator (dependentProduct θ) (dependentProduct ρ) (dependentProduct σ) =
      dependentProductCongr (Category.assoc θ ρ σ) ≪≫ dependentProductComposition θ (ρ ≫ σ) ≪≫
        Functor.isoWhiskerLeft (dependentProduct θ) (dependentProductComposition ρ σ) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    dependentProductComposition, conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_whiskerLeft,
    ← conjugateEquiv_associator_hom (dependentProductAdjunction σ)
      (dependentProductAdjunction ρ) (dependentProductAdjunction θ),
    conjugateEquiv_comp, conjugateEquiv_comp]
  rw [dependentProductCongr_hom, ← conjugateEquiv_whiskerRight,
    conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv (dependentProductAdjunction ((θ ≫ ρ) ≫ σ))
    (((dependentProductAdjunction σ).comp (dependentProductAdjunction ρ)).comp
      (dependentProductAdjunction θ))).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply NatTrans.ext
  funext X
  apply Monad.Algebra.Hom.ext
  ext c b
  rfl

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valueDependentProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valueDependentProduct

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valueDependentProductAdjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valueDependentProductAdjunction

/-- info: 'MinervaOrder.FutureEvidence.Algebra.valueDependentProduct_to_slices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.valueDependentProduct_to_slices

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductEvaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductEvaluation

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductAction

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductAction_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductAction_unit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductAction_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductAction_assoc

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductObj

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProduct_hom_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProduct_hom_iff

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProduct

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductHomEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductAdjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductAdjunction

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProduct_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProduct_forget

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductHomEquiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductHomEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductHomEquiv_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductHomEquiv_symm_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductAdjunction_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductAdjunction_unit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductAdjunction_counit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductAdjunction_counit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProduct_left_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProduct_left_triangle

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProduct_right_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProduct_right_triangle

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductIdentity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductComposition

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductCongr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductCongr

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductComposition_identity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductComposition_identity_left

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductComposition_identity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductComposition_identity_right

/-- info: 'MinervaOrder.FutureEvidence.Algebra.dependentProductComposition_associativity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.dependentProductComposition_associativity
