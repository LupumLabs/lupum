/-
Dependent products in slices of Type-valued functor categories.
-/
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Types.Limits
import MinervaOrder.FunctorToTypesSlice

namespace MinervaOrder

namespace FunctorToTypesDependentProduct

open CategoryTheory CategoryTheory.Limits
open FunctorToTypesSlice

universe w v u

variable {C : Type u} [Category.{v} C]
variable [Small.{w} C] [LocallySmall.{w} C]

@[implicit_reducible]
private def smallElements (F : C ⥤ Type w) : Small.{w} F.Elements := by
  change Small.{w} (Σ c, F.obj c)
  infer_instance

/-- The dependent product along `p`, constructed as a right Kan extension
on categories of elements and transported back to slices. -/
noncomputable def diagramDependentProduct {E B : C ⥤ Type w} (p : E ⟶ B) :
    Over E ⥤ Over B := by
  letI := smallElements E
  exact toElements E ⋙ (CategoryOfElements.map p).ran ⋙ fromElements B

/-- Pullback expressed as restriction on elements followed by total space. -/
noncomputable def pullbackElementsCompositeIso {E B : C ⥤ Type w}
    (p : E ⟶ B) :
    Over.pullback p ≅
      toElements B ⋙ elementsPrecomp p ⋙ fromElements E :=
  (Over.pullback p).rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft (Over.pullback p) (equivalence E).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackToElementsIso p) (fromElements E)

/-- Pullback along every morphism of Type-valued diagrams has the canonical
right adjoint obtained from right Kan extension. -/
noncomputable def pullbackDependentProductAdjunction {E B : C ⥤ Type w}
    (p : E ⟶ B) : Over.pullback p ⊣ diagramDependentProduct p := by
  letI := smallElements E
  let kanAdjunction :=
    (CategoryOfElements.map p).ranAdjunction (Type w)
  let transported :=
    (((equivalence B).toAdjunction.comp kanAdjunction).comp
      (equivalence E).symm.toAdjunction)
  exact transported.ofNatIsoLeft (pullbackElementsCompositeIso p).symm

private lemma conjugateEquiv_rightUnitor_inv
    {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    conjugateEquiv (adj.comp Adjunction.id) adj (Functor.rightUnitor L).inv =
      (Functor.leftUnitor R).hom := by
  rw [← cancel_epi (Functor.leftUnitor R).inv]
  rw [← conjugateEquiv_rightUnitor_hom adj]
  rw [conjugateEquiv_comp]
  simp [conjugateEquiv_rightUnitor_hom]

private lemma conjugateEquiv_leftUnitor_inv
    {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) :
    conjugateEquiv (Adjunction.id.comp adj) adj (Functor.leftUnitor L).inv =
      (Functor.rightUnitor R).hom := by
  rw [← cancel_epi (Functor.rightUnitor R).inv]
  rw [← conjugateEquiv_leftUnitor_hom adj]
  rw [conjugateEquiv_comp]
  simp [conjugateEquiv_leftUnitor_hom]

/-- Equality of base morphisms transports their canonical dependent products. -/
noncomputable def diagramDependentProductCongr
    {E B : C ⥤ Type w} {p q : E ⟶ B} (h : p = q) :
    diagramDependentProduct p ≅ diagramDependentProduct q :=
  eqToIso (congrArg diagramDependentProduct h)

private lemma conjugateDiagramDependentProductCongr
    {E B : C ⥤ Type w} {p q : E ⟶ B} (h : p = q) :
    (conjugateEquiv
      (pullbackDependentProductAdjunction p)
      (pullbackDependentProductAdjunction q)).symm
        (diagramDependentProductCongr h).hom =
      (eqToIso (congrArg (fun k : E ⟶ B => Over.pullback k) h)).inv := by
  subst q
  simp [diagramDependentProductCongr]

private lemma diagramDependentProductCongr_hom
    {E B : C ⥤ Type w} {p q : E ⟶ B} (h : p = q) :
    (diagramDependentProductCongr h).hom =
      conjugateEquiv
        (pullbackDependentProductAdjunction p)
        (pullbackDependentProductAdjunction q)
        (eqToIso
          (congrArg (fun k : E ⟶ B => Over.pullback k) h)).inv := by
  apply (conjugateEquiv
    (pullbackDependentProductAdjunction p)
    (pullbackDependentProductAdjunction q)).symm.injective
  rw [Equiv.symm_apply_apply, conjugateDiagramDependentProductCongr]

omit [Small.{w} C] [LocallySmall.{w} C] in
private lemma conjugatePullbackCongr
    {E B : C ⥤ Type w} {p q : E ⟶ B} (h : p = q) :
    (conjugateEquiv
      (Over.mapPullbackAdj q)
      (Over.mapPullbackAdj p)).symm
        (eqToIso (congrArg (fun k : E ⟶ B => Over.pullback k) h)).inv =
      (eqToIso (congrArg (fun k : E ⟶ B => Over.map k) h)).hom := by
  subst q
  simp

omit [Small.{w} C] [LocallySmall.{w} C] in
private lemma pullbackCongr_inv
    {E B : C ⥤ Type w} {p q : E ⟶ B} (h : p = q) :
    (eqToIso (congrArg (fun k : E ⟶ B => Over.pullback k) h)).inv =
      conjugateEquiv
        (Over.mapPullbackAdj q)
        (Over.mapPullbackAdj p)
        (eqToIso (congrArg (fun k : E ⟶ B => Over.map k) h)).hom := by
  apply (conjugateEquiv
    (Over.mapPullbackAdj q)
    (Over.mapPullbackAdj p)).symm.injective
  rw [Equiv.symm_apply_apply, conjugatePullbackCongr]
  exact h

omit [Small.{w} C] [LocallySmall.{w} C] in
private lemma pullbackComp_inv_eq_conjugate
    {E B A : C ⥤ Type w} (p : E ⟶ B) (q : B ⟶ A) :
    (Over.pullbackComp p q).symm.hom =
      conjugateEquiv
        ((Over.mapPullbackAdj p).comp (Over.mapPullbackAdj q))
        (Over.mapPullbackAdj (p ≫ q))
        (Over.mapComp p q).hom := by
  rfl

omit [Small.{w} C] [LocallySmall.{w} C] in
private lemma pullbackComp_id_left_inv_hom
    {E B : C ⥤ Type w} (p : E ⟶ B) :
    ((Functor.rightUnitor (Over.pullback p)).inv ≫
        Functor.whiskerLeft (Over.pullback p) Over.pullbackId.symm.hom) ≫
      (Over.pullbackComp (𝟙 E) p).symm.hom =
        (eqToIso (congrArg
          (fun k : E ⟶ B => Over.pullback k) (Category.id_comp p))).inv := by
  rw [← conjugateEquiv_leftUnitor_hom (Over.mapPullbackAdj p)]
  change
    ((conjugateEquiv
          (Over.mapPullbackAdj p)
          (Adjunction.id.comp (Over.mapPullbackAdj p)))
        (Functor.leftUnitor (Over.map p)).hom ≫
      Functor.whiskerLeft (Over.pullback p)
        ((conjugateEquiv
            Adjunction.id
            (Over.mapPullbackAdj (𝟙 E)))
          (Over.mapId E).hom)) ≫
      (conjugateEquiv
          ((Over.mapPullbackAdj (𝟙 E)).comp (Over.mapPullbackAdj p))
          (Over.mapPullbackAdj (𝟙 E ≫ p)))
        (Over.mapComp (𝟙 E) p).hom = _
  rw [← conjugateEquiv_whiskerRight]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv
    (Over.mapPullbackAdj p)
    (Over.mapPullbackAdj (𝟙 E ≫ p))).symm.injective
  rw [Equiv.symm_apply_apply, conjugatePullbackCongr]
  apply NatTrans.ext
  funext X
  apply Over.OverMorphism.ext
  all_goals simp [Over.mapComp, Over.mapId]
  all_goals cat_disch

omit [Small.{w} C] [LocallySmall.{w} C] in
private lemma pullbackComp_id_right_inv_hom
    {E B : C ⥤ Type w} (p : E ⟶ B) :
    ((Functor.leftUnitor (Over.pullback p)).inv ≫
        Functor.whiskerRight Over.pullbackId.symm.hom (Over.pullback p)) ≫
      (Over.pullbackComp p (𝟙 B)).symm.hom =
        (eqToIso (congrArg
          (fun k : E ⟶ B => Over.pullback k) (Category.comp_id p))).inv := by
  rw [← conjugateEquiv_rightUnitor_hom (Over.mapPullbackAdj p)]
  change
    ((conjugateEquiv
          (Over.mapPullbackAdj p)
          ((Over.mapPullbackAdj p).comp Adjunction.id))
        (Functor.rightUnitor (Over.map p)).hom ≫
      Functor.whiskerRight
        ((conjugateEquiv
            Adjunction.id
            (Over.mapPullbackAdj (𝟙 B)))
          (Over.mapId B).hom)
        (Over.pullback p)) ≫
      (conjugateEquiv
          ((Over.mapPullbackAdj p).comp (Over.mapPullbackAdj (𝟙 B)))
          (Over.mapPullbackAdj (p ≫ 𝟙 B)))
        (Over.mapComp p (𝟙 B)).hom = _
  rw [← conjugateEquiv_whiskerLeft]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv
    (Over.mapPullbackAdj p)
    (Over.mapPullbackAdj (p ≫ 𝟙 B))).symm.injective
  rw [Equiv.symm_apply_apply, conjugatePullbackCongr]
  apply NatTrans.ext
  funext X
  apply Over.OverMorphism.ext
  all_goals simp [Over.mapComp, Over.mapId]
  all_goals cat_disch

omit [Small.{w} C] [LocallySmall.{w} C] in
private lemma pullbackComp_assoc_inv_hom
    {E B A Z : C ⥤ Type w}
    (p : E ⟶ B) (q : B ⟶ A) (r : A ⟶ Z) :
    ((Functor.associator
          (Over.pullback r) (Over.pullback q) (Over.pullback p)).hom ≫
        Functor.whiskerLeft
          (Over.pullback r) (Over.pullbackComp p q).symm.hom) ≫
      (Over.pullbackComp (p ≫ q) r).symm.hom =
    (Functor.whiskerRight
        (Over.pullbackComp q r).symm.hom (Over.pullback p) ≫
      (Over.pullbackComp p (q ≫ r)).symm.hom) ≫
        (eqToIso (congrArg
          (fun k : E ⟶ Z => Over.pullback k) (Category.assoc p q r))).inv := by
  rw [← conjugateEquiv_associator_hom
    (Over.mapPullbackAdj p)
    (Over.mapPullbackAdj q)
    (Over.mapPullbackAdj r)]
  rw [pullbackComp_inv_eq_conjugate, pullbackComp_inv_eq_conjugate,
    pullbackComp_inv_eq_conjugate, pullbackComp_inv_eq_conjugate,
    pullbackCongr_inv]
  rw [← conjugateEquiv_whiskerRight]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  rw [← conjugateEquiv_whiskerLeft]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv
    ((Over.mapPullbackAdj p).comp
      ((Over.mapPullbackAdj q).comp (Over.mapPullbackAdj r)))
    (Over.mapPullbackAdj ((p ≫ q) ≫ r))).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply NatTrans.ext
  funext X
  apply Over.OverMorphism.ext
  all_goals simp [Over.mapComp]
  all_goals cat_disch

/-- Dependent product along an identity is the identity functor. -/
noncomputable def diagramDependentProductIdIso (B : C ⥤ Type w) :
    diagramDependentProduct (𝟙 B) ≅ 𝟭 (Over B) :=
  conjugateIsoEquiv
    (pullbackDependentProductAdjunction (𝟙 B))
    Adjunction.id
    Over.pullbackId.symm

/-- Dependent products compose in the order forced by their pullback
adjunctions. -/
noncomputable def diagramDependentProductCompIso
    {E B A : C ⥤ Type w} (p : E ⟶ B) (q : B ⟶ A) :
    diagramDependentProduct (p ≫ q) ≅
      diagramDependentProduct p ⋙ diagramDependentProduct q :=
  conjugateIsoEquiv
    (pullbackDependentProductAdjunction (p ≫ q))
    ((pullbackDependentProductAdjunction q).comp
      (pullbackDependentProductAdjunction p))
    (Over.pullbackComp p q).symm

/-- Composition with an identity family is coherent on the left. -/
theorem diagramDependentProductCompIso_id_left
    {E B : C ⥤ Type w} (p : E ⟶ B) :
    diagramDependentProductCompIso (𝟙 E) p ≪≫
        Functor.isoWhiskerRight
          (diagramDependentProductIdIso E)
          (diagramDependentProduct p) ≪≫
        Functor.leftUnitor (diagramDependentProduct p)
      =
    diagramDependentProductCongr (Category.id_comp p) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom,
    diagramDependentProductCompIso, diagramDependentProductIdIso,
    conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_whiskerLeft]
  rw [← conjugateEquiv_rightUnitor_inv (pullbackDependentProductAdjunction p)]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv
    (pullbackDependentProductAdjunction (𝟙 E ≫ p))
    (pullbackDependentProductAdjunction p)).symm.injective
  rw [Equiv.symm_apply_apply, conjugateDiagramDependentProductCongr]
  exact pullbackComp_id_left_inv_hom p

/-- Composition with an identity family is coherent on the right. -/
theorem diagramDependentProductCompIso_id_right
    {E B : C ⥤ Type w} (p : E ⟶ B) :
    diagramDependentProductCompIso p (𝟙 B) ≪≫
        Functor.isoWhiskerLeft
          (diagramDependentProduct p)
          (diagramDependentProductIdIso B) ≪≫
        Functor.rightUnitor (diagramDependentProduct p)
      =
    diagramDependentProductCongr (Category.comp_id p) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    diagramDependentProductCompIso, diagramDependentProductIdIso,
    conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_whiskerRight]
  rw [← conjugateEquiv_leftUnitor_inv (pullbackDependentProductAdjunction p)]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv
    (pullbackDependentProductAdjunction (p ≫ 𝟙 B))
    (pullbackDependentProductAdjunction p)).symm.injective
  rw [Equiv.symm_apply_apply, conjugateDiagramDependentProductCongr]
  exact pullbackComp_id_right_inv_hom p

/-- Canonical dependent products associate coherently. -/
theorem diagramDependentProductCompIso_assoc
    {E B A Z : C ⥤ Type w}
    (p : E ⟶ B) (q : B ⟶ A) (r : A ⟶ Z) :
    diagramDependentProductCompIso (p ≫ q) r ≪≫
        Functor.isoWhiskerRight
          (diagramDependentProductCompIso p q)
          (diagramDependentProduct r) ≪≫
        Functor.associator
          (diagramDependentProduct p)
          (diagramDependentProduct q)
          (diagramDependentProduct r)
      =
    diagramDependentProductCongr (Category.assoc p q r) ≪≫
        diagramDependentProductCompIso p (q ≫ r) ≪≫
        Functor.isoWhiskerLeft
          (diagramDependentProduct p)
          (diagramDependentProductCompIso q r) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, diagramDependentProductCompIso,
    conjugateIsoEquiv_apply_hom]
  rw [← conjugateEquiv_whiskerLeft]
  rw [← conjugateEquiv_associator_hom
    (pullbackDependentProductAdjunction r)
    (pullbackDependentProductAdjunction q)
    (pullbackDependentProductAdjunction p)]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  rw [diagramDependentProductCongr_hom]
  rw [← conjugateEquiv_whiskerRight]
  rw [conjugateEquiv_comp, conjugateEquiv_comp]
  apply (conjugateEquiv
    (pullbackDependentProductAdjunction ((p ≫ q) ≫ r))
    (((pullbackDependentProductAdjunction r).comp
      (pullbackDependentProductAdjunction q)).comp
        (pullbackDependentProductAdjunction p))).symm.injective
  simp only [Equiv.symm_apply_apply]
  exact pullbackComp_assoc_inv_hom p q r

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso_id_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso_id_left

/-- info: 'MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso_id_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso_id_right

/-- info: 'MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso_assoc

/-- info: 'MinervaOrder.FunctorToTypesDependentProduct.pullbackDependentProductAdjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesDependentProduct.pullbackDependentProductAdjunction

/-- info: 'MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesDependentProduct.diagramDependentProductCompIso

end FunctorToTypesDependentProduct

end MinervaOrder
