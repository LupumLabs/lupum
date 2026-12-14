import MinervaOrder.FunctorToTypesSlice
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Final

namespace MinervaOrder.FunctorToTypesFuturePullback

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{u} C] {P Q D E : C ⥤ Type u}
  {p : P ⟶ E} {q : Q ⟶ D} {θ : D ⟶ E} {τ : Q ⟶ P}

def mapArrow (h : q ≫ θ = τ ≫ p) {c : D.Elements} {d : Q.Elements}
    (f : c ⟶ (CategoryOfElements.map q).obj d) :
    (CategoryOfElements.map θ).obj c ⟶ (CategoryOfElements.map p).obj
      ((CategoryOfElements.map τ).obj d) :=
  CategoryOfElements.homMk _ _ f.val (by
    change E.map f.val (θ.app c.1 c.2) = p.app d.1 (τ.app d.1 d.2)
    rw [← θ.naturality_apply, f.property]
    exact congrArg (fun α => α.app d.1 d.2) h)

def indexFunctor (h : q ≫ θ = τ ≫ p) (c : D.Elements) :
    StructuredArrow c (CategoryOfElements.map q) ⥤
      StructuredArrow ((CategoryOfElements.map θ).obj c) (CategoryOfElements.map p) where
  obj d := StructuredArrow.mk (mapArrow h d.hom)
  map g := StructuredArrow.homMk ((CategoryOfElements.map τ).map g.right) (by
    apply Subtype.ext
    exact congrArg (fun k => k.val) (StructuredArrow.w g))
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem indexFunctor_faithful (h : q ≫ θ = τ ≫ p) (c : D.Elements) :
    (indexFunctor h c).Faithful where
  map_injective hfg := by
    apply StructuredArrow.hom_ext
    apply Subtype.ext
    exact congrArg (fun k => k.right.val) hfg

private theorem pointwise (s : IsPullback q τ θ p) (t : C) :
    IsPullback (q.app t) (τ.app t) (θ.app t) (p.app t) :=
  s.map ((evaluation C (Type u)).obj t)

theorem of_pointwise (h : q ≫ θ = τ ≫ p)
    (s : ∀ t, IsPullback (q.app t) (τ.app t) (θ.app t) (p.app t)) : IsPullback q τ θ p := by
  refine ⟨⟨h⟩, ⟨evaluationJointlyReflectsLimits (PullbackCone.mk q τ h) (fun t => ?_)⟩⟩
  refine (IsLimit.equivOfNatIsoOfIso (cospanCompIso ((evaluation C (Type u)).obj t) θ p)
    _ _ (WalkingCospan.ext ?_ ?_ ?_)).symm (s t).isLimit
  exacts [Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm]

private theorem indexFunctor_full (s : IsPullback q τ θ p) (c : D.Elements) :
    (indexFunctor s.w c).Full where
  map_surjective {x y} f := by
    have triangle : x.hom.val ≫ f.right.val = y.hom.val :=
      congrArg (fun k => k.val) (StructuredArrow.w f)
    let g : x.right ⟶ y.right := CategoryOfElements.homMk _ _ f.right.val (by
      apply Types.ext_of_isPullback (pointwise s y.right.1)
      · rw [q.naturality_apply]
        change D.map f.right.val (q.app x.right.1 x.right.2) = q.app y.right.1 y.right.2
        have hx : D.map x.hom.val c.2 = q.app x.right.1 x.right.2 := x.hom.property
        have hy : D.map y.hom.val c.2 = q.app y.right.1 y.right.2 := y.hom.property
        rw [← hx]
        exact (D.map_comp_apply x.hom.val f.right.val c.2).symm.trans
          ((congrArg (fun k => D.map k c.2) triangle).trans hy)
      · rw [τ.naturality_apply]
        exact f.right.property)
    refine ⟨StructuredArrow.homMk g (by
      apply Subtype.ext
      exact triangle), ?_⟩
    apply StructuredArrow.hom_ext
    apply Subtype.ext
    rfl

private theorem indexFunctor_essSurj (s : IsPullback q τ θ p) (c : D.Elements) :
    (indexFunctor s.w c).EssSurj := by
  apply Functor.essSurj_of_surj
  rintro ⟨⟨⟨⟩⟩, ⟨t, a⟩, f⟩
  change (CategoryOfElements.map θ).obj c ⟶ (CategoryOfElements.map p).obj ⟨t, a⟩ at f
  have compatible : θ.app t (D.map f.val c.2) = p.app t a := by
    exact (θ.naturality_apply f.val c.2).trans f.property
  obtain ⟨x, hq, hτ⟩ := Types.exists_of_isPullback (pointwise s t) (D.map f.val c.2) a compatible
  subst a
  refine ⟨StructuredArrow.mk (CategoryOfElements.homMk c
    ((CategoryOfElements.map q).obj ⟨t, x⟩) f.val hq.symm), ?_⟩
  change StructuredArrow.mk _ = StructuredArrow.mk f
  congr 1

noncomputable def indexEquivalence (s : IsPullback q τ θ p) (c : D.Elements) :
    StructuredArrow c (CategoryOfElements.map q) ≌
      StructuredArrow ((CategoryOfElements.map θ).obj c) (CategoryOfElements.map p) := by
  letI := indexFunctor_faithful s.w c
  letI := indexFunctor_full s c
  letI := indexFunctor_essSurj s c
  letI : (indexFunctor s.w c).IsEquivalence := { }
  exact (indexFunctor s.w c).asEquivalence

end MinervaOrder.FunctorToTypesFuturePullback

/-- info: 'MinervaOrder.FunctorToTypesFuturePullback.mapArrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesFuturePullback.mapArrow

/-- info: 'MinervaOrder.FunctorToTypesFuturePullback.indexFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesFuturePullback.indexFunctor

/-- info: 'MinervaOrder.FunctorToTypesFuturePullback.of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesFuturePullback.of_pointwise

/-- info: 'MinervaOrder.FunctorToTypesFuturePullback.indexEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesFuturePullback.indexEquivalence
