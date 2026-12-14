/-
Slices of Type-valued functor categories as diagrams on categories of elements.
-/
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

namespace MinervaOrder

namespace FunctorToTypesSlice

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

private theorem map_heq_of_comp_eq {D : Type*} [Category D]
    (F : D ⥤ Type w) {X Y Z : D} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : Y = Z) (comm : f ≫ eqToHom h = g) (x : F.obj X) :
    F.map f x ≍ F.map g x := by
  cases h
  have hfg : f = g := by simpa using comm
  cases hfg
  rfl

/-- The fibers of a morphism into a Type-valued diagram. -/
@[simps]
def fiberFunctor {B : C ⥤ Type w} (q : Over B) : B.Elements ⥤ Type w where
  obj b := { x : q.left.obj b.1 // q.hom.app b.1 x = b.2 }
  map f := ↾fun x ↦
    ⟨q.left.map f.val x.1, by
      calc
        q.hom.app _ (q.left.map f.val x.1) =
            B.map f.val (q.hom.app _ x.1) :=
          q.hom.naturality_apply f.val x.1
        _ = _ := by rw [x.2, f.property]⟩
  map_id b := by
    ext x
    exact q.left.map_id_apply b.1 x
  map_comp f g := by
    ext x
    exact q.left.map_comp_apply f.val g.val x

/-- A morphism over `B` acts fiberwise. -/
@[simps]
def fiberNatTrans {B : C ⥤ Type w} {q r : Over B} (f : q ⟶ r) :
    fiberFunctor q ⟶ fiberFunctor r where
  app b := ↾fun x ↦
    ⟨f.left.app b.1 x.1, by
      exact (ConcreteCategory.congr_hom
        (congr_app (Over.w f) b.1) x.1).trans x.2⟩
  naturality b b' g := by
    ext x
    apply Subtype.ext
    exact f.left.naturality_apply g.val x.1

/-- Send an object over `B` to its functor of fibers on `B.Elements`. -/
@[simps]
def toElements (B : C ⥤ Type w) : Over B ⥤ (B.Elements ⥤ Type w) where
  obj := fiberFunctor
  map := fiberNatTrans
  map_id q := by
    ext b x
    apply Subtype.ext
    rfl
  map_comp f g := by
    ext b x
    apply Subtype.ext
    rfl

/-- The total-space diagram of a functor on `B.Elements`. -/
@[simps]
def totalFunctor {B : C ⥤ Type w} (F : B.Elements ⥤ Type w) : C ⥤ Type w where
  obj c := Σ b : B.obj c, F.obj ⟨c, b⟩
  map f := ↾fun x ↦
    ⟨B.map f x.1,
      F.map (CategoryOfElements.homMk _ _ f rfl) x.2⟩
  map_id c := by
    ext ⟨b, x⟩
    · exact B.map_id_apply c b
    · let source : B.Elements := ⟨c, b⟩
      let target : B.Elements := ⟨c, B.map (𝟙 c) b⟩
      let k : source ⟶ target :=
        CategoryOfElements.homMk source target (𝟙 c) rfl
      have htarget : target = source :=
        Functor.Elements.ext target source rfl (by simp [target, source])
      have htransport :
          (CategoryOfElements.π B).map (eqToHom htarget) = 𝟙 c := by
        rw [eqToHom_map]
        change eqToHom (congrArg Sigma.fst htarget) = 𝟙 c
        have hp : congrArg Sigma.fst htarget = (rfl : c = c) :=
          Subsingleton.elim _ _
        cases hp
        rfl
      have hk : k ≫ eqToHom htarget = 𝟙 source := by
        ext
        change (𝟙 c) ≫
          (CategoryOfElements.π B).map (eqToHom htarget) = 𝟙 c
        rw [htransport]
        simp [source]
      have result := map_heq_of_comp_eq F k (𝟙 source) htarget hk x
      exact (result.trans (heq_of_eq (F.map_id_apply source x)))
  map_comp f g := by
    ext ⟨b, x⟩
    · exact B.map_comp_apply f g b
    ·
      let e₀ : B.Elements := ⟨_, b⟩
      let e₁ : B.Elements := ⟨_, B.map f b⟩
      let directTarget : B.Elements := ⟨_, B.map (f ≫ g) b⟩
      let compositeTarget : B.Elements := ⟨_, B.map g (B.map f b)⟩
      let direct : e₀ ⟶ directTarget :=
        CategoryOfElements.homMk e₀ directTarget (f ≫ g) rfl
      let kf : e₀ ⟶ e₁ := CategoryOfElements.homMk e₀ e₁ f rfl
      let kg : e₁ ⟶ compositeTarget :=
        CategoryOfElements.homMk e₁ compositeTarget g rfl
      have htarget : directTarget = compositeTarget :=
        Functor.Elements.ext directTarget compositeTarget rfl (by
          change B.map (𝟙 _) (B.map (f ≫ g) b) = B.map g (B.map f b)
          rw [B.map_id_apply]
          exact B.map_comp_apply f g b)
      have htransport :
          (CategoryOfElements.π B).map (eqToHom htarget) = 𝟙 _ := by
        rw [eqToHom_map]
        change eqToHom (congrArg Sigma.fst htarget) = 𝟙 _
        have hp : congrArg Sigma.fst htarget = (rfl : _ = _) :=
          Subsingleton.elim _ _
        cases hp
        rfl
      have hk : direct ≫ eqToHom htarget = kf ≫ kg := by
        ext
        change (f ≫ g) ≫
          (CategoryOfElements.π B).map (eqToHom htarget) = f ≫ g
        rw [htransport]
        change (f ≫ g) ≫ 𝟙 _ = f ≫ g
        simp
      have result :=
        map_heq_of_comp_eq F direct (kf ≫ kg) htarget hk x
      exact result.trans (heq_of_eq (F.map_comp_apply kf kg x))

private def elementEq {B : C ⥤ Type w} {c : C} {b b' : B.obj c}
    (h : b = b') : (⟨c, b⟩ : B.Elements) = ⟨c, b'⟩ :=
  Functor.Elements.ext _ _ rfl (by simpa using h)

@[simp]
private theorem elementEq_eqToHom_val {B : C ⥤ Type w} {c : C}
    {b b' : B.obj c} (h : b = b') :
    (CategoryOfElements.π B).map (eqToHom (elementEq h)) = 𝟙 c := by
  cases h
  have hp : elementEq (B := B) (rfl : b = b) = rfl :=
    Subsingleton.elim _ _
  rw [hp]
  rfl

private theorem total_ext {B : C ⥤ Type w} {F : B.Elements ⥤ Type w}
    {c : C} (x y : (totalFunctor F).obj c) (h : x.1 = y.1)
    (hs : F.map (eqToHom (elementEq h.symm)) y.2 = x.2) : x = y := by
  rcases x with ⟨b, x⟩
  rcases y with ⟨b', y⟩
  dsimp at h
  subst b'
  exact Sigma.ext rfl (heq_of_eq (by simpa [elementEq] using hs.symm))

/-- Projection of a total-space diagram to its base. -/
@[simps]
def totalProjection {B : C ⥤ Type w} (F : B.Elements ⥤ Type w) :
    totalFunctor F ⟶ B where
  app _ := ↾fun x ↦ x.1
  naturality _ _ _ := rfl

/-- A natural transformation acts on the second component of total space. -/
@[simps]
def totalNatTrans {B : C ⥤ Type w} {F G : B.Elements ⥤ Type w}
    (α : F ⟶ G) : totalFunctor F ⟶ totalFunctor G where
  app c := ↾fun x ↦ ⟨x.1, α.app ⟨c, x.1⟩ x.2⟩
  naturality c d f := by
    ext x
    change
      (⟨B.map f x.1,
        α.app ⟨d, B.map f x.1⟩
          (F.map (CategoryOfElements.homMk _ _ f rfl) x.2)⟩ :
          Σ b, G.obj ⟨d, b⟩) =
      ⟨B.map f x.1,
        G.map (CategoryOfElements.homMk _ _ f rfl)
          (α.app ⟨c, x.1⟩ x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (α.naturality_apply
      (CategoryOfElements.homMk ⟨c, x.1⟩ ⟨d, B.map f x.1⟩ f rfl) x.2))

/-- Reconstruct an object over `B` from a functor on `B.Elements`. -/
@[simps]
def fromElements (B : C ⥤ Type w) : (B.Elements ⥤ Type w) ⥤ Over B where
  obj F := Over.mk (totalProjection F)
  map α := Over.homMk (totalNatTrans α) (by
    ext c x
    rfl)
  map_id F := by
    ext c x
    rfl
  map_comp α β := by
    ext c x
    rfl

private def leftTotalEquiv {B : C ⥤ Type w} (q : Over B) (c : C) :
    q.left.obj c ≃ (totalFunctor (fiberFunctor q)).obj c where
  toFun x := ⟨q.hom.app c x, ⟨x, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by
    apply total_ext _ _ x.2.2
    apply Subtype.ext
    change q.left.map ((CategoryOfElements.π B).map
      (eqToHom (elementEq x.2.2.symm))) x.2.1 = x.2.1
    rw [elementEq_eqToHom_val]
    exact q.left.map_id_apply c x.2.1
    all_goals exact x.2.2.symm

private def leftTotalIso {B : C ⥤ Type w} (q : Over B) :
    q.left ≅ totalFunctor (fiberFunctor q) :=
  NatIso.ofComponents (fun c ↦ (leftTotalEquiv q c).toIso) (by
    intro c d f
    ext x
    let h := q.hom.naturality_apply f x
    apply total_ext _ _ h
    apply Subtype.ext
    change q.left.map ((CategoryOfElements.π B).map
      (eqToHom (elementEq h.symm)))
      (q.left.map f x) = q.left.map f x
    rw [elementEq_eqToHom_val]
    exact q.left.map_id_apply d (q.left.map f x)
    all_goals exact h.symm)

private def unitIso (B : C ⥤ Type w) :
    𝟭 (Over B) ≅ toElements B ⋙ fromElements B :=
  NatIso.ofComponents (fun q ↦ Over.isoMk (leftTotalIso q) (by
    ext c x
    rfl)) (by
      intro q r f
      ext c x
      let h := ConcreteCategory.congr_hom (congr_app (Over.w f) c) x
      apply total_ext _ _ h
      apply Subtype.ext
      change r.left.map ((CategoryOfElements.π B).map
        (eqToHom (elementEq h.symm)))
        (f.left.app c x) = f.left.app c x
      rw [elementEq_eqToHom_val]
      exact r.left.map_id_apply c (f.left.app c x)
      all_goals exact h.symm)

private def totalFiberEquiv {B : C ⥤ Type w} (F : B.Elements ⥤ Type w)
    (e : B.Elements) : (fiberFunctor ((fromElements B).obj F)).obj e ≃ F.obj e := by
  rcases e with ⟨c, b⟩
  exact
    { toFun := fun x ↦ F.map (eqToHom (elementEq x.2)) x.1.2
      invFun := fun x ↦ ⟨⟨b, x⟩, rfl⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact total_ext _ _ x.2.symm rfl
      right_inv := fun x ↦ by
        have hp : elementEq (B := B) (rfl : b = b) = rfl :=
          Subsingleton.elim _ _
        change F.map (eqToHom (elementEq (rfl : b = b))) x = x
        rw [hp]
        exact F.map_id_apply ⟨c, b⟩ x }

private def totalFiberIso {B : C ⥤ Type w} (F : B.Elements ⥤ Type w) :
    fiberFunctor ((fromElements B).obj F) ≅ F :=
  NatIso.ofComponents (fun e ↦ (totalFiberEquiv F e).toIso) (by
    intro e e' f
    rcases e with ⟨c, b⟩
    rcases e' with ⟨d, b'⟩
    ext x
    let source : B.Elements := ⟨c, x.1.1⟩
    let mapped : B.Elements := ⟨d, B.map f.val x.1.1⟩
    let k : source ⟶ mapped :=
      CategoryOfElements.homMk source mapped f.val rfl
    let hmap : B.map f.val x.1.1 = b' :=
      (congrArg (B.map f.val) x.2).trans f.property
    let sourceEq : source = (⟨c, b⟩ : B.Elements) := elementEq x.2
    let mappedEq : mapped = (⟨d, b'⟩ : B.Elements) := elementEq hmap
    have sourceMap :
        (CategoryOfElements.π B).map (eqToHom sourceEq) = 𝟙 c := by
      have hp : sourceEq = elementEq x.2 := Subsingleton.elim _ _
      rw [hp, elementEq_eqToHom_val]
      all_goals exact x.2
    have mappedMap :
        (CategoryOfElements.π B).map (eqToHom mappedEq) = 𝟙 d := by
      have hp : mappedEq = elementEq hmap := Subsingleton.elim _ _
      rw [hp, elementEq_eqToHom_val]
      all_goals exact hmap
    change F.map (eqToHom mappedEq) (F.map k x.1.2) =
      F.map f (F.map (eqToHom sourceEq) x.1.2)
    have hmorph : k ≫ eqToHom mappedEq = eqToHom sourceEq ≫ f := by
      apply CategoryOfElements.ext B
      change f.val ≫ (CategoryOfElements.π B).map
          (eqToHom mappedEq) =
        (CategoryOfElements.π B).map (eqToHom sourceEq) ≫ f.val
      rw [mappedMap, sourceMap]
      exact (Category.comp_id f.val).trans (Category.id_comp f.val).symm
    calc
      _ = F.map (k ≫ eqToHom mappedEq) x.1.2 :=
        (F.map_comp_apply k (eqToHom mappedEq) x.1.2).symm
      _ = F.map (eqToHom sourceEq ≫ f) x.1.2 := by rw [hmorph]
      _ = _ := F.map_comp_apply (eqToHom sourceEq) f x.1.2)

private def counitIso (B : C ⥤ Type w) :
    fromElements B ⋙ toElements B ≅ 𝟭 (B.Elements ⥤ Type w) :=
  NatIso.ofComponents (fun F ↦ totalFiberIso F) (by
    intro F G α
    ext e x
    rcases e with ⟨c, b⟩
    change G.map (eqToHom (elementEq x.2)) (α.app _ x.1.2) =
      α.app ⟨c, b⟩ (F.map (eqToHom (elementEq x.2)) x.1.2)
    exact (α.naturality_apply (eqToHom (elementEq x.2)) x.1.2).symm)

/-- Slices of Type-valued diagrams are diagrams on their categories of elements. -/
def equivalence (B : C ⥤ Type w) : Over B ≌ (B.Elements ⥤ Type w) :=
  CategoryTheory.Equivalence.mk
    (toElements B) (fromElements B) (unitIso B) (counitIso B)

/-- Restriction along the functor on elements induced by `p`. -/
def elementsPrecomp {E B : C ⥤ Type w} (p : E ⟶ B) :
    (B.Elements ⥤ Type w) ⥤ (E.Elements ⥤ Type w) :=
  (Functor.whiskeringLeft E.Elements B.Elements (Type w)).obj
    (CategoryOfElements.map p)

private noncomputable def evaluatedPullbackCone {E B : C ⥤ Type w}
    (p : E ⟶ B) (q : Over B) (c : C) :
    PullbackCone (q.hom.app c) (p.app c) :=
  (PullbackCone.mk (pullback.fst q.hom p) (pullback.snd q.hom p)
    (pullback.condition : _)).map ((evaluation C (Type w)).obj c)

private noncomputable def evaluatedPullbackIsLimit {E B : C ⥤ Type w}
    (p : E ⟶ B) (q : Over B) (c : C) :
    IsLimit (evaluatedPullbackCone p q c) :=
  (PullbackCone.isLimitMapConeEquiv
    (PullbackCone.mk (pullback.fst q.hom p) (pullback.snd q.hom p)
      (pullback.condition : _)) ((evaluation C (Type w)).obj c)).1
    (isLimitOfPreserves ((evaluation C (Type w)).obj c)
      (pullbackIsPullback q.hom p))

private noncomputable def pullbackFiberEquiv {E B : C ⥤ Type w}
    (p : E ⟶ B) (q : Over B) (e : E.Elements) :
    (fiberFunctor ((Over.pullback p).obj q)).obj e ≃
      (fiberFunctor q).obj ((CategoryOfElements.map p).obj e) := by
  let cone := evaluatedPullbackCone p q e.1
  let isLimit := evaluatedPullbackIsLimit p q e.1
  let explicit := PullbackCone.IsLimit.equivPullbackObj isLimit
  exact
    { toFun := fun z ↦
        ⟨cone.fst z.1, by
          have hcondition := ConcreteCategory.congr_hom cone.condition z.1
          exact hcondition.trans (congrArg (p.app e.1) z.2)⟩
      invFun := fun x ↦
        ⟨explicit.symm ⟨⟨x.1, e.2⟩, x.2⟩,
          PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd isLimit _⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        apply explicit.injective
        apply Subtype.ext
        apply Prod.ext
        · exact PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst isLimit _
        · exact (PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd isLimit _).trans z.2.symm
      right_inv := fun x ↦ by
        apply Subtype.ext
        exact PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst isLimit _ }

private noncomputable def pullbackFiberIso {E B : C ⥤ Type w}
    (p : E ⟶ B) (q : Over B) :
    fiberFunctor ((Over.pullback p).obj q) ≅
      (CategoryOfElements.map p) ⋙ fiberFunctor q :=
  NatIso.ofComponents (fun e ↦ (pullbackFiberEquiv p q e).toIso) (by
    intro e e' f
    ext z
    apply Subtype.ext
    exact (pullback.fst q.hom p).naturality_apply f.val z.1)

/-- Under the slice-elements equivalences, pullback is restriction along
the induced functor on categories of elements. -/
noncomputable def pullbackToElementsIso {E B : C ⥤ Type w} (p : E ⟶ B) :
    Over.pullback p ⋙ toElements E ≅ toElements B ⋙ elementsPrecomp p :=
  NatIso.ofComponents (fun q ↦ pullbackFiberIso p q) (by
    intro q r f
    ext e z
    apply Subtype.ext
    have hw : (pullback.fst q.hom p ≫ f.left) ≫ r.hom =
        pullback.snd q.hom p ≫ p := by
      rw [Category.assoc, Over.w f, pullback.condition]
    change (pullback.fst r.hom p).app e.1
        ((pullback.lift (pullback.fst q.hom p ≫ f.left)
          (pullback.snd q.hom p) hw).app e.1 z.1) =
      f.left.app e.1 ((pullback.fst q.hom p).app e.1 z.1)
    have hlift :
        pullback.lift (pullback.fst q.hom p ≫ f.left)
            (pullback.snd q.hom p) hw ≫ pullback.fst r.hom p =
          pullback.fst q.hom p ≫ f.left :=
      pullback.lift_fst
        (pullback.fst q.hom p ≫ f.left) (pullback.snd q.hom p) hw
    exact ConcreteCategory.congr_hom (congr_app hlift e.1) z.1)

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.FunctorToTypesSlice.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.equivalence

/-- info: 'MinervaOrder.FunctorToTypesSlice.pullbackToElementsIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.pullbackToElementsIso

/-- info: 'MinervaOrder.FunctorToTypesSlice.fiberFunctor_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.fiberFunctor_obj

/-- info: 'MinervaOrder.FunctorToTypesSlice.fiberFunctor_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.fiberFunctor_map

/-- info: 'MinervaOrder.FunctorToTypesSlice.fiberNatTrans_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.fiberNatTrans_app

/-- info: 'MinervaOrder.FunctorToTypesSlice.toElements_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.toElements_obj

/-- info: 'MinervaOrder.FunctorToTypesSlice.toElements_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.toElements_map

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalFunctor_obj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalFunctor_obj

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalFunctor_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalFunctor_map

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalProjection_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalProjection_app

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalNatTrans_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalNatTrans_app

/-- info: 'MinervaOrder.FunctorToTypesSlice.fromElements_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.fromElements_obj

/-- info: 'MinervaOrder.FunctorToTypesSlice.fromElements_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.fromElements_map

end FunctorToTypesSlice

end MinervaOrder
