import MinervaOrder.FunctorToTypesSlice

namespace MinervaOrder.FunctorToTypesSlice

open CategoryTheory

universe u v w

variable {C' : Type u} [Category.{v} C']

/-- Lift a base functor and its fiber map together. -/
def elementsLift {C : Type u} [Category.{v} C] (J : C' ⥤ C)
    {A : C ⥤ Type w} {B : C' ⥤ Type w} (α : B ⟶ J ⋙ A) :
    B.Elements ⥤ A.Elements where
  obj x := ⟨J.obj x.1, α.app x.1 x.2⟩
  map {x y} f := CategoryOfElements.homMk _ _ (J.map f.val) (by
    exact (α.naturality_apply f.val x.2).symm.trans (congrArg (α.app y.1) f.property))
  map_id _ := by ext; exact J.map_id _
  map_comp _ _ := by ext; exact J.map_comp _ _

theorem elementsLift_projection {C : Type u} [Category.{v} C] (J : C' ⥤ C)
    {A : C ⥤ Type w} {B : C' ⥤ Type w} (α : B ⟶ J ⋙ A) :
    elementsLift J α ⋙ CategoryOfElements.π A = CategoryOfElements.π B ⋙ J := rfl

theorem elementsLift_identity {A : C' ⥤ Type w} :
    elementsLift (𝟭 C') (𝟙 A) = 𝟭 A.Elements := rfl

theorem elementsLift_composition {C C'' : Type u} [Category.{v} C] [Category.{v} C'']
    (J : C' ⥤ C) (K : C'' ⥤ C') {A : C ⥤ Type w} {B : C' ⥤ Type w}
    {B' : C'' ⥤ Type w} (α : B ⟶ J ⋙ A) (β : B' ⟶ K ⋙ B) :
    elementsLift (K ⋙ J) (β ≫ Functor.whiskerLeft K α) =
      elementsLift K β ⋙ elementsLift J α := rfl

variable {C : Type u} [Category.{v} C] {D : C ⥤ Type w}

private theorem elementMap_heq {A : C ⥤ Type w} (Θ : A.Elements ⥤ Type w)
    {c d : C} {a : A.obj c} {b b' : A.obj d} (f : c ⟶ d)
    (h : A.map f a = b) (h' : A.map f a = b') (δ : Θ.obj ⟨c, a⟩) :
    HEq (Θ.map (CategoryOfElements.homMk ⟨c, a⟩ ⟨d, b⟩ f h) δ)
      (Θ.map (CategoryOfElements.homMk ⟨c, a⟩ ⟨d, b'⟩ f h') δ) := by
  subst b
  subst b'
  rfl

/-- The total lift retains the dependent payload over its mapped base. -/
def totalLift (J : C' ⥤ C) {A : C ⥤ Type w} {B : C' ⥤ Type w}
    (α : B ⟶ J ⋙ A) (Θ : A.Elements ⥤ Type w) :
    totalFunctor (elementsLift J α ⋙ Θ) ⟶ J ⋙ totalFunctor Θ where
  app c := ↾fun x => ⟨α.app c x.1, x.2⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    change (⟨α.app d (B.map f x.1), _⟩ : Σ a, Θ.obj ⟨J.obj d, a⟩) =
      ⟨A.map (J.map f) (α.app c x.1), _⟩
    exact Sigma.ext (α.naturality_apply f x.1)
      (elementMap_heq Θ (J.map f) _ _ x.2)

theorem totalLift_projection (J : C' ⥤ C) {A : C ⥤ Type w} {B : C' ⥤ Type w}
    (α : B ⟶ J ⋙ A) (Θ : A.Elements ⥤ Type w) :
    totalLift J α Θ ≫ Functor.whiskerLeft J (totalProjection Θ) =
      totalProjection (elementsLift J α ⋙ Θ) ≫ α := rfl

theorem totalLift_identity {A : C ⥤ Type w} (Θ : A.Elements ⥤ Type w) :
    totalLift (𝟭 C) (𝟙 A) Θ = 𝟙 (totalFunctor Θ) := rfl

theorem totalLift_composition {C'' : Type u} [Category.{v} C'']
    (J : C' ⥤ C) (K : C'' ⥤ C') {A : C ⥤ Type w} {B : C' ⥤ Type w}
    {B' : C'' ⥤ Type w} (α : B ⟶ J ⋙ A) (β : B' ⟶ K ⋙ B)
    (Θ : A.Elements ⥤ Type w) :
    totalLift (K ⋙ J) (β ≫ Functor.whiskerLeft K α) Θ =
      totalLift K β (elementsLift J α ⋙ Θ) ≫ Functor.whiskerLeft K (totalLift J α Θ) := rfl

/-- Reassociate an extended context without changing its world or either payload. -/
def flattenElements (B : D.Elements ⥤ Type w) :
    B.Elements ⥤ (totalFunctor B).Elements where
  obj x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  map {s t} f := CategoryOfElements.homMk _ _ f.val.val (by
    rcases s with ⟨⟨s, d⟩, b⟩
    rcases t with ⟨⟨t, e⟩, c⟩
    rcases f with ⟨⟨f, hd⟩, hb⟩
    change s ⟶ t at f
    change D.map f d = e at hd
    subst e
    exact Sigma.ext rfl (heq_of_eq hb))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def unflattenElements (B : D.Elements ⥤ Type w) :
    (totalFunctor B).Elements ⥤ B.Elements where
  obj x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  map {s t} f := CategoryOfElements.homMk _ _
      (CategoryOfElements.homMk _ _ f.val (congrArg Sigma.fst f.property)) (by
    rcases s with ⟨s, d, b⟩
    rcases t with ⟨t, e, c⟩
    rcases f with ⟨f, h⟩
    change s ⟶ t at f
    have hd : D.map f d = e := congrArg Sigma.fst h
    subst e
    exact eq_of_heq (Sigma.mk.inj h).2)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def elementsAssociator (B : D.Elements ⥤ Type w) :
    B.Elements ≌ (totalFunctor B).Elements where
  functor := flattenElements B
  inverse := unflattenElements B
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    ext
    change f.val.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val.val
    simp)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    ext
    change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val
    simp)
  functor_unitIso_comp X := by
    change (flattenElements B).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    rw [(flattenElements B).map_id, Category.id_comp]

end MinervaOrder.FunctorToTypesSlice

/-- info: 'MinervaOrder.FunctorToTypesSlice.flattenElements' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.flattenElements

/-- info: 'MinervaOrder.FunctorToTypesSlice.unflattenElements' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.unflattenElements

/-- info: 'MinervaOrder.FunctorToTypesSlice.elementsAssociator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.elementsAssociator

/-- info: 'MinervaOrder.FunctorToTypesSlice.elementsLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.elementsLift

/-- info: 'MinervaOrder.FunctorToTypesSlice.elementsLift_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.elementsLift_projection

/-- info: 'MinervaOrder.FunctorToTypesSlice.elementsLift_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.elementsLift_identity

/-- info: 'MinervaOrder.FunctorToTypesSlice.elementsLift_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.elementsLift_composition

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalLift

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalLift_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalLift_projection

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalLift_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalLift_identity

/-- info: 'MinervaOrder.FunctorToTypesSlice.totalLift_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSlice.totalLift_composition
