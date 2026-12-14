import MinervaOrder.RestrictedEvidence
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

namespace MinervaOrder.FunctorToTypesSum

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C]

def sum (A B : C ⥤ Type u) : C ⥤ Type u where
  obj c := A.obj c ⊕ B.obj c
  map f := ↾Sum.map (A.map f) (B.map f)
  map_id c := by ext x; cases x <;> simp
  map_comp f g := by ext x; cases x <;> simp

def inl (A B : C ⥤ Type u) : A ⟶ sum A B where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

def inr (A B : C ⥤ Type u) : B ⟶ sum A B where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

def desc {A B F : C ⥤ Type u} (f : A ⟶ F) (g : B ⟶ F) : sum A B ⟶ F where
  app c := ↾Sum.elim (f.app c) (g.app c)
  naturality _ _ k := by
    ext x
    cases x with
    | inl a => exact f.naturality_apply k a
    | inr b => exact g.naturality_apply k b

def homEquiv (A B F : C ⥤ Type u) : (sum A B ⟶ F) ≃ (A ⟶ F) × (B ⟶ F) where
  toFun f := (inl A B ≫ f, inr A B ≫ f)
  invFun p := desc p.1 p.2
  left_inv f := by ext c x; cases x <;> rfl
  right_inv _ := rfl

theorem inl_desc {A B F : C ⥤ Type u} (f : A ⟶ F) (g : B ⟶ F) :
    inl A B ≫ desc f g = f := rfl

theorem inr_desc {A B F : C ⥤ Type u} (f : A ⟶ F) (g : B ⟶ F) :
    inr A B ≫ desc f g = g := rfl

def sumIsColimit (A B : C ⥤ Type u) : IsColimit (BinaryCofan.mk (inl A B) (inr A B)) :=
  BinaryCofan.IsColimit.mk _ desc inl_desc inr_desc (fun f g m hf hg => by
    apply (homEquiv A B _).injective
    exact Prod.ext hf hg)

theorem sum_precomp {D : Type u} [Category.{u} D] (J : D ⥤ C) (A B : C ⥤ Type u) :
    J ⋙ sum A B = sum (J ⋙ A) (J ⋙ B) := rfl

theorem desc_precomp {D : Type u} [Category.{u} D] (J : D ⥤ C)
    {A B F : C ⥤ Type u} (f : A ⟶ F) (g : B ⟶ F) :
    Functor.whiskerLeft J (desc f g) = desc (Functor.whiskerLeft J f) (Functor.whiskerLeft J g) := rfl

def zero : C ⥤ Type u := (Functor.const C).obj PEmpty

theorem zero_precomp {D : Type u} [Category.{u} D] (J : D ⥤ C) :
    J ⋙ zero = (zero : D ⥤ Type u) := rfl

@[implicit_reducible]
def zeroHomUnique (F : C ⥤ Type u) : Unique (zero ⟶ F) where
  default := { app := fun _ => ↾PEmpty.elim, naturality := by intros; ext x; exact x.elim }
  uniq f := by ext c x; exact x.elim

def zeroIsInitial : IsInitial (zero : C ⥤ Type u) :=
  IsInitial.ofUniqueHom (fun F => (zeroHomUnique F).default) (fun F => (zeroHomUnique F).uniq)

variable {Γ : C ⥤ Type u} (A B : Γ.Elements ⥤ Type u)

abbrev leftInclusion : totalFunctor A ⟶ totalFunctor (sum A B) := totalNatTrans (inl A B)
abbrev rightInclusion : totalFunctor B ⟶ totalFunctor (sum A B) := totalNatTrans (inr A B)

private theorem left_injective (c : C) : Function.Injective ((leftInclusion A B).app c) := by
  rintro ⟨γ, a⟩ ⟨δ, b⟩ h
  have base := congrArg Sigma.fst h
  change γ = δ at base
  subst δ
  have same := Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2)
  change a = b at same
  exact congrArg (Sigma.mk γ) same

private theorem right_injective (c : C) : Function.Injective ((rightInclusion A B).app c) := by
  rintro ⟨γ, a⟩ ⟨δ, b⟩ h
  have base := congrArg Sigma.fst h
  change γ = δ at base
  subst δ
  have same := Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)
  change a = b at same
  exact congrArg (Sigma.mk γ) same

private def liftLeft {c d : (totalFunctor A).Elements}
    (f : (CategoryOfElements.map (leftInclusion A B)).obj c ⟶
      (CategoryOfElements.map (leftInclusion A B)).obj d) : c ⟶ d :=
  CategoryOfElements.homMk _ _ f.val (left_injective A B d.1
    (((leftInclusion A B).naturality_apply f.val c.2).trans f.property))

private def liftRight {c d : (totalFunctor B).Elements}
    (f : (CategoryOfElements.map (rightInclusion A B)).obj c ⟶
      (CategoryOfElements.map (rightInclusion A B)).obj d) : c ⟶ d :=
  CategoryOfElements.homMk _ _ f.val (right_injective A B d.1
    (((rightInclusion A B).naturality_apply f.val c.2).trans f.property))

/-- Every arrow stays in one summand, so no cross-branch compatibility is needed. -/
def glue {F G : (totalFunctor (sum A B)).Elements ⥤ Type u}
    (f : CategoryOfElements.map (leftInclusion A B) ⋙ F ⟶
      CategoryOfElements.map (leftInclusion A B) ⋙ G)
    (g : CategoryOfElements.map (rightInclusion A B) ⋙ F ⟶
      CategoryOfElements.map (rightInclusion A B) ⋙ G) : F ⟶ G where
  app c := match c with
    | ⟨w, γ, Sum.inl a⟩ => f.app ⟨w, γ, a⟩
    | ⟨w, γ, Sum.inr b⟩ => g.app ⟨w, γ, b⟩
  naturality c d k := by
    rcases c with ⟨w, γ, a | b⟩ <;> rcases d with ⟨v, δ, a' | b'⟩
    · exact f.naturality (liftLeft A B (c := ⟨w, γ, a⟩) (d := ⟨v, δ, a'⟩) k)
    · have impossible := congrArg (fun x => x.2.isLeft) k.property
      change true = false at impossible
      cases impossible
    · have impossible := congrArg (fun x => x.2.isLeft) k.property
      change false = true at impossible
      cases impossible
    · exact g.naturality (liftRight A B (c := ⟨w, γ, b⟩) (d := ⟨v, δ, b'⟩) k)

def branchHomEquiv (F G : (totalFunctor (sum A B)).Elements ⥤ Type u) :
    (F ⟶ G) ≃
      (CategoryOfElements.map (leftInclusion A B) ⋙ F ⟶
        CategoryOfElements.map (leftInclusion A B) ⋙ G) ×
      (CategoryOfElements.map (rightInclusion A B) ⋙ F ⟶
        CategoryOfElements.map (rightInclusion A B) ⋙ G) where
  toFun f := (Functor.whiskerLeft _ f, Functor.whiskerLeft _ f)
  invFun p := glue A B p.1 p.2
  left_inv f := by ext ⟨w, γ, a | b⟩ x <;> rfl
  right_inv _ := rfl

theorem leftInclusion_reindex {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    leftInclusion (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B) ≫
        RestrictedEvidence.extensionMap θ (sum A B) =
      RestrictedEvidence.extensionMap θ A ≫ leftInclusion A B := rfl

theorem rightInclusion_reindex {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) :
    rightInclusion (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B) ≫
        RestrictedEvidence.extensionMap θ (sum A B) =
      RestrictedEvidence.extensionMap θ B ≫ rightInclusion A B := rfl

@[implicit_reducible]
def emptyBranchHomUnique
    (F G : (totalFunctor (zero : Γ.Elements ⥤ Type u)).Elements ⥤ Type u) : Unique (F ⟶ G) where
  default := { app := fun c => c.2.2.elim, naturality := fun {c} _ => c.2.2.elim }
  uniq f := by ext c; exact c.2.2.elim

end MinervaOrder.FunctorToTypesSum

/-- info: 'MinervaOrder.FunctorToTypesSum.sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.sum

/-- info: 'MinervaOrder.FunctorToTypesSum.inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.inl

/-- info: 'MinervaOrder.FunctorToTypesSum.inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.inr

/-- info: 'MinervaOrder.FunctorToTypesSum.desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.desc

/-- info: 'MinervaOrder.FunctorToTypesSum.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.homEquiv

/-- info: 'MinervaOrder.FunctorToTypesSum.inl_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.inl_desc

/-- info: 'MinervaOrder.FunctorToTypesSum.inr_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.inr_desc

/-- info: 'MinervaOrder.FunctorToTypesSum.sumIsColimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.sumIsColimit

/-- info: 'MinervaOrder.FunctorToTypesSum.sum_precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.sum_precomp

/-- info: 'MinervaOrder.FunctorToTypesSum.desc_precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.desc_precomp

/-- info: 'MinervaOrder.FunctorToTypesSum.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.zero

/-- info: 'MinervaOrder.FunctorToTypesSum.zero_precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.zero_precomp

/-- info: 'MinervaOrder.FunctorToTypesSum.zeroHomUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.zeroHomUnique

/-- info: 'MinervaOrder.FunctorToTypesSum.zeroIsInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.zeroIsInitial

/-- info: 'MinervaOrder.FunctorToTypesSum.leftInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.leftInclusion

/-- info: 'MinervaOrder.FunctorToTypesSum.rightInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.rightInclusion

/-- info: 'MinervaOrder.FunctorToTypesSum.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.glue

/-- info: 'MinervaOrder.FunctorToTypesSum.branchHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.branchHomEquiv

/-- info: 'MinervaOrder.FunctorToTypesSum.leftInclusion_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.leftInclusion_reindex

/-- info: 'MinervaOrder.FunctorToTypesSum.rightInclusion_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.rightInclusion_reindex

/-- info: 'MinervaOrder.FunctorToTypesSum.emptyBranchHomUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesSum.emptyBranchHomUnique
