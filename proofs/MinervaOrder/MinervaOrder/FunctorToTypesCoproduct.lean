import MinervaOrder.FunctorToTypesSlice
import MinervaOrder.RestrictedEvidence
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Tagged value coproducts and arbitrary-family branch elimination

The tag is fixed by world movement. This construction works for every small
index type, including the empty type, and hence supplies finite coproducts
without a binary-only restriction on the model contract.
-/

namespace MinervaOrder.FunctorToTypesCoproduct

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {I : Type u}

def coproduct (A : I → C ⥤ Type u) : C ⥤ Type u where
  obj c := Σ i, (A i).obj c
  map f := ↾fun x => ⟨x.1, (A x.1).map f x.2⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Sigma.mk x.1) ((A x.1).map_id_apply c x.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Sigma.mk x.1) ((A x.1).map_comp_apply f g x.2)

def inclusion (A : I → C ⥤ Type u) (i : I) : A i ⟶ coproduct A where
  app _ := ↾fun a => ⟨i, a⟩
  naturality _ _ _ := rfl

def desc {A : I → C ⥤ Type u} {Z : C ⥤ Type u} (f : ∀ i, A i ⟶ Z) : coproduct A ⟶ Z where
  app c := ↾fun x => (f x.1).app c x.2
  naturality c d k := by ext ⟨i, a⟩; exact (f i).naturality_apply k a

theorem inclusion_desc {A : I → C ⥤ Type u} {Z : C ⥤ Type u}
    (f : ∀ i, A i ⟶ Z) (i : I) : inclusion A i ≫ desc f = f i := rfl

theorem hom_ext {A : I → C ⥤ Type u} {Z : C ⥤ Type u}
    {f g : coproduct A ⟶ Z} (h : ∀ i, inclusion A i ≫ f = inclusion A i ≫ g) : f = g := by
  ext c ⟨i, a⟩
  exact congrArg (fun k => k.app c a) (h i)

def coproductIsColimit (A : I → C ⥤ Type u) :
    IsColimit (Cofan.mk (coproduct A) (inclusion A)) :=
  Cofan.IsColimit.mk _ (fun s => desc (fun i => s.ι.app ⟨i⟩))
    (fun _ i => inclusion_desc _ i)
    (fun _ _ h => hom_ext (fun i => (h i).trans (inclusion_desc _ i).symm))

variable {Γ : C ⥤ Type u} (A : I → Γ.Elements ⥤ Type u)

abbrev branch (i : I) : totalFunctor (A i) ⟶ totalFunctor (coproduct A) :=
  totalNatTrans (inclusion A i)

private theorem branch_injective (i : I) (c : C) : Function.Injective ((branch A i).app c) := by
  rintro ⟨γ, a⟩ ⟨δ, b⟩ h
  have base := congrArg Sigma.fst h
  change γ = δ at base
  subst δ
  have same := eq_of_heq (Sigma.mk.inj h).2
  have payload := eq_of_heq (Sigma.mk.inj same).2
  change a = b at payload
  exact congrArg (Sigma.mk γ) payload

private def liftBranch (i : I) {c d : (totalFunctor (A i)).Elements}
    (f : (CategoryOfElements.map (branch A i)).obj c ⟶
      (CategoryOfElements.map (branch A i)).obj d) : c ⟶ d :=
  CategoryOfElements.homMk _ _ f.val (branch_injective A i d.1
    (((branch A i).naturality_apply f.val c.2).trans f.property))

def glue {F G : (totalFunctor (coproduct A)).Elements ⥤ Type u}
    (f : ∀ i, CategoryOfElements.map (branch A i) ⋙ F ⟶
      CategoryOfElements.map (branch A i) ⋙ G) : F ⟶ G where
  app c := match c with
    | ⟨w, γ, ⟨i, a⟩⟩ => (f i).app ⟨w, γ, a⟩
  naturality c d k := by
    rcases c with ⟨w, γ, i, a⟩
    rcases d with ⟨v, δ, j, b⟩
    have tag := congrArg (fun x => x.2.1) k.property
    change i = j at tag
    subst j
    exact (f i).naturality (liftBranch A i (c := ⟨w, γ, a⟩) (d := ⟨v, δ, b⟩) k)

def branchHomEquiv (F G : (totalFunctor (coproduct A)).Elements ⥤ Type u) :
    (F ⟶ G) ≃ (∀ i, CategoryOfElements.map (branch A i) ⋙ F ⟶
      CategoryOfElements.map (branch A i) ⋙ G) where
  toFun f i := Functor.whiskerLeft _ f
  invFun := glue A
  left_inv f := by ext ⟨w, γ, i, a⟩ x; rfl
  right_inv _ := rfl

theorem branch_reindex {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ) (i : I) :
    branch (fun j => RestrictedEvidence.reindex θ (A j)) i ≫
        RestrictedEvidence.extensionMap θ (coproduct A) =
      RestrictedEvidence.extensionMap θ (A i) ≫ branch A i := rfl

end MinervaOrder.FunctorToTypesCoproduct

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.coproduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.coproduct

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.inclusion

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.desc

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.inclusion_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.inclusion_desc

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.hom_ext

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.coproductIsColimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.coproductIsColimit

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.branch

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.glue

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.branchHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.branchHomEquiv

/-- info: 'MinervaOrder.FunctorToTypesCoproduct.branch_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesCoproduct.branch_reindex
