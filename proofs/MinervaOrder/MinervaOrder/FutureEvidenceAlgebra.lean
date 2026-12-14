import MinervaOrder.FutureEvidenceIndexed
import Mathlib.CategoryTheory.Monad.Algebra

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

abbrev Algebra (C : Type u) [Category.{u} C] := Monad.Algebra (monad (C := C))

namespace Algebra

variable {C : Type u} [Category.{u} C]

theorem action_pure (X : Algebra C) (c : C) (b : X.A.obj c) :
    X.a.app c (Behavior.pure b) = b :=
  congrArg (fun α => α.app c b) X.unit

theorem action_join (X : Algebra C) (c : C) (R : Behavior (diagram X.A) c) :
    X.a.app c R.join = X.a.app c (R.map X.a) :=
  congrArg (fun α => α.app c R) X.assoc

theorem hom_action {X Y : Algebra C} (f : X ⟶ Y) (c : C) (R : Behavior X.A c) :
    f.f.app c (X.a.app c R) = Y.a.app c (R.map f.f) :=
  (congrArg (fun α => α.app c R) f.h).symm

/-- This is Mathlib's adjunction on actual algebra homomorphisms. -/
noncomputable def homEquiv (B : C ⥤ Type u) (X : Algebra C) :
    ((monad.free).obj B ⟶ X) ≃ (B ⟶ X.A) :=
  monad.adj.homEquiv B X

theorem homEquiv_apply (B : C ⥤ Type u) (X : Algebra C) (f : monad.free.obj B ⟶ X) :
    homEquiv B X f = unit B ≫ f.f := rfl

theorem homEquiv_symm_apply (B : C ⥤ Type u) (X : Algebra C) (f : B ⟶ X.A) :
    ((homEquiv B X).symm f).f = map f ≫ X.a := by
  simp only [homEquiv, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem adjunction_unit (B : C ⥤ Type u) :
    monad.adj.unit.app B = unit B := rfl

theorem adjunction_counit (X : Algebra C) :
    (monad.adj.counit.app X).f = X.a := by
  simp

theorem free_triangle (B : C ⥤ Type u) :
    monad.free.map (monad.adj.unit.app B) ≫ monad.adj.counit.app (monad.free.obj B) =
      𝟙 (monad.free.obj B) :=
  monad.adj.left_triangle_components B

theorem forget_triangle (X : Algebra C) :
    monad.adj.unit.app X.A ≫ monad.forget.map (monad.adj.counit.app X) = 𝟙 X.A :=
  monad.adj.right_triangle_components X

variable {D E : C ⥤ Type u} (θ : D ⟶ E)

/-- Reconstruct the target future profile before applying its algebra action. -/
noncomputable def reindexObj (X : Algebra E.Elements) : Algebra D.Elements where
  A := CategoryOfElements.map θ ⋙ X.A
  a := (contextIso θ X.A).inv ≫ Functor.whiskerLeft (CategoryOfElements.map θ) X.a
  unit := by
    ext c b
    change X.A.obj ((CategoryOfElements.map θ).obj c) at b
    change X.a.app _ ((Behavior.pure (B := CategoryOfElements.map θ ⋙ X.A) b).extendContext θ) = b
    rw [Behavior.extendContext_pure, action_pure]
  assoc := by
    ext c R
    change Behavior (diagram (CategoryOfElements.map θ ⋙ X.A)) c at R
    change X.a.app _ (R.join.extendContext θ) =
      X.a.app _ ((R.map ((contextIso θ X.A).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) X.a)).extendContext θ)
    have maps := congrArg (fun α => α.app c R)
      (functor.map_comp (contextIso θ X.A).inv (Functor.whiskerLeft (CategoryOfElements.map θ) X.a))
    change R.map ((contextIso θ X.A).inv ≫ Functor.whiskerLeft (CategoryOfElements.map θ) X.a) =
      (R.map (contextIso θ X.A).inv).map (Functor.whiskerLeft (CategoryOfElements.map θ) X.a) at maps
    rw [maps, Behavior.extendContext_map, Behavior.extendContext_join, action_join]
    rfl

noncomputable def reindex : Algebra E.Elements ⥤ Algebra D.Elements where
  obj := reindexObj θ
  map {X Y} f := {
    f := Functor.whiskerLeft (CategoryOfElements.map θ) f.f
    h := by
      ext c R
      change Behavior (CategoryOfElements.map θ ⋙ X.A) c at R
      change Y.a.app _ ((R.map (Functor.whiskerLeft (CategoryOfElements.map θ) f.f)).extendContext θ) =
        f.f.app _ (X.a.app _ (R.extendContext θ))
      rw [Behavior.extendContext_map, hom_action]
  }

theorem reindex_action (X : Algebra E.Elements) (c : D.Elements)
    (R : Behavior (CategoryOfElements.map θ ⋙ X.A) c) :
    ((reindex θ).obj X).a.app c R =
      X.a.app ((CategoryOfElements.map θ).obj c) (R.extendContext θ) := rfl

theorem reindex_forget :
    reindex θ ⋙ monad.forget = monad.forget ⋙ elementsPrecomp θ := rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def reindexIdentity : reindex (𝟙 D) ≅ 𝟭 (Algebra D.Elements) :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl X.A) (by
    change monad.map (𝟙 X.A) ≫ X.a = ((reindex (𝟙 D)).obj X).a ≫ 𝟙 X.A
    rw [monad.toFunctor.map_id, Category.id_comp]
    ext c R
    change Behavior X.A c at R
    change X.a.app c R = X.a.app c (R.extendContext (𝟙 D))
    rw [Behavior.extendContext_identity])) (by
      intro X Y f
      apply Monad.Algebra.Hom.ext
      ext c b
      rfl)

set_option backward.isDefEq.respectTransparency false in
noncomputable def reindexComposition {F : C ⥤ Type u} (ρ : E ⟶ F) :
    reindex (θ ≫ ρ) ≅ reindex ρ ⋙ reindex θ :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ ((reindex ρ ⋙ reindex θ).obj X).a =
      ((reindex (θ ≫ ρ)).obj X).a ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext c R
    change Behavior (CategoryOfElements.map (θ ≫ ρ) ⋙ X.A) c at R
    change X.a.app _ ((R.extendContext θ (B := CategoryOfElements.map ρ ⋙ X.A)).extendContext ρ) =
      X.a.app _ (R.extendContext (θ ≫ ρ))
    rw [Behavior.extendContext_composition]
    rfl)) (by
      intro X Y f
      apply Monad.Algebra.Hom.ext
      ext c b
      rfl)

theorem reindex_identity_left (X : Algebra E.Elements) :
    (reindexComposition (𝟙 D) θ).hom.app X ≫
        reindexIdentity.hom.app ((reindex θ).obj X) =
      𝟙 ((reindex θ).obj X) := by
  apply Monad.Algebra.Hom.ext
  ext c b
  rfl

theorem reindex_identity_right (X : Algebra E.Elements) :
    (reindexComposition θ (𝟙 E)).hom.app X ≫
        (reindex θ).map (reindexIdentity.hom.app X) =
      𝟙 ((reindex θ).obj X) := by
  apply Monad.Algebra.Hom.ext
  ext c b
  rfl

theorem reindex_associativity {F G : C ⥤ Type u} (ρ : E ⟶ F) (σ : F ⟶ G)
    (X : Algebra G.Elements) :
    (reindexComposition θ (ρ ≫ σ)).hom.app X ≫
        (reindex θ).map ((reindexComposition ρ σ).hom.app X) =
      (reindexComposition (θ ≫ ρ) σ).hom.app X ≫
        (reindexComposition θ ρ).hom.app ((reindex σ).obj X) := by
  apply Monad.Algebra.Hom.ext
  ext c b
  rfl

/-- The context comparison is an isomorphism of free algebras, not just their carriers. -/
noncomputable def freeReindex :
    monad.free ⋙ reindex θ ≅ elementsPrecomp θ ⋙ monad.free :=
  NatIso.ofComponents (fun B => Monad.Algebra.isoMk (contextIso θ B) (by
    ext c R
    change Behavior (CategoryOfElements.map θ ⋙ diagram B) c at R
    change (R.map (contextIso θ B).hom).join =
      ((R.extendContext θ).join).precompose (CategoryOfElements.map θ)
    rw [comparison_multiplication, Behavior.precompose_extendContext]
    rfl)) (by
      intro B F β
      apply Monad.Algebra.Hom.ext
      exact contextIso_natural θ β)

theorem freeReindex_hom (B : E.Elements ⥤ Type u) :
    ((freeReindex θ).hom.app B).f = (contextIso θ B).hom := rfl

theorem freeReindex_inv (B : E.Elements ⥤ Type u) :
    ((freeReindex θ).inv.app B).f = (contextIso θ B).inv := rfl

theorem freeReindex_identity (B : D.Elements ⥤ Type u) :
    (freeReindex (𝟙 D)).hom.app B = reindexIdentity.hom.app (monad.free.obj B) := by
  apply Monad.Algebra.Hom.ext
  ext c R
  exact contextIso_identity B c R

theorem freeReindex_composition {F : C ⥤ Type u} (ρ : E ⟶ F)
    (B : F.Elements ⥤ Type u) :
    (freeReindex (θ ≫ ρ)).hom.app B =
      (reindexComposition θ ρ).hom.app (monad.free.obj B) ≫
        (reindex θ).map ((freeReindex ρ).hom.app B) ≫
        (freeReindex θ).hom.app (CategoryOfElements.map ρ ⋙ B) := by
  apply Monad.Algebra.Hom.ext
  ext c R
  exact contextIso_composition θ ρ B c R

/-- Generator agreement determines maps on every native input of a reindexed free algebra. -/
theorem reindex_free_hom_ext (B : E.Elements ⥤ Type u) {X : Algebra D.Elements}
    (f g : (reindex θ).obj (monad.free.obj B) ⟶ X)
    (same : ∀ (c : D.Elements) (b : B.obj ((CategoryOfElements.map θ).obj c)),
      f.f.app c (Behavior.pure b) = g.f.app c (Behavior.pure b)) : f = g := by
  apply (cancel_epi ((freeReindex θ).inv.app B)).mp
  apply (homEquiv (CategoryOfElements.map θ ⋙ B) X).injective
  ext c b
  change f.f.app c ((Behavior.pure (B := CategoryOfElements.map θ ⋙ B) b).extendContext θ) =
    g.f.app c ((Behavior.pure (B := CategoryOfElements.map θ ⋙ B) b).extendContext θ)
  rw [Behavior.extendContext_pure]
  exact same c b

theorem reindex_free_eqToHom_pure {θ ρ : D ⟶ E} (same : θ = ρ)
    (B : E.Elements ⥤ Type u) (c : D.Elements)
    (b : B.obj ((CategoryOfElements.map θ).obj c)) :
    (eqToHom (congrArg (fun f => (reindex f).obj (monad.free.obj B)) same)).f.app c
        (Behavior.pure b) =
      Behavior.pure (B := B)
        ((eqToHom (congrArg (fun f => CategoryOfElements.map f ⋙ B) same)).app c b) := by
  subst same
  rfl

theorem homEquiv_reindex (B : E.Elements ⥤ Type u) (X : Algebra E.Elements)
    (f : monad.free.obj B ⟶ X) :
    homEquiv (CategoryOfElements.map θ ⋙ B) ((reindex θ).obj X)
        ((freeReindex θ).inv.app B ≫ (reindex θ).map f) =
      Functor.whiskerLeft (CategoryOfElements.map θ) (homEquiv B X f) := by
  ext c b
  change B.obj ((CategoryOfElements.map θ).obj c) at b
  change f.f.app _ ((Behavior.pure (B := CategoryOfElements.map θ ⋙ B) b).extendContext θ) =
    f.f.app _ (Behavior.pure b)
  rw [Behavior.extendContext_pure]

set_option backward.isDefEq.respectTransparency false in
theorem homEquiv_symm_reindex (B : E.Elements ⥤ Type u) (X : Algebra E.Elements)
    (f : B ⟶ X.A) :
    (homEquiv (CategoryOfElements.map θ ⋙ B) ((reindex θ).obj X)).symm
        (Functor.whiskerLeft (CategoryOfElements.map θ) f) =
      (freeReindex θ).inv.app B ≫ (reindex θ).map ((homEquiv B X).symm f) := by
  apply (homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  simpa only [Equiv.apply_symm_apply] using
    (homEquiv_reindex θ B X ((homEquiv B X).symm f)).symm

theorem adjunction_unit_reindex (B : E.Elements ⥤ Type u) :
    Functor.whiskerLeft (CategoryOfElements.map θ) (monad.adj.unit.app B) ≫
        ((freeReindex θ).hom.app B).f =
      monad.adj.unit.app (CategoryOfElements.map θ ⋙ B) := by
  ext c b
  rfl

theorem adjunction_counit_reindex (X : Algebra E.Elements) :
    (freeReindex θ).inv.app X.A ≫ (reindex θ).map (monad.adj.counit.app X) =
      monad.adj.counit.app ((reindex θ).obj X) := by
  apply Monad.Algebra.Hom.ext
  change (contextIso θ X.A).inv ≫
      Functor.whiskerLeft (CategoryOfElements.map θ) (monad.adj.counit.app X).f =
    (monad.adj.counit.app ((reindex θ).obj X)).f
  rw [adjunction_counit, adjunction_counit]
  rfl

end Algebra

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Algebra.action_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.action_pure

/-- info: 'MinervaOrder.FutureEvidence.Algebra.action_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.action_join

/-- info: 'MinervaOrder.FutureEvidence.Algebra.hom_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.hom_action

/-- info: 'MinervaOrder.FutureEvidence.Algebra.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.homEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.homEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.homEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.homEquiv_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.homEquiv_symm_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.adjunction_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.adjunction_unit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.adjunction_counit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.adjunction_counit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.free_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.free_triangle

/-- info: 'MinervaOrder.FutureEvidence.Algebra.forget_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.forget_triangle

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindexObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindexObj

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_action

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_forget

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindexIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindexIdentity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindexComposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindexComposition

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_identity_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_identity_left

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_identity_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_identity_right

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_associativity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_associativity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.freeReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.freeReindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.freeReindex_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.freeReindex_hom

/-- info: 'MinervaOrder.FutureEvidence.Algebra.freeReindex_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.freeReindex_inv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.freeReindex_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.freeReindex_identity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.freeReindex_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.freeReindex_composition

/-- info: 'MinervaOrder.FutureEvidence.Algebra.homEquiv_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.homEquiv_reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.homEquiv_symm_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.homEquiv_symm_reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.adjunction_unit_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.adjunction_unit_reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.adjunction_counit_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.adjunction_counit_reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_free_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_free_hom_ext

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindex_free_eqToHom_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindex_free_eqToHom_pure
