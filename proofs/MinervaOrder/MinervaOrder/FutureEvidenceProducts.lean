import MinervaOrder.FutureEvidenceAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{u} C] {I : Type u}

private def productCarrier (X : I → Algebra C) : C ⥤ Type u where
  obj c := ∀ i, (X i).A.obj c
  map f := ↾fun b i => (X i).A.map f (b i)
  map_id c := by
    ext b i
    exact (X i).A.map_id_apply c (b i)
  map_comp f g := by
    ext b i
    exact (X i).A.map_comp_apply f g (b i)

private def carrierProjection (X : I → Algebra C) (i : I) : productCarrier X ⟶ (X i).A where
  app _ := ↾fun b => b i
  naturality _ _ _ := rfl

private noncomputable def productAction (X : I → Algebra C) :
    diagram (productCarrier X) ⟶ productCarrier X where
  app c := ↾fun R i => (X i).a.app c (R.map (carrierProjection X i))
  naturality c d f := by
    ext R
    funext i
    exact (X i).a.naturality_apply f (R.map (carrierProjection X i))

/-- Each coordinate applies its algebra action to the projected future profile. -/
noncomputable def product (X : I → Algebra C) : Algebra C where
  A := productCarrier X
  a := productAction X
  unit := by
    ext c b
    funext i
    change (productCarrier X).obj c at b
    change (X i).a.app c ((Behavior.pure b).map (carrierProjection X i)) = b i
    have natural := congrArg (fun α => α.app c b) (unit_natural (carrierProjection X i))
    change Behavior.pure (b i) = (Behavior.pure b).map (carrierProjection X i) at natural
    rw [← natural, action_pure]
  assoc := by
    ext c R
    funext i
    change Behavior (diagram (productCarrier X)) c at R
    change (X i).a.app c (R.join.map (carrierProjection X i)) =
      (X i).a.app c ((R.map (productAction X)).map (carrierProjection X i))
    have natural := congrArg (fun α => α.app c R) (multiplication_natural (carrierProjection X i))
    change (R.map (map (carrierProjection X i))).join = R.join.map (carrierProjection X i) at natural
    rw [← natural, action_join]
    have left := congrArg (fun α => α.app c R)
      (functor.map_comp (map (carrierProjection X i)) (X i).a)
    have right := congrArg (fun α => α.app c R)
      (functor.map_comp (productAction X) (carrierProjection X i))
    change R.map (map (carrierProjection X i) ≫ (X i).a) =
      (R.map (map (carrierProjection X i))).map (X i).a at left
    change R.map (productAction X ≫ carrierProjection X i) =
      (R.map (productAction X)).map (carrierProjection X i) at right
    rw [← left, ← right]
    rfl

noncomputable def productProjection (X : I → Algebra C) (i : I) : product X ⟶ X i where
  f := carrierProjection X i
  h := rfl

private def carrierLift {X : I → Algebra C} {Y : Algebra C}
    (f : ∀ i, Y ⟶ X i) : Y.A ⟶ productCarrier X where
  app c := ↾fun b i => (f i).f.app c b
  naturality c d g := by
    ext b
    funext i
    exact (f i).f.naturality_apply g b

noncomputable def productLift {X : I → Algebra C} {Y : Algebra C}
    (f : ∀ i, Y ⟶ X i) : Y ⟶ product X where
  f := carrierLift f
  h := by
    ext c R
    funext i
    change Behavior Y.A c at R
    change (X i).a.app c ((R.map (carrierLift f)).map (carrierProjection X i)) =
      (f i).f.app c (Y.a.app c R)
    rw [hom_action]
    have composed := congrArg (fun α => α.app c R)
      (functor.map_comp (carrierLift f) (carrierProjection X i))
    change R.map (carrierLift f ≫ carrierProjection X i) =
      (R.map (carrierLift f)).map (carrierProjection X i) at composed
    rw [← composed]
    rfl

theorem productLift_projection {X : I → Algebra C} {Y : Algebra C} (f : ∀ i, Y ⟶ X i) (i : I) :
    productLift f ≫ productProjection X i = f i := rfl

theorem product_hom_ext {X : I → Algebra C} {Y : Algebra C} (f g : Y ⟶ product X)
    (h : ∀ i, f ≫ productProjection X i = g ≫ productProjection X i) : f = g := by
  apply Monad.Algebra.Hom.ext
  ext c b
  funext i
  exact congrArg (fun k => k.f.app c b) (h i)

noncomputable def productHomEquiv (X : I → Algebra C) (Y : Algebra C) :
    (Y ⟶ product X) ≃ (∀ i, Y ⟶ X i) where
  toFun f i := f ≫ productProjection X i
  invFun := productLift
  left_inv _ := product_hom_ext _ _ (fun i => productLift_projection _ i)
  right_inv _ := rfl

noncomputable def productIsLimit (X : I → Algebra C) :
    IsLimit (Fan.mk (product X) (productProjection X)) :=
  Fan.IsLimit.mk _ (fun s => productLift (fun i => s.π.app ⟨i⟩))
    (fun _ i => productLift_projection _ i)
    (fun _ f h => product_hom_ext f _ (fun i => (h i).trans (productLift_projection _ i).symm))

noncomputable def terminal : Algebra C := product (fun i : PEmpty.{u + 1} => i.elim)

noncomputable def terminalIsTerminal : IsTerminal (terminal (C := C)) :=
  IsTerminal.ofUniqueHom (fun _ => productLift (fun i : PEmpty.{u + 1} => i.elim))
    (fun _ f => product_hom_ext f _ (fun i : PEmpty.{u + 1} => i.elim))

variable {D E : C ⥤ Type u} (θ : D ⟶ E)

set_option backward.isDefEq.respectTransparency false in
noncomputable def productReindex (X : I → Algebra E.Elements) :
    (reindex θ).obj (product X) ≅ product (fun i => (reindex θ).obj (X i)) :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ (product (fun i => (reindex θ).obj (X i))).a =
      ((reindex θ).obj (product X)).a ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp]
    ext c R
    funext i
    change Behavior (CategoryOfElements.map θ ⋙ productCarrier X) c at R
    change (X i).a.app _ ((R.map (Functor.whiskerLeft (CategoryOfElements.map θ)
        (carrierProjection X i))).extendContext θ) =
      (X i).a.app _ ((R.extendContext θ).map (carrierProjection X i))
    rw [Behavior.extendContext_map])

theorem productReindex_projection (X : I → Algebra E.Elements) (i : I) :
    (productReindex θ X).hom ≫ productProjection (fun j => (reindex θ).obj (X j)) i =
      (reindex θ).map (productProjection X i) := rfl

theorem productReindex_lift {X : I → Algebra E.Elements} {Y : Algebra E.Elements}
    (f : ∀ i, Y ⟶ X i) :
    (reindex θ).map (productLift f) ≫ (productReindex θ X).hom =
      productLift (fun i => (reindex θ).map (f i)) := rfl

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.product

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productProjection

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productLift

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productLift_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productLift_projection

/-- info: 'MinervaOrder.FutureEvidence.Algebra.product_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.product_hom_ext

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productIsLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productIsLimit

/-- info: 'MinervaOrder.FutureEvidence.Algebra.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.terminal

/-- info: 'MinervaOrder.FutureEvidence.Algebra.terminalIsTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.terminalIsTerminal

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productReindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productReindex_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productReindex_projection

/-- info: 'MinervaOrder.FutureEvidence.Algebra.productReindex_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.productReindex_lift
