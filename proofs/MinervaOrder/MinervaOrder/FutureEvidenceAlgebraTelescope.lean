import MinervaOrder.FutureEvidenceAlgebra

/-!
# Native algebras across comprehension reassociation

Reassociation retains every future component before applying the original action.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {D : C ⥤ Type u}
  (B : D.Elements ⥤ Type u)

def flattenContextIso (X : (totalFunctor B).Elements ⥤ Type u) :
    flattenElements B ⋙ diagram X ≅ diagram (flattenElements B ⋙ X) where
  hom := comparison (flattenElements B) X
  inv := Functor.whiskerLeft (flattenElements B)
    (comparison (unflattenElements B) (flattenElements B ⋙ X))
  hom_inv_id := by ext c R; rfl
  inv_hom_id := by ext c R; rfl

def unflattenContextIso (X : B.Elements ⥤ Type u) :
    unflattenElements B ⋙ diagram X ≅ diagram (unflattenElements B ⋙ X) where
  hom := comparison (unflattenElements B) X
  inv := Functor.whiskerLeft (unflattenElements B)
    (comparison (flattenElements B) (unflattenElements B ⋙ X))
  hom_inv_id := by ext c R; rfl
  inv_hom_id := by ext c R; rfl

namespace Algebra

noncomputable def flattenObj (P : Algebra B.Elements) : Algebra (totalFunctor B).Elements where
  A := unflattenElements B ⋙ P.A
  a := (unflattenContextIso B P.A).inv ≫
    Functor.whiskerLeft (unflattenElements B) P.a
  unit := by
    ext c b
    exact action_pure P ((unflattenElements B).obj c) b
  assoc := by
    classical
    ext c R
    change Behavior (diagram (unflattenElements B ⋙ P.A)) c at R
    change P.a.app ((unflattenElements B).obj c)
        (R.join.precompose (flattenElements B) (c := (unflattenElements B).obj c)) =
      P.a.app ((unflattenElements B).obj c)
        ((R.map (Functor.whiskerLeft (unflattenElements B)
          (comparison (flattenElements B) (unflattenElements B ⋙ P.A)) ≫
            Functor.whiskerLeft (unflattenElements B) P.a)).precompose
              (flattenElements B) (c := (unflattenElements B).obj c))
    erw [comparison_multiplication, action_join]
    congr 1
    apply Behavior.ext
    intro d f
    change ((R.app ((flattenElements B).map f)).image _).image _ =
      (R.app ((flattenElements B).map f)).image _
    rw [Finset.image_image]
    rfl

noncomputable def flatten : Algebra B.Elements ⥤ Algebra (totalFunctor B).Elements where
  obj := flattenObj B
  map {P Q} h := {
    f := Functor.whiskerLeft (unflattenElements B) h.f
    h := by
      ext c R
      change Behavior (unflattenElements B ⋙ P.A) c at R
      change Q.a.app ((unflattenElements B).obj c)
          ((R.map (Functor.whiskerLeft (unflattenElements B) h.f)).precompose
            (flattenElements B) (c := (unflattenElements B).obj c)) =
        h.f.app ((unflattenElements B).obj c)
          (P.a.app ((unflattenElements B).obj c)
            (R.precompose (flattenElements B) (c := (unflattenElements B).obj c)))
      rw [hom_action]
      rfl }

noncomputable def unflattenObj (P : Algebra (totalFunctor B).Elements) : Algebra B.Elements where
  A := flattenElements B ⋙ P.A
  a := (flattenContextIso B P.A).inv ≫
    Functor.whiskerLeft (flattenElements B) P.a
  unit := by
    ext c b
    exact action_pure P ((flattenElements B).obj c) b
  assoc := by
    classical
    ext c R
    change Behavior (diagram (flattenElements B ⋙ P.A)) c at R
    change P.a.app ((flattenElements B).obj c)
        (R.join.precompose (unflattenElements B) (c := (flattenElements B).obj c)) =
      P.a.app ((flattenElements B).obj c)
        ((R.map (Functor.whiskerLeft (flattenElements B)
          (comparison (unflattenElements B) (flattenElements B ⋙ P.A)) ≫
            Functor.whiskerLeft (flattenElements B) P.a)).precompose
              (unflattenElements B) (c := (flattenElements B).obj c))
    erw [comparison_multiplication, action_join]
    congr 1
    apply Behavior.ext
    intro d f
    change ((R.app ((unflattenElements B).map f)).image _).image _ =
      (R.app ((unflattenElements B).map f)).image _
    rw [Finset.image_image]
    rfl

noncomputable def unflatten : Algebra (totalFunctor B).Elements ⥤ Algebra B.Elements where
  obj := unflattenObj B
  map {P Q} h := {
    f := Functor.whiskerLeft (flattenElements B) h.f
    h := by
      ext c R
      change Behavior (flattenElements B ⋙ P.A) c at R
      change Q.a.app ((flattenElements B).obj c)
          ((R.map (Functor.whiskerLeft (flattenElements B) h.f)).precompose
            (unflattenElements B) (c := (flattenElements B).obj c)) =
        h.f.app ((flattenElements B).obj c)
          (P.a.app ((flattenElements B).obj c)
            (R.precompose (unflattenElements B) (c := (flattenElements B).obj c)))
      rw [hom_action]
      rfl }

theorem flatten_action (P : Algebra B.Elements) (c : (totalFunctor B).Elements)
    (R : Behavior (unflattenElements B ⋙ P.A) c) :
    ((flatten B).obj P).a.app c R =
      P.a.app ((unflattenElements B).obj c)
        (R.precompose (flattenElements B) (c := (unflattenElements B).obj c)) := rfl

theorem unflatten_action (P : Algebra (totalFunctor B).Elements) (c : B.Elements)
    (R : Behavior (flattenElements B ⋙ P.A) c) :
    ((unflatten B).obj P).a.app c R =
      P.a.app ((flattenElements B).obj c)
        (R.precompose (unflattenElements B) (c := (flattenElements B).obj c)) := rfl

theorem flatten_unflatten : flatten B ⋙ unflatten B = 𝟭 (Algebra B.Elements) := rfl

theorem unflatten_flatten : unflatten B ⋙ flatten B = 𝟭 (Algebra (totalFunctor B).Elements) := rfl

noncomputable def reassociation : Algebra B.Elements ≌ Algebra (totalFunctor B).Elements where
  functor := flatten B
  inverse := unflatten B
  unitIso := eqToIso (flatten_unflatten B).symm
  counitIso := eqToIso (unflatten_flatten B)
  functor_unitIso_comp _ := rfl

end Algebra

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.flattenContextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.flattenContextIso

/-- info: 'MinervaOrder.FutureEvidence.unflattenContextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.unflattenContextIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.flattenObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.flattenObj

/-- info: 'MinervaOrder.FutureEvidence.Algebra.flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.flatten

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unflattenObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unflattenObj

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unflatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unflatten

/-- info: 'MinervaOrder.FutureEvidence.Algebra.flatten_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.flatten_action

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unflatten_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unflatten_action

/-- info: 'MinervaOrder.FutureEvidence.Algebra.flatten_unflatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.flatten_unflatten

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unflatten_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unflatten_flatten

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reassociation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reassociation
