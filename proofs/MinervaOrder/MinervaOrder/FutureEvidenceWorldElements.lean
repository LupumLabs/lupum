import MinervaOrder.FutureEvidenceUniqueFutureLift

/-!
# World changes on dependent elements

The lifted functor retains the supplied index. Unique future lifts of worlds
give unique future lifts of elements, hence exact restriction of motives.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

def elements (A : C ⥤ Type u) : (J ⋙ A).Elements ⥤ A.Elements where
  obj x := ⟨J.obj x.1, x.2⟩
  map f := CategoryOfElements.homMk _ _ (J.map f.1) f.property
  map_id x := CategoryOfElements.ext _ _ _ (J.map_id x.1)
  map_comp f g := CategoryOfElements.ext _ _ _ (J.map_comp f.1 g.1)

theorem elements_projection (A : C ⥤ Type u) :
    elements J A ⋙ CategoryOfElements.π A = CategoryOfElements.π (J ⋙ A) ⋙ J := rfl

theorem elements_identity (A : C ⥤ Type u) : elements (𝟭 C) A = 𝟭 A.Elements := rfl

theorem elements_comp {E : Type u} [Category.{u} E] (I : E ⥤ D) (A : C ⥤ Type u) :
    elements (I ⋙ J) A = elements I (J ⋙ A) ⋙ elements J A := rfl

theorem elements_uniqueFutureLift (lifts : UniqueFutureLift J) (A : C ⥤ Type u) :
    UniqueFutureLift (elements J A) := by
  intro x
  let first := futureMap (elements J A) x
  let second := futureMap (CategoryOfElements.π A) ((elements J A).obj x)
  have combined : Function.Bijective (second ∘ first) :=
    (lifts x.1).comp (projection_uniqueFutureLift (J ⋙ A) x)
  have outer := projection_uniqueFutureLift A ((elements J A).obj x)
  exact ⟨fun _ _ same => combined.injective (congrArg second same), fun y => by
    obtain ⟨z, same⟩ := combined.surjective (second y)
    exact ⟨z, outer.injective same⟩⟩

theorem elements_exact (lifts : UniqueFutureLift J) (A : C ⥤ Type u) : Exact (elements J A) :=
  (elements_uniqueFutureLift J lifts A).exact _

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.elements

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.elements_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.elements_projection

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.elements_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.elements_identity

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.elements_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.elements_comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.elements_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.elements_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.elements_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.elements_exact
