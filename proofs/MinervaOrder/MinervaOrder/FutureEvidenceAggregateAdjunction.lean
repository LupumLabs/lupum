import MinervaOrder.FutureEvidenceAggregateExistence
import MinervaOrder.FutureEvidenceUniqueFutureLift

/-! Aggregation is left adjoint to full-algebra restriction along a display. -/

namespace MinervaOrder.FutureEvidence.Aggregate

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

noncomputable def displayRestriction : Algebra C ⥤ Algebra A.Elements :=
  WorldLift.restriction (CategoryOfElements.π A)
    (WorldLift.projection_uniqueFutureLift A).exact

variable {A}

private def curry {B : A.Elements ⥤ Type u} {D : C ⥤ Type u}
    (j : totalFunctor B ⟶ D) : B ⟶ CategoryOfElements.π A ⋙ D where
  app x := ↾fun p => j.app x.1 ⟨x.2, p⟩
  naturality := by
    rintro ⟨c, a⟩ ⟨d, b⟩ ⟨f, hf⟩
    dsimp only at f hf
    change A.map f a = b at hf
    subst b
    ext p
    exact j.naturality_apply f ⟨a, p⟩

private def uncurry {B : A.Elements ⥤ Type u} {D : C ⥤ Type u}
    (m : B ⟶ CategoryOfElements.π A ⋙ D) : totalFunctor B ⟶ D where
  app c := ↾fun p => m.app ⟨c, p.1⟩ p.2
  naturality c d f := by
    ext p
    exact m.naturality_apply (liftArrow ⟨c, p.1⟩ f) p.2

set_option backward.isDefEq.respectTransparency false in
private theorem hull_curry {B : A.Elements ⥤ Type u} {D : C ⥤ Type u}
    (j : totalFunctor B ⟶ D) {x : A.Elements} (R : Behavior B x) :
    WorldLift.hullProfile (CategoryOfElements.π A)
      (WorldLift.projection_uniqueFutureLift A).exact.finite (R.map (curry j)) =
        (tag R).map j := by
  apply Behavior.ext_mem
  intro d f y
  rw [WorldLift.mem_hullProfile]
  change y ∈ WorldLift.hull (CategoryOfElements.π A) (R.map (curry j))
    ((CategoryOfElements.π A).map (liftArrow x f)) ↔ _
  rw [WorldLift.hull_map_eq _ (WorldLift.projection_uniqueFutureLift A)]
  change y ∈ (R.map (curry j)).app (liftArrow x f) ↔ _
  rw [Behavior.mem_map, Behavior.mem_map]
  constructor
  · rintro ⟨p, member, rfl⟩
    exact ⟨⟨A.map f x.2, p⟩, (mem_tag R f _).mpr ⟨p, member, rfl⟩, rfl⟩
  · rintro ⟨w, member, same⟩
    obtain ⟨p, hp, rfl⟩ := (mem_tag R f w).mp member
    exact ⟨p, hp, same⟩

/-- The handler law is exactly fullness after restriction along the display. -/
noncomputable def handlerHomEquiv (P : Algebra A.Elements) (Q : Algebra C) :
    DependentHandler P Q ≃ (P ⟶ (displayRestriction A).obj Q) where
  toFun h := {
    f := curry h.j
    h := by
      ext x R
      change Q.a.app x.1 (WorldLift.hullProfile _ _ (R.map (curry h.j))) =
        h.j.app x.1 ⟨x.2, P.a.app x R⟩
      rw [hull_curry, h.full] }
  invFun m := {
    j := uncurry m.f
    full x R := by
      have law := Algebra.hom_action m x R
      change m.f.app x (P.a.app x R) = Q.a.app x.1 (WorldLift.hullProfile _ _ (R.map m.f)) at law
      change m.f.app x (P.a.app x R) = _
      rw [law]
      exact congrArg (Q.a.app x.1) (hull_curry (uncurry m.f) R) }
  left_inv h := by apply DependentHandler.ext; rfl
  right_inv m := by apply Monad.Algebra.Hom.ext; rfl

theorem handlerHomEquiv_natural (P : Algebra A.Elements) {Q Q' : Algebra C}
    (h : DependentHandler P Q) (g : Q ⟶ Q') :
    handlerHomEquiv P Q' (h.comp g) = handlerHomEquiv P Q h ≫ (displayRestriction A).map g := by
  apply Monad.Algebra.Hom.ext
  rfl

noncomputable def canonicalHomEquiv (P : Algebra A.Elements) (Q : Algebra C) :
    ((canonical P).algebra ⟶ Q) ≃ (P ⟶ (displayRestriction A).obj Q) :=
  ((canonical P).homEquiv Q).trans (handlerHomEquiv P Q)

theorem canonicalHomEquiv_natural (P : Algebra A.Elements) (Q Q' : Algebra C)
    (g : Q ⟶ Q') (h : (canonical P).algebra ⟶ Q) :
    canonicalHomEquiv P Q' (h ≫ g) =
      canonicalHomEquiv P Q h ≫ (displayRestriction A).map g := by
  change handlerHomEquiv P Q' ((canonical P).unit.comp (h ≫ g)) = _
  rw [← comp_comp, handlerHomEquiv_natural]
  rfl

noncomputable def functor : Algebra A.Elements ⥤ Algebra C :=
  Adjunction.leftAdjointOfEquiv canonicalHomEquiv canonicalHomEquiv_natural

noncomputable def adjunction : functor (A := A) ⊣ displayRestriction A :=
  Adjunction.adjunctionOfEquivLeft canonicalHomEquiv canonicalHomEquiv_natural

end MinervaOrder.FutureEvidence.Aggregate

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.displayRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.displayRestriction

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.handlerHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.handlerHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.handlerHomEquiv_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.handlerHomEquiv_natural

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.canonicalHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.canonicalHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.canonicalHomEquiv_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.canonicalHomEquiv_natural

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.functor

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.adjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.adjunction
