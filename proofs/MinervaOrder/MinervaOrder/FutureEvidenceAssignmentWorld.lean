import MinervaOrder.FutureEvidenceAssignmentBase
import MinervaOrder.FutureEvidenceUniqueFutureLift

/-! Unique future lifts reconstruct assignments at every supported future witness. -/

namespace MinervaOrder.FutureEvidence.Assignment

open CategoryTheory WorldLift FunctorToTypesSlice

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  (J : D ⥤ C) (lifts : UniqueFutureLift J) {A : C ⥤ Type u} {d : D}
  {R : Behavior A (J.obj d)}

private noncomputable def readsEquiv (R : Behavior A (J.obj d)) :
    (Σ p : Σ e : D, d ⟶ e, {a : A.obj (J.obj p.1) // a ∈ R.app (J.map p.2)}) ≃
      (Σ p : Σ c : C, J.obj d ⟶ c, {a : A.obj p.1 // a ∈ R.app p.2}) :=
  Equiv.sigmaCongrLeft (β := fun p : Σ c : C, J.obj d ⟶ c =>
    {a : A.obj p.1 // a ∈ R.app p.2}) (Equiv.ofBijective (futureMap J d) (lifts d))

private noncomputable def worldRead (s : Assignment (R.precompose J))
    {c : C} (f : J.obj d ⟶ c) (a : A.obj c) (member : a ∈ R.app f) : Nat :=
  let p := (readsEquiv J lifts R).symm ⟨⟨c, f⟩, a, member⟩
  s.app p.1.2 p.2.val p.2.property

private theorem worldRead_map (s : Assignment (R.precompose J))
    {e : D} (f : d ⟶ e) (a : A.obj (J.obj e)) (member : a ∈ R.app (J.map f)) :
    worldRead J lifts s (J.map f) a member = s.app f a member := by
  have same := (readsEquiv J lifts R).symm_apply_apply ⟨⟨e, f⟩, a, member⟩
  exact congrArg (fun p => s.app p.1.2 p.2.val p.2.property) same

noncomputable def extendWorld (s : Assignment (R.precompose J)) : Assignment R where
  app := worldRead J lifts s
  coherent := by
    intro c e f g a member
    obtain ⟨⟨k, h⟩, first⟩ := (lifts d).surjective ⟨c, f⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp first
    obtain ⟨⟨l, i⟩, second⟩ := (lifts k).surjective ⟨e, g⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp second
    have law := s.coherent h i a member
    simp only [← J.map_comp]
    rw [worldRead_map, worldRead_map]
    exact law

theorem extendWorld_app_map (s : Assignment (R.precompose J))
    {e : D} (f : d ⟶ e) (a : A.obj (J.obj e)) (member : a ∈ R.app (J.map f)) :
    (extendWorld J lifts s).app (J.map f) a member = s.app f a member :=
  worldRead_map J lifts s f a member

theorem precompose_extendWorld (s : Assignment (R.precompose J)) :
    (extendWorld J lifts s).precompose J = s := by
  apply Assignment.ext
  intro e f a member
  exact extendWorld_app_map J lifts s f a member

include lifts in
theorem precompose_world_injective : Function.Injective (precompose J (R := R)) := by
  intro s t same
  apply Assignment.ext
  intro c f a member
  obtain ⟨⟨e, h⟩, lifted⟩ := (lifts d).surjective ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp lifted
  exact congrArg (fun q : Assignment (R.precompose J) => q.app h a member) same

theorem extendWorld_precompose (s : Assignment R) :
    extendWorld J lifts (s.precompose J) = s := by
  apply precompose_world_injective J lifts
  exact precompose_extendWorld J lifts (s.precompose J)

noncomputable def worldEquiv (R : Behavior A (J.obj d)) :
    Assignment R ≃ Assignment (R.precompose J) where
  toFun := precompose J
  invFun := extendWorld J lifts
  left_inv := extendWorld_precompose J lifts
  right_inv := precompose_extendWorld J lifts

private theorem assignment_hext {B : D ⥤ Type u} {d : D} {R S : Behavior B d}
    (same : R = S) (s : Assignment R) (t : Assignment S)
    (reads : ∀ e (f : d ⟶ e) (a : B.obj e) (m : a ∈ R.app f) (n : a ∈ S.app f),
      s.app f a m = t.app f a n) : HEq s t := by
  subst S
  exact heq_of_eq (Assignment.ext (fun e f a m => reads e f a m m))

def worldContextComparison (A : C ⥤ Type u) :
    J ⋙ totalFunctor (assign A) ⟶ totalFunctor (assign (J ⋙ A)) where
  app _ := ↾fun x => ⟨x.1.precompose J, x.2.precompose J⟩
  naturality := by
    intro d e h
    ext x
    apply Sigma.ext
    · exact (comparison J A).naturality_apply h x.1
    · apply assignment_hext ((comparison J A).naturality_apply h x.1)
      intro k f a m n
      exact x.2.app_congr (J.map_comp h f).symm

noncomputable def worldContextIso (A : C ⥤ Type u) :
    J ⋙ totalFunctor (assign A) ≅ totalFunctor (assign (J ⋙ A)) :=
  NatIso.ofComponents (fun d =>
    (Equiv.sigmaCongr
      (Equiv.ofBijective (fun R : Behavior A (J.obj d) => R.precompose J)
        (profileBijective_of_uniqueFutureLift J lifts A d))
      (fun R => worldEquiv J lifts R)).toIso)
    (fun h => (worldContextComparison J A).naturality h)

theorem worldContextIso_hom (A : C ⥤ Type u) :
    (worldContextIso J lifts A).hom = worldContextComparison J A := rfl

def worldSupportEquiv (R : Behavior A (J.obj d)) :
    (support A).obj ⟨J.obj d, R⟩ ≃ (support (J ⋙ A)).obj ⟨d, R.precompose J⟩ :=
  Equiv.subtypeEquivRight (fun a => by
    change a ∈ R.app (𝟙 (J.obj d)) ↔ a ∈ R.app (J.map (𝟙 d))
    rw [J.map_id])

theorem lookup_precompose (s : Assignment R) (w : (support A).obj ⟨J.obj d, R⟩) :
    lookup (s.precompose J) (worldSupportEquiv J R w) = lookup s w :=
  s.app_congr (J.map_id d)

private theorem support_hext
    {x y : (totalFunctor (assign (J ⋙ A))).obj d} (same : x = y)
    (w : (support (J ⋙ A)).obj ⟨d, x.1⟩) (v : (support (J ⋙ A)).obj ⟨d, y.1⟩)
    (value : w.val = v.val) : HEq w v := by
  subst y
  exact heq_of_eq (Subtype.ext value)

set_option backward.isDefEq.respectTransparency false in
def worldGeneratorsComparison (A : C ⥤ Type u) :
    J ⋙ totalFunctor (MembershipTransport.generators (assign A)) ⟶
      totalFunctor (MembershipTransport.generators (assign (J ⋙ A))) where
  app d := ↾fun x => ⟨(worldContextComparison J A).app d x.1, worldSupportEquiv J x.1.1 x.2⟩
  naturality := by
    intro d e h
    ext x
    apply Sigma.ext
    · exact (worldContextComparison J A).naturality_apply h x.1
    · apply support_hext J ((worldContextComparison J A).naturality_apply h x.1)
      rfl

private noncomputable def generatorsEquiv (A : C ⥤ Type u) (d : D) :
    (totalFunctor (MembershipTransport.generators (assign A))).obj (J.obj d) ≃
      (totalFunctor (MembershipTransport.generators (assign (J ⋙ A)))).obj d :=
  Equiv.sigmaCongr ((worldContextIso J lifts A).app d).toEquiv
    (fun x => worldSupportEquiv J x.1)

noncomputable def worldGeneratorsIso (A : C ⥤ Type u) :
    J ⋙ totalFunctor (MembershipTransport.generators (assign A)) ≅
      totalFunctor (MembershipTransport.generators (assign (J ⋙ A))) :=
  NatIso.ofComponents (fun d =>
    (Equiv.ofBijective ((worldGeneratorsComparison J A).app d)
      (generatorsEquiv J lifts A d).bijective).toIso)
    (fun h => (worldGeneratorsComparison J A).naturality h)

theorem worldGeneratorsIso_hom (A : C ⥤ Type u) :
    (worldGeneratorsIso J lifts A).hom = worldGeneratorsComparison J A := rfl

end MinervaOrder.FutureEvidence.Assignment

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extendWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extendWorld

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extendWorld_app_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extendWorld_app_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.precompose_extendWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.precompose_extendWorld

/-- info: 'MinervaOrder.FutureEvidence.Assignment.precompose_world_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.precompose_world_injective

/-- info: 'MinervaOrder.FutureEvidence.Assignment.extendWorld_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.extendWorld_precompose

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldEquiv

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldContextComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldContextComparison

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldContextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldContextIso

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldContextIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldContextIso_hom

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldSupportEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldSupportEquiv

/-- info: 'MinervaOrder.FutureEvidence.Assignment.lookup_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.lookup_precompose

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldGeneratorsComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldGeneratorsComparison

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldGeneratorsIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldGeneratorsIso

/-- info: 'MinervaOrder.FutureEvidence.Assignment.worldGeneratorsIso_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.worldGeneratorsIso_hom
