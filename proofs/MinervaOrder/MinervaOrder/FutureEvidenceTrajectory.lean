import MinervaOrder.FutureEvidenceFamilyAlgebra
import MinervaOrder.FutureEvidenceHandlerReindex
import Mathlib.Data.Finset.Preimage

/-!
# Selecting a tagged trajectory

Selection retains exactly the payloads of a supplied tag at each future arrow.
The fibres remain finite even when there are infinitely many future tags.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {B : A.Elements ⥤ Type u}

set_option backward.isDefEq.respectTransparency false in
/-- Total transport expressed at any presentation of the target tag. -/
theorem total_map_mk {x y : A.Elements} (f : x ⟶ y) (p : B.obj x) :
    (totalFunctor B).map f.1 ⟨x.2, p⟩ = ⟨y.2, B.map f p⟩ := by
  rcases x with ⟨c, a⟩
  rcases y with ⟨d, b⟩
  rcases f with ⟨f, h⟩
  change c ⟶ d at f
  change A.map f a = b at h
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def selectProfile (x : A.Elements) (R : Behavior (totalFunctor B) x.1) :
    Behavior B x where
  app {y} f := (R.app f.1).preimage (fun p => ⟨y.2, p⟩) (by intro p _ q _ same; exact (Sigma.mk.inj same).2.eq)
  transport := by
    intro y z f g p member
    apply Finset.mem_preimage.mpr
    have moved := R.transport f.1 g.1 (Finset.mem_preimage.mp member)
    rwa [total_map_mk g p] at moved

set_option backward.isDefEq.respectTransparency false in
theorem mem_selectProfile (x : A.Elements) (R : Behavior (totalFunctor B) x.1)
    {y : A.Elements} (f : x ⟶ y) (p : B.obj y) :
    p ∈ (selectProfile x R).app f ↔ (⟨y.2, p⟩ : (totalFunctor B).obj y.1) ∈ R.app f.1 :=
  by simp only [selectProfile, Finset.mem_preimage]

set_option backward.isDefEq.respectTransparency false in
theorem selectProfile_restrict {x y : A.Elements} (R : Behavior (totalFunctor B) x.1)
    (f : x ⟶ y) :
    (selectProfile x R).restrict f = selectProfile y (R.restrict f.1) := by
  ext z g p
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem selectProfile_tag {x : A.Elements} (R : Behavior B x) : selectProfile x (tag R) = R := by
  ext y f p
  rw [mem_selectProfile, mem_tag_of R f.1 f.property f rfl]
  constructor
  · rintro ⟨q, hq, same⟩
    exact (Sigma.mk.inj same).2.eq ▸ hq
  · intro member
    exact ⟨p, member, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem selectProfile_map {D : A.Elements ⥤ Type u} (β : B ⟶ D) (x : A.Elements)
    (R : Behavior (totalFunctor B) x.1) :
    selectProfile x (R.map (totalNatTrans β)) = (selectProfile x R).map β := by
  apply Behavior.ext_mem
  intro y f p
  rw [mem_selectProfile, Behavior.mem_map, Behavior.mem_map]
  constructor
  · rintro ⟨⟨b, q⟩, hq, same⟩
    have tags := congrArg Sigma.fst same
    change b = y.2 at tags
    subst b
    have payload := (Sigma.mk.inj same).2.eq
    exact ⟨q, (mem_selectProfile x R f q).mpr hq, payload⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨y.2, q⟩, (mem_selectProfile x R f q).mp hq, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem selectProfile_join_tagging (x : A.Elements)
    (V : Behavior (totalFunctor (diagram B)) x.1) :
    (selectProfile x V).join = selectProfile x (V.map (tagging B)).join := by
  apply Behavior.ext_mem
  intro y f p
  rw [CurrentGenerated.mem_join_iff, mem_selectProfile, CurrentGenerated.mem_join_iff]
  constructor
  · rintro ⟨Q, hQ, hp⟩
    refine ⟨tag Q, (Behavior.mem_map _ V f.1 _).mpr
      ⟨⟨y.2, Q⟩, (mem_selectProfile x V f Q).mp hQ, rfl⟩, ?_⟩
    rw [mem_tag_of Q (𝟙 y.1) (A.map_id_apply _ _) (𝟙 y) rfl]
    exact ⟨p, hp, rfl⟩
  · rintro ⟨W, hW, hp⟩
    obtain ⟨⟨b, Q⟩, hQ, rfl⟩ := (Behavior.mem_map _ V f.1 W).mp hW
    change (⟨y.2, p⟩ : (totalFunctor B).obj y.1) ∈ (tag Q).app (𝟙 y.1) at hp
    rw [mem_tag_of (A := A) (B := B) (x := ⟨y.1, b⟩) Q (𝟙 y.1) (A.map_id_apply _ _) (𝟙 _) rfl] at hp
    obtain ⟨q, hq, same⟩ := hp
    have tags := congrArg Sigma.fst same
    change b = y.2 at tags
    subst b
    have payload := (Sigma.mk.inj same).2.eq
    exact ⟨Q, (mem_selectProfile x V f Q).mpr hQ, payload ▸ hq⟩

namespace Trajectory

noncomputable def selected {c : C} (R : Behavior (totalFunctor B) c) :
    FutureFamily (CategoryOfElements.π A) (diagram B) c where
  app {x} f := selectProfile x (R.restrict f)
  naturality f g := by
    change (selectProfile _ (R.restrict f)).restrict g = selectProfile _ (R.restrict (f ≫ g.1))
    apply Behavior.ext_mem
    intro z h p
    simp only [Behavior.restrict, mem_selectProfile]
    change (⟨z.2, p⟩ ∈ R.app (f ≫ (g.1 ≫ h.1))) ↔
      (⟨z.2, p⟩ ∈ R.app ((f ≫ g.1) ≫ h.1))
    rw [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem selected_restrict {c d : C} (R : Behavior (totalFunctor B) c) (f : c ⟶ d) :
    selected (R.restrict f) = (selected R).restrict f := by
  apply FutureFamily.ext
  intro x g
  apply Behavior.ext_mem
  intro y h p
  simp only [selected, FutureFamily.restrict, Behavior.restrict, mem_selectProfile, Category.assoc]

noncomputable def selection : diagram (totalFunctor B) ⟶
    futureFamilyDiagram (CategoryOfElements.π A) (diagram B) where
  app _ := ↾selected
  naturality c d f := by
    ext R
    exact selected_restrict R f

noncomputable def principal : totalFunctor B ⟶
    futureFamilyDiagram (CategoryOfElements.π A) (diagram B) :=
  unit (totalFunctor B) ≫ selection

variable (P : Algebra A.Elements)

noncomputable def resolve :
    futureFamilyDiagram (CategoryOfElements.π A) (diagram P.A) ⟶
      (FamilyAlgebra.algebra (CategoryOfElements.π A) P).A where
  app _ := ↾fun q => q.map P.a
  naturality _ _ _ := rfl

noncomputable def detector : totalFunctor P.A ⟶
    (FamilyAlgebra.algebra (CategoryOfElements.π A) P).A :=
  principal ≫ resolve P

theorem detector_app {c : C} (w : (totalFunctor P.A).obj c) {x : A.Elements}
    (f : c ⟶ x.1) :
    ((detector P).app c w).app f =
      P.a.app x (selectProfile x ((Behavior.pure w).restrict f)) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem detector_matching (x : A.Elements) (p : P.A.obj x) :
    ((detector P).app x.1 ⟨x.2, p⟩).app (𝟙 x.1) = p := by
  rw [detector_app, Behavior.restrict_pure, (totalFunctor P.A).map_id_apply, ← tag_pure, selectProfile_tag, Algebra.action_pure]

set_option backward.isDefEq.respectTransparency false in
theorem detector_resolve (x : A.Elements) (R : Behavior P.A x) {y : A.Elements}
    (f : x.1 ⟶ y.1) :
    ((detector P).app x.1 ⟨x.2, P.a.app x R⟩).app f =
      P.a.app y (selectProfile y ((tag R).restrict f)) := by
  rw [detector_app]
  let V : Behavior (totalFunctor (diagram P.A)) y.1 :=
    (Behavior.pure (c := x.1) (B := totalFunctor (diagram P.A)) ⟨x.2, R⟩).restrict f
  have mapped : selectProfile y ((Behavior.pure (B := totalFunctor P.A) (c := x.1) ⟨x.2, P.a.app x R⟩).restrict f) =
      (selectProfile y V).map P.a := by
    rw [← selectProfile_map]
    congr 1
    change _ = (Behavior.map (totalNatTrans P.a) (Behavior.pure ⟨x.2, R⟩)).restrict f
    rw [Behavior.map_pure]
    rfl
  rw [mapped, ← Algebra.action_join, selectProfile_join_tagging]
  congr 2
  change ((Behavior.map (tagging P.A) (Behavior.pure ⟨x.2, R⟩)).join).restrict f = _
  rw [Behavior.map_pure, join_pure]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem principal_current {c : C} (w : (totalFunctor B).obj c) (a : A.obj c)
    (p : B.obj ⟨c, a⟩) :
    p ∈ (((principal (B := B)).app c w).app (d := ⟨c, a⟩) (𝟙 c)).app (𝟙 _) ↔
      (⟨a, p⟩ : (totalFunctor B).obj c) = w := by
  change p ∈ (selectProfile (⟨c, a⟩ : A.Elements) ((Behavior.pure w).restrict (𝟙 c))).app (𝟙 _) ↔ _
  rw [mem_selectProfile]
  change (⟨a, p⟩ : (totalFunctor B).obj c) ∈ (Behavior.pure w).app (𝟙 c ≫ 𝟙 c) ↔ _
  rw [Category.id_comp, Behavior.pure_current, Finset.mem_singleton]

set_option backward.isDefEq.respectTransparency false in
theorem principal_join {c : C} (V : Behavior (totalFunctor B) c) {x : A.Elements}
    (f : c ⟶ x.1) :
    (FamilyAlgebra.profile (V.map principal) f).join = selectProfile x (V.restrict f) := by
  apply Behavior.ext_mem
  intro y g p
  rw [CurrentGenerated.mem_join_iff, mem_selectProfile]
  constructor
  · rintro ⟨Q, hQ, hp⟩
    obtain ⟨q, hq, rfl⟩ := (FamilyAlgebra.mem_profile (J := CategoryOfElements.π A) (B := diagram B) (V.map (principal (B := B))) f g Q).mp hQ
    obtain ⟨w, hw, rfl⟩ := (Behavior.mem_map principal V _ q).mp hq
    exact ((principal_current w y.2 p).mp hp).symm ▸ hw
  · intro member
    let w : (totalFunctor B).obj y.1 := ⟨y.2, p⟩
    refine ⟨((principal (B := B)).app y.1 w).app (𝟙 y.1), ?_, ?_⟩
    · apply (FamilyAlgebra.mem_profile (J := CategoryOfElements.π A) (B := diagram B) (V.map (principal (B := B))) f g _).mpr
      exact ⟨_, (Behavior.mem_map principal V _ _).mpr ⟨w, member, rfl⟩, rfl⟩
    · exact (principal_current w y.2 p).mpr rfl

set_option backward.isDefEq.respectTransparency false in
theorem profile_detector {c : C} (V : Behavior (totalFunctor P.A) c) {x : A.Elements}
    (f : c ⟶ x.1) :
    FamilyAlgebra.profile (V.map (detector P)) f =
      (FamilyAlgebra.profile (V.map principal) f).map P.a := by
  apply Behavior.ext_mem
  intro y g p
  simp only [FamilyAlgebra.mem_profile, Behavior.mem_map]
  constructor
  · rintro ⟨q, ⟨w, hw, rfl⟩, same⟩
    exact ⟨((principal (B := P.A)).app y.1 w).app (𝟙 y.1),
      ⟨_, ⟨w, hw, rfl⟩, rfl⟩, same⟩
  · rintro ⟨Q, ⟨q, ⟨w, hw, rfl⟩, rfl⟩, same⟩
    exact ⟨_, ⟨w, hw, rfl⟩, same⟩

theorem action_detector {c : C} (V : Behavior (totalFunctor P.A) c) {x : A.Elements}
    (f : c ⟶ x.1) :
    ((FamilyAlgebra.algebra (CategoryOfElements.π A) P).a.app c (V.map (detector P))).app f =
      P.a.app x (selectProfile x (V.restrict f)) := by
  rw [FamilyAlgebra.algebra_action, profile_detector, ← Algebra.action_join, principal_join]

noncomputable def handler : DependentHandler P (FamilyAlgebra.algebra (CategoryOfElements.π A) P) where
  j := detector P
  full x R := by
    apply FutureFamily.ext
    intro y f
    exact (detector_resolve P x R f).trans (action_detector P (tag R) f).symm

end Trajectory

namespace Aggregate

variable {P : Algebra A.Elements} (G : Aggregate P)

set_option backward.isDefEq.respectTransparency false in
/-- Every supplied aggregate reflects the order within each original fibre. -/
theorem unit_le_iff (x : A.Elements) (p q : P.A.obj x) :
    AlgebraOrder.Le G.algebra (G.unit.j.app x.1 ⟨x.2, p⟩) (G.unit.j.app x.1 ⟨x.2, q⟩) ↔
      AlgebraOrder.Le P p q := by
  constructor
  · intro below
    have mapped := AlgebraOrder.hom_monotone (G.desc (Trajectory.handler P)) below
    have factor (r : P.A.obj x) :
        (G.desc (Trajectory.handler P)).f.app x.1 (G.unit.j.app x.1 ⟨x.2, r⟩) =
          (Trajectory.detector P).app x.1 ⟨x.2, r⟩ :=
      congrArg (fun h : DependentHandler P _ => h.j.app x.1 ⟨x.2, r⟩) (G.fac _)
    change AlgebraOrder.Le (FamilyAlgebra.algebra (CategoryOfElements.π A) P) _ _ at mapped
    rw [factor p, factor q, FamilyAlgebra.algebra_le_iff] at mapped
    have coordinate := mapped x (𝟙 x.1)
    rwa [Trajectory.detector_matching, Trajectory.detector_matching] at coordinate
  · intro below
    change AlgebraOrder.join G.algebra _ _ = _
    rw [← G.unit.fiber_join]
    exact congrArg (fun r => G.unit.j.app x.1 ⟨x.2, r⟩) below

theorem unit_injective (x : A.Elements) :
    Function.Injective (fun p : P.A.obj x => G.unit.j.app x.1 ⟨x.2, p⟩) := by
  intro p q same
  apply AlgebraOrder.Le.antisymm
  · apply (G.unit_le_iff x p q).mp
    exact (congrArg (AlgebraOrder.Le G.algebra (G.unit.j.app x.1 ⟨x.2, p⟩)) same).mp
      (AlgebraOrder.Le.refl _ _)
  · apply (G.unit_le_iff x q p).mp
    exact (congrArg (AlgebraOrder.Le G.algebra (G.unit.j.app x.1 ⟨x.2, q⟩)) same.symm).mp
      (AlgebraOrder.Le.refl _ _)

end Aggregate


end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.total_map_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.total_map_mk

/-- info: 'MinervaOrder.FutureEvidence.selectProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selectProfile

/-- info: 'MinervaOrder.FutureEvidence.mem_selectProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_selectProfile

/-- info: 'MinervaOrder.FutureEvidence.selectProfile_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selectProfile_restrict

/-- info: 'MinervaOrder.FutureEvidence.selectProfile_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selectProfile_tag

/-- info: 'MinervaOrder.FutureEvidence.selectProfile_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selectProfile_map

/-- info: 'MinervaOrder.FutureEvidence.selectProfile_join_tagging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selectProfile_join_tagging

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.selected

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.selected_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.selected_restrict

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.selection

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.principal

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.resolve

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.detector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.detector

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.detector_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.detector_app

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.detector_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.detector_matching

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.detector_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.detector_resolve

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.principal_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.principal_current

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.principal_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.principal_join

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.profile_detector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.profile_detector

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.action_detector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.action_detector

/-- info: 'MinervaOrder.FutureEvidence.Trajectory.handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Trajectory.handler

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.unit_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.unit_le_iff

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.unit_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.unit_injective
