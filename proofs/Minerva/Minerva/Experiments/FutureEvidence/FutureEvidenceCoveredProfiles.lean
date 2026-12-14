import MinervaOrder.FutureEvidenceUniqueFutureLift

/-!
 T2/T3 reconstruction. The profiles, future map, and persistent hull are
the existing carriers. Only the admitted concrete domain is restricted.
-/

namespace Minerva.Experiments.FutureEvidence.CoveredProfiles

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.FutureEvidence.WorldLift

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

/-- Coverage includes extensions from every actual concrete target. -/
def CoveredFutureMap : Prop := ∀ d, Function.Surjective (futureMap J d)

/-- Package the whole finite entry with its strict abstract target. -/
def entry {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d)
    (p : Σ e : D, d ⟶ e) : Σ c : C, Finset (B.obj c) :=
  ⟨J.obj p.1, R.app p.2⟩

/-- Equality is dependent Sigma equality, using literal target-arrow equality. -/
def FibreConstant {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d) : Prop :=
  ∀ p q, futureMap J d p = futureMap J d q → entry J R p = entry J R q

abbrev FibreConstantProfile (B : C ⥤ Type u) (d : D) :=
  {R : Behavior (J ⋙ B) d // FibreConstant J R}

/-- Explicitly discharge dependent value and Finset transport together. -/
theorem mem_of_entry_eq {B : C ⥤ Type u} {c e : C}
    {S : Finset (B.obj c)} {T : Finset (B.obj e)} {x : B.obj c} {y : B.obj e}
    (sets : (⟨c, S⟩ : Σ k : C, Finset (B.obj k)) = ⟨e, T⟩)
    (values : (⟨c, x⟩ : Σ k : C, B.obj k) = ⟨e, y⟩) (member : x ∈ S) : y ∈ T := by
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp sets
  have same : x = y := eq_of_heq (Sigma.mk.inj values).2
  exact same ▸ member

theorem precompose_fibreConstant {B : C ⥤ Type u} {d : D}
    (Q : Behavior B (J.obj d)) : FibreConstant J (Q.precompose J) := by
  intro p q same
  exact congrArg (fun a : Σ c : C, J.obj d ⟶ c =>
    (⟨a.1, Q.app a.2⟩ : Σ c : C, Finset (B.obj c))) same

set_option backward.isDefEq.respectTransparency false in
theorem hull_map_eq (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d e : D}
    (R : Behavior (J ⋙ B) d) (constant : FibreConstant J R) (h : d ⟶ e) :
    hull J R (J.map h) = {x | x ∈ R.app h} := by
  ext x
  constructor
  · rintro ⟨k, a, b, factor, y, member, rfl⟩
    obtain ⟨⟨t, g⟩, liftEq⟩ := coverage k ⟨J.obj e, b⟩
    have combined : futureMap J d ⟨t, a ≫ g⟩ = futureMap J d ⟨e, h⟩ := by
      change (⟨J.obj t, J.map (a ≫ g)⟩ : Σ c, J.obj d ⟶ c) = ⟨J.obj e, J.map h⟩
      rw [J.map_comp]
      have mapped := congrArg (fun p : Σ c, J.obj k ⟶ c =>
        (⟨p.1, J.map a ≫ p.2⟩ : Σ c, J.obj d ⟶ c)) liftEq
      exact mapped.trans (congrArg (Sigma.mk (J.obj e)) factor)
    have sets := constant ⟨t, a ≫ g⟩ ⟨e, h⟩ combined
    have values := congrArg (fun p : Σ c, J.obj k ⟶ c =>
      (⟨p.1, B.map p.2 y⟩ : Σ c, B.obj c)) liftEq
    exact mem_of_entry_eq (B := B) sets values (R.transport a g member)
  · exact fun member => hull_intro J R h member

/-- Finiteness belongs to this profile, not to every profile of every motive. -/
def ProfileHullFinite {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d) : Prop :=
  ∀ c (f : J.obj d ⟶ c), (hull J R f).Finite

theorem profileHullFinite (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D}
    (R : Behavior (J ⋙ B) d) (constant : FibreConstant J R) : ProfileHullFinite J R := by
  intro c f
  obtain ⟨⟨e, h⟩, same⟩ := coverage d ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp same
  rw [hull_map_eq J coverage R constant]
  exact (R.app h).finite_toSet

noncomputable def reconstruct (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D}
    (R : FibreConstantProfile J B d) : Behavior B (J.obj d) where
  app f := (profileHullFinite J coverage R.val R.property _ f).toFinset
  transport := by
    intro c e f g x member
    exact (Set.Finite.mem_toFinset _).mpr
      (hull_transport J R.val f g ((Set.Finite.mem_toFinset _).mp member))

theorem mem_reconstruct (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D}
    (R : FibreConstantProfile J B d) {c : C} (f : J.obj d ⟶ c) (x : B.obj c) :
    x ∈ (reconstruct J coverage R).app f ↔ x ∈ hull J R.val f := Set.Finite.mem_toFinset _

theorem reconstruct_app_map (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d e : D}
    (R : FibreConstantProfile J B d) (h : d ⟶ e) :
    (reconstruct J coverage R).app (J.map h) = R.val.app h := by
  apply Finset.ext
  intro x
  rw [mem_reconstruct, hull_map_eq J coverage R.val R.property]
  rfl

theorem precompose_reconstruct (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D}
    (R : FibreConstantProfile J B d) : (reconstruct J coverage R).precompose J = R.val := by
  apply Behavior.ext
  intro e h
  exact reconstruct_app_map J coverage R h

theorem precompose_injective (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D} :
    Function.Injective (fun Q : Behavior B (J.obj d) => Q.precompose J) := by
  intro Q R same
  apply Behavior.ext
  intro c f
  obtain ⟨⟨e, h⟩, mapped⟩ := coverage d ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp mapped
  exact congrArg (fun P : Behavior (J ⋙ B) d => P.app h) same

def restrictProfile {B : C ⥤ Type u} {d : D} (Q : Behavior B (J.obj d)) : FibreConstantProfile J B d :=
  ⟨Q.precompose J, precompose_fibreConstant J Q⟩

theorem reconstruct_precompose (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D}
    (Q : Behavior B (J.obj d)) : reconstruct J coverage (restrictProfile J Q) = Q :=
  precompose_injective J coverage (precompose_reconstruct J coverage (restrictProfile J Q))

/-- Exact descending fragment, proved without any all-profile world certificate. -/
theorem fibreConstant_iff_descends (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d : D}
    (R : Behavior (J ⋙ B) d) :
    FibreConstant J R ↔ ∃ Q : Behavior B (J.obj d), Q.precompose J = R := by
  constructor
  · intro constant
    exact ⟨reconstruct J coverage ⟨R, constant⟩, precompose_reconstruct J coverage _⟩
  · rintro ⟨Q, rfl⟩
    exact precompose_fibreConstant J Q

noncomputable def restrictionEquiv (coverage : CoveredFutureMap J) (B : C ⥤ Type u) (d : D) :
    Behavior B (J.obj d) ≃ FibreConstantProfile J B d where
  toFun := restrictProfile J
  invFun := reconstruct J coverage
  left_inv := reconstruct_precompose J coverage
  right_inv R := Subtype.ext (precompose_reconstruct J coverage R)

theorem fibreConstant_restrict {B : C ⥤ Type u} {d e : D}
    (R : Behavior (J ⋙ B) d) (constant : FibreConstant J R) (a : d ⟶ e) :
    FibreConstant J (R.restrict a) := by
  intro p q same
  have combined : futureMap J d ⟨p.1, a ≫ p.2⟩ = futureMap J d ⟨q.1, a ≫ q.2⟩ := by
    change (⟨J.obj p.1, J.map (a ≫ p.2)⟩ : Σ c, J.obj d ⟶ c) =
      ⟨J.obj q.1, J.map (a ≫ q.2)⟩
    simp only [J.map_comp]
    exact congrArg (fun f : Σ c, J.obj e ⟶ c =>
      (⟨f.1, J.map a ≫ f.2⟩ : Σ c, J.obj d ⟶ c)) same
  exact constant ⟨p.1, a ≫ p.2⟩ ⟨q.1, a ≫ q.2⟩ combined

def FibreConstantProfile.restrict {B : C ⥤ Type u} {d e : D} (R : FibreConstantProfile J B d) (a : d ⟶ e) :
    FibreConstantProfile J B e := ⟨R.val.restrict a, fibreConstant_restrict J R.val R.property a⟩

theorem reconstruct_restrict (coverage : CoveredFutureMap J) {B : C ⥤ Type u} {d e : D}
    (R : FibreConstantProfile J B d) (a : d ⟶ e) :
    reconstruct J coverage (R.restrict J a) = (reconstruct J coverage R).restrict (J.map a) := by
  apply Behavior.ext
  intro c f
  obtain ⟨⟨k, h⟩, same⟩ := coverage e ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp same
  change (reconstruct J coverage (R.restrict J a)).app (J.map h) =
    (reconstruct J coverage R).app (J.map a ≫ J.map h)
  rw [← J.map_comp, reconstruct_app_map, reconstruct_app_map]
  rfl

def fibreConstantDiagram (B : C ⥤ Type u) : D ⥤ Type u where
  obj := FibreConstantProfile J B
  map a := ↾fun R => R.restrict J a
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    apply Behavior.ext
    intro c f
    change R.val.app (𝟙 d ≫ f) = R.val.app f
    rw [Category.id_comp]
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    apply Behavior.ext
    intro c f
    change R.val.app ((a ≫ b) ≫ f) = R.val.app (a ≫ b ≫ f)
    rw [Category.assoc]

def restrictionNat (B : C ⥤ Type u) : J ⋙ diagram B ⟶ fibreConstantDiagram J B where
  app _ := ↾fun Q => restrictProfile J Q
  naturality d e a := by
    ext Q
    apply Subtype.ext
    apply Behavior.ext
    intro c h
    change Q.app (J.map a ≫ J.map h) = Q.app (J.map (a ≫ h))
    rw [J.map_comp]

noncomputable def reconstructionNat (coverage : CoveredFutureMap J) (B : C ⥤ Type u) :
    fibreConstantDiagram J B ⟶ J ⋙ diagram B where
  app _ := ↾fun R => reconstruct J coverage R
  naturality d e a := by
    ext R
    exact reconstruct_restrict J coverage R a

noncomputable def restrictionIso (coverage : CoveredFutureMap J) (B : C ⥤ Type u) :
    J ⋙ diagram B ≅ fibreConstantDiagram J B where
  hom := restrictionNat J B
  inv := reconstructionNat J coverage B
  hom_inv_id := by
    ext d Q
    exact reconstruct_precompose J coverage Q
  inv_hom_id := by
    ext d R
    exact Subtype.ext (precompose_reconstruct J coverage R)

theorem fibreConstant_map {B E : C ⥤ Type u} (β : B ⟶ E) {d : D}
    (R : Behavior (J ⋙ B) d) (constant : FibreConstant J R) :
    FibreConstant J (R.map (Functor.whiskerLeft J β)) := by
  classical
  intro p q same
  exact congrArg (fun a : Σ c : C, Finset (B.obj c) =>
    (⟨a.1, a.2.image (β.app a.1)⟩ : Σ c : C, Finset (E.obj c))) (constant p q same)

noncomputable def FibreConstantProfile.map {B E : C ⥤ Type u} (β : B ⟶ E) {d : D}
    (R : FibreConstantProfile J B d) : FibreConstantProfile J E d :=
  ⟨R.val.map (Functor.whiskerLeft J β), fibreConstant_map J β R.val R.property⟩

theorem reconstruct_map (coverage : CoveredFutureMap J) {B E : C ⥤ Type u}
    (β : B ⟶ E) {d : D} (R : FibreConstantProfile J B d) :
    reconstruct J coverage (R.map J β) = (reconstruct J coverage R).map β := by
  classical
  apply Behavior.ext
  intro c f
  obtain ⟨⟨e, h⟩, same⟩ := coverage d ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp same
  rw [reconstruct_app_map]
  change (R.val.app h).image (β.app (J.obj e)) =
    ((reconstruct J coverage R).app (J.map h)).image (β.app (J.obj e))
  rw [reconstruct_app_map]

end Minerva.Experiments.FutureEvidence.CoveredProfiles

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.CoveredFutureMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.CoveredFutureMap

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.entry

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstant

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstantProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstantProfile

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.mem_of_entry_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.mem_of_entry_eq

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.precompose_fibreConstant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.precompose_fibreConstant

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.hull_map_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.hull_map_eq

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.ProfileHullFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.ProfileHullFinite

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.profileHullFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.profileHullFinite

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.mem_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.mem_reconstruct

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_app_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_app_map

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.precompose_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.precompose_reconstruct

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.precompose_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.precompose_injective

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictProfile

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_precompose

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstant_iff_descends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstant_iff_descends

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictionEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictionEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstant_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstant_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstantProfile.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstantProfile.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstantDiagram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstantDiagram

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictionNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictionNat

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstructionNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstructionNat

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictionIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.restrictionIso

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstant_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.fibreConstant_map

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstantProfile.map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.FibreConstantProfile.map

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredProfiles.reconstruct_map
