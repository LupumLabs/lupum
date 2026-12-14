import MinervaOrder.FutureEvidenceStableSuprema

/-!
# Persistent hulls for a change of worlds

The hull is defined as a set before asking whether each arrow fibre is finite.
Finiteness admits it as a profile; stability is a separate requirement for
changing the source world. No finite bound on total support is imposed.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

/-- Every factorization contributes its transported source fibre. -/
def hull {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d)
    {c : C} (f : J.obj d ⟶ c) : Set (B.obj c) :=
  {y | ∃ (e : D) (h : d ⟶ e) (g : J.obj e ⟶ c), J.map h ≫ g = f ∧
    ∃ x ∈ R.app h, B.map g x = y}

theorem hull_intro {B : C ⥤ Type u} {d e : D} (R : Behavior (J ⋙ B) d)
    (h : d ⟶ e) {x : B.obj (J.obj e)} (member : x ∈ R.app h) :
    x ∈ hull J R (J.map h) :=
  ⟨e, h, 𝟙 _, Category.comp_id _, x, member, B.map_id_apply _ x⟩

theorem hull_transport {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d)
    {c e : C} (f : J.obj d ⟶ c) (g : c ⟶ e) {x : B.obj c}
    (member : x ∈ hull J R f) : B.map g x ∈ hull J R (f ≫ g) := by
  obtain ⟨k, h, l, rfl, y, member, rfl⟩ := member
  exact ⟨k, h, l ≫ g, (Category.assoc _ _ _).symm, y, member, B.map_comp_apply l g y⟩

theorem hull_le_iff {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d)
    (Q : Behavior B (J.obj d)) :
    (∀ (c : C) (f : J.obj d ⟶ c), hull J R f ⊆ Q.app f) ↔
      R.Included (Q.precompose J) := by
  constructor
  · intro bound e h x member
    exact bound _ _ (hull_intro J R h member)
  · intro bound c f x member
    obtain ⟨e, h, g, rfl, y, hy, rfl⟩ := member
    exact Q.transport (J.map h) g (bound e h hy)

theorem hull_map {B E : C ⥤ Type u} (β : B ⟶ E) {d : D}
    (R : Behavior (J ⋙ B) d) {c : C} (f : J.obj d ⟶ c) :
    hull J (R.map (Functor.whiskerLeft J β)) f = β.app c '' hull J R f := by
  ext y
  constructor
  · rintro ⟨e, h, g, factor, x, member, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (CurrentGenerated.mem_map_iff _ R h x).mp member
    exact ⟨B.map g z, ⟨e, h, g, factor, z, hz, rfl⟩, β.naturality_apply g z⟩
  · rintro ⟨x, ⟨e, h, g, factor, z, hz, rfl⟩, rfl⟩
    exact ⟨e, h, g, factor, β.app _ z,
      (CurrentGenerated.mem_map_iff _ R h _).mpr ⟨z, hz, rfl⟩, (β.naturality_apply g z).symm⟩

theorem hull_restrict_subset {B : C ⥤ Type u} {d e : D}
    (R : Behavior (J ⋙ B) d) (a : d ⟶ e) {c : C} (f : J.obj e ⟶ c) :
    hull J (R.restrict a) f ⊆ hull J R (J.map a ≫ f) := by
  rintro x ⟨k, h, g, rfl, y, member, rfl⟩
  refine ⟨k, a ≫ h, g, ?_, y, member, rfl⟩
  rw [J.map_comp, Category.assoc]

/-- Admissibility is quantified over all input diagrams, not a chosen finite test set. -/
def HullFinite : Prop :=
  ∀ (B : C ⥤ Type u) (d : D) (R : Behavior (J ⋙ B) d)
    (c : C) (f : J.obj d ⟶ c), (hull J R f).Finite

def HullStable : Prop :=
  ∀ (B : C ⥤ Type u) (d e : D) (R : Behavior (J ⋙ B) d) (a : d ⟶ e)
    (c : C) (f : J.obj e ⟶ c), hull J (R.restrict a) f = hull J R (J.map a ≫ f)

/-- Only this pair of obligations licenses restriction of the inherited algebra order. -/
structure Exact : Prop where
  finite : HullFinite J
  stable : HullStable J

noncomputable def hullProfile (finite : HullFinite J) {B : C ⥤ Type u} {d : D}
    (R : Behavior (J ⋙ B) d) : Behavior B (J.obj d) where
  app f := (finite B d R _ f).toFinset
  transport := by
    intro c e f g x member
    exact (Set.Finite.mem_toFinset _).mpr (hull_transport J R f g ((Set.Finite.mem_toFinset _).mp member))

theorem mem_hullProfile (finite : HullFinite J) {B : C ⥤ Type u} {d : D}
    (R : Behavior (J ⋙ B) d) {c : C} (f : J.obj d ⟶ c) (x : B.obj c) :
    x ∈ (hullProfile J finite R).app f ↔ x ∈ hull J R f := Set.Finite.mem_toFinset _

theorem hullProfile_le_iff (finite : HullFinite J) {B : C ⥤ Type u} {d : D}
    (R : Behavior (J ⋙ B) d) (Q : Behavior B (J.obj d)) :
    (hullProfile J finite R).Included Q ↔ R.Included (Q.precompose J) := by
  change (∀ c f x, x ∈ (hullProfile J finite R).app f → x ∈ Q.app f) ↔ _
  simp only [mem_hullProfile]
  exact hull_le_iff J R Q

theorem hullProfile_map (finite : HullFinite J) {B E : C ⥤ Type u} (β : B ⟶ E)
    {d : D} (R : Behavior (J ⋙ B) d) :
    hullProfile J finite (R.map (Functor.whiskerLeft J β)) = (hullProfile J finite R).map β := by
  ext c f x
  rw [mem_hullProfile, hull_map, CurrentGenerated.mem_map_iff]
  exact ⟨fun ⟨y, hy, same⟩ => ⟨y, (mem_hullProfile J finite R f y).mpr hy, same⟩,
    fun ⟨y, hy, same⟩ => ⟨y, (mem_hullProfile J finite R f y).mp hy, same⟩⟩

theorem hullProfile_restrict (exact : Exact J) {B : C ⥤ Type u} {d e : D}
    (R : Behavior (J ⋙ B) d) (a : d ⟶ e) :
    hullProfile J exact.finite (R.restrict a) = (hullProfile J exact.finite R).restrict (J.map a) := by
  ext c f x
  change x ∈ (hullProfile J exact.finite (R.restrict a)).app f ↔
    x ∈ (hullProfile J exact.finite R).app (J.map a ≫ f)
  rw [mem_hullProfile, mem_hullProfile, exact.stable]

theorem hullProfile_pure (finite : HullFinite J) {B : C ⥤ Type u} {d : D}
    (x : B.obj (J.obj d)) :
    hullProfile J finite (Behavior.pure (B := J ⋙ B) x) = Behavior.pure x := by
  ext c f y
  rw [mem_hullProfile, Behavior.pure_app_mem]
  constructor
  · rintro ⟨e, h, g, rfl, z, member, rfl⟩
    rw [Behavior.pure_app_mem] at member
    subst z
    exact (B.map_comp_apply (J.map h) g x).symm
  · rintro rfl
    exact ⟨d, 𝟙 d, f, by rw [J.map_id, Category.id_comp], x,
      by rw [Behavior.pure_current]; exact Finset.mem_singleton_self x, rfl⟩

noncomputable def hullNat (exact : Exact J) (B : C ⥤ Type u) :
    diagram (J ⋙ B) ⟶ J ⋙ diagram B where
  app _ := ↾fun R => hullProfile J exact.finite R
  naturality d e a := by
    ext R
    exact hullProfile_restrict J exact R a

theorem hullNat_natural (exact : Exact J) {B E : C ⥤ Type u} (β : B ⟶ E) :
    map (Functor.whiskerLeft J β) ≫ hullNat J exact E =
      hullNat J exact B ≫ Functor.whiskerLeft J (map β) := by
  ext d R
  exact hullProfile_map J exact.finite β R

theorem hullNat_unit (exact : Exact J) (B : C ⥤ Type u) :
    unit (J ⋙ B) ≫ hullNat J exact B = Functor.whiskerLeft J (unit B) := by
  ext d x
  exact hullProfile_pure J exact.finite x

set_option backward.isDefEq.respectTransparency false in
theorem hullProfile_join (exact : Exact J) {B : C ⥤ Type u} {d : D}
    (Z : Behavior (diagram (J ⋙ B)) d) :
    hullProfile J exact.finite Z.join =
      (hullProfile J exact.finite (Z.map (hullNat J exact B))).join := by
  ext c f x
  rw [mem_hullProfile, CurrentGenerated.mem_join_iff]
  constructor
  · rintro ⟨e, h, g, factor, y, member, rfl⟩
    obtain ⟨Q, hQ, hy⟩ := (CurrentGenerated.mem_join_iff Z h y).mp member
    refine ⟨(hullProfile J exact.finite Q).restrict g, ?_, ?_⟩
    · apply (mem_hullProfile J exact.finite _ f _).mpr
      exact ⟨e, h, g, factor, hullProfile J exact.finite Q,
        (CurrentGenerated.mem_map_iff _ Z h _).mpr ⟨Q, hQ, rfl⟩, rfl⟩
    · change B.map g y ∈ (hullProfile J exact.finite Q).app (g ≫ 𝟙 c)
      rw [Category.comp_id, mem_hullProfile]
      exact ⟨e, 𝟙 e, g, by rw [J.map_id, Category.id_comp], y, hy, rfl⟩
  · rintro ⟨W, member, hx⟩
    obtain ⟨e, h, g, factor, V, hV, rfl⟩ := (mem_hullProfile J exact.finite _ f W).mp member
    obtain ⟨Q, hQ, rfl⟩ := (CurrentGenerated.mem_map_iff _ Z h V).mp hV
    change x ∈ (hullProfile J exact.finite Q).app (g ≫ 𝟙 c) at hx
    rw [Category.comp_id, mem_hullProfile] at hx
    obtain ⟨k, l, m, rfl, y, hy, rfl⟩ := hx
    refine ⟨k, h ≫ l, m, ?_, y, ?_, rfl⟩
    · rw [J.map_comp, Category.assoc]
      exact factor
    · apply (CurrentGenerated.mem_join_iff Z (h ≫ l) y).mpr
      refine ⟨Q.restrict l, Z.transport h l hQ, ?_⟩
      change y ∈ Q.app (l ≫ 𝟙 k)
      rwa [Category.comp_id]

theorem hullNat_multiplication (exact : Exact J) (B : C ⥤ Type u) :
    multiplication (J ⋙ B) ≫ hullNat J exact B =
      map (hullNat J exact B) ≫ hullNat J exact (diagram B) ≫
        Functor.whiskerLeft J (multiplication B) := by
  ext d Z
  exact hullProfile_join J exact Z

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_intro

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_transport

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_le_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_map

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_restrict_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_restrict_subset

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.HullFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.HullFinite

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.HullStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.HullStable

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Exact

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.mem_hullProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.mem_hullProfile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_le_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_map

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_restrict

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_pure

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullNat

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullNat_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullNat_natural

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullNat_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullNat_unit

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_join

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullNat_multiplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullNat_multiplication
