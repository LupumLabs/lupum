import MinervaOrder.FutureEvidenceTope
import MinervaOrder.FutureEvidenceDependentFamily
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Compatible families on a tope

A compatible family on the open future has a least extension, represented by
a profile with at most one value per arrow. Restricting that extension recovers
the family; extending a restriction is the tope cut. No thinness or finite
support assumption is needed.
-/

namespace MinervaOrder.FutureEvidence.Tope

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

abbrev Worlds (T : Tope C) := ObjectProperty.FullSubcategory T.holds

abbrev inclusion (T : Tope C) : T.Worlds ⥤ C := ObjectProperty.ι T.holds

abbrev Family (T : Tope C) (B : C ⥤ Type u) (c : C) :=
  FutureFamily T.inclusion (T.inclusion ⋙ B) c

variable (T : Tope C) (X : Algebra C)

/-- Restriction retains all arrows into the open, including parallel arrows. -/
def restrictFamily {c : C} (x : X.A.obj c) : T.Family X.A c where
  app f := X.A.map f x
  naturality f g := (X.A.map_comp_apply f g.hom x).symm

namespace Family

variable {T} {B : C ⥤ Type u} {c : C}

/-- The profile is finite per arrow, even for an infinite open future. -/
noncomputable def profile (q : T.Family B c) : Behavior B c := by
  classical
  refine ⟨fun {d} f => if h : T.holds d then {q.app (d := ⟨d, h⟩) f} else ∅, ?_⟩
  intro d e f g b member
  split_ifs at member with h
  · have same := Finset.mem_singleton.mp member
    subst b
    rw [dif_pos (T.up g h)]
    exact Finset.mem_singleton.mpr (q.naturality (d := ⟨d, h⟩) f (ObjectProperty.homMk (Y := ⟨e, T.up g h⟩) g))
  · exact False.elim (Finset.notMem_empty _ member)

theorem mem_profile (q : T.Family B c) {d : C} (f : c ⟶ d) (x : B.obj d) :
    x ∈ q.profile.app f ↔ ∃ h : T.holds d, x = q.app (d := ⟨d, h⟩) f := by
  classical
  change x ∈ (if h : T.holds d then {q.app (d := ⟨d, h⟩) f} else ∅) ↔ _
  split_ifs with h
  · exact ⟨fun member => ⟨h, Finset.mem_singleton.mp member⟩,
      fun ⟨_, same⟩ => Finset.mem_singleton.mpr same⟩
  · simp [h]

theorem profile_restrict (q : T.Family B c) {d : C} (f : c ⟶ d) :
    profile (T := T) (B := B) (q.restrict f) = q.profile.restrict f := rfl

theorem profile_at_open (q : T.Family B c) {d : T.Worlds} (f : c ⟶ d.obj) :
    q.profile.restrict f = Behavior.pure (B := B) (q.app f) := by
  classical
  ext e g x
  change x ∈ q.profile.app (f ≫ g) ↔ x ∈ (Behavior.pure (B := B) (q.app f)).app g
  rw [mem_profile, Behavior.pure_app_mem]
  constructor
  · rintro ⟨h, rfl⟩
    exact (q.naturality f (ObjectProperty.homMk (Y := ⟨e, h⟩) g)).symm
  · intro same
    exact ⟨T.up g d.property, same.trans (q.naturality f (ObjectProperty.homMk (Y := ⟨e, T.up g d.property⟩) g))⟩

theorem profile_mask (q : T.Family B c) : q.profile.mask (T.cosieve c) = q.profile := by
  ext d f x
  rw [Behavior.mem_mask]
  constructor
  · exact And.right
  · intro member
    exact ⟨((q.mem_profile f x).mp member).choose, member⟩

end Family

theorem restrictFamily_profile {c : C} (x : X.A.obj c) :
    (T.restrictFamily X x).profile = (Behavior.pure x).mask (T.cosieve c) := by
  ext d f p
  rw [Family.mem_profile, Behavior.mem_mask, Behavior.pure_app_mem]
  exact ⟨fun ⟨h, same⟩ => ⟨h, same⟩, fun ⟨h, same⟩ => ⟨h, same⟩⟩

noncomputable def extendFamily {c : C} (q : T.Family X.A c) : X.A.obj c :=
  X.a.app c q.profile

theorem map_extendFamily {c d : C} (f : c ⟶ d) (q : T.Family X.A c) :
    X.A.map f (T.extendFamily X q) = T.extendFamily X (q.restrict f) :=
  AlgebraOrder.map_action X f q.profile

theorem extendFamily_at_open {c : C} (q : T.Family X.A c) {d : T.Worlds}
    (f : c ⟶ d.obj) : X.A.map f (T.extendFamily X q) = q.app f := by
  change X.A.map f (X.a.app c q.profile) = _
  rw [AlgebraOrder.map_action, Family.profile_at_open]
  exact Algebra.action_pure X d.obj (q.app f)

theorem restrict_extendFamily {c : C} (q : T.Family X.A c) :
    T.restrictFamily X (T.extendFamily X q) = q := by
  ext d f
  exact T.extendFamily_at_open X q f

theorem extend_restrictFamily {c : C} (x : X.A.obj c) :
    T.extendFamily X (T.restrictFamily X x) = cut X (T.cosieve c) x := by
  unfold extendFamily cut
  rw [restrictFamily_profile]

theorem extendFamily_fixed {c : C} (q : T.Family X.A c) :
    (T.determined X).mem c (T.extendFamily X q) := by
  change cut X (T.cosieve c) (X.a.app c q.profile) = X.a.app c q.profile
  rw [Cut.action, Family.profile_mask]

/-- The extension is the least value bounding the compatible open family. -/
theorem extendFamily_le_iff {c : C} (q : T.Family X.A c) (x : X.A.obj c) :
    AlgebraOrder.Le X (T.extendFamily X q) x ↔
      ∀ (d : T.Worlds) (f : c ⟶ d.obj), AlgebraOrder.Le X (q.app f) (X.A.map f x) := by
  rw [extendFamily, AlgebraOrder.action_le_iff]
  constructor
  · intro bound d f
    exact bound d.obj f _ ((q.mem_profile f _).mpr ⟨d.property, rfl⟩)
  · intro bound d f p member
    obtain ⟨h, rfl⟩ := (q.mem_profile f p).mp member
    exact bound ⟨d, h⟩ f

/-- Compatible open families are exactly the cut-fixed elements. -/
noncomputable def fixedFamilyEquiv (c : C) :
    (T.determined X).carrier.obj c ≃ T.Family X.A c where
  toFun x := T.restrictFamily X x.1
  invFun q := ⟨T.extendFamily X q, T.extendFamily_fixed X q⟩
  left_inv x := Subtype.ext ((T.extend_restrictFamily X x.1).trans x.2)
  right_inv := T.restrict_extendFamily X


abbrev familyDiagram := futureFamilyDiagram T.inclusion (T.inclusion ⋙ X.A)

def restrictFamilyNat : X.A ⟶ T.familyDiagram X where
  app _ := ↾fun x => T.restrictFamily X x
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply FutureFamily.ext
    intro e g
    exact (X.A.map_comp_apply f g x).symm

noncomputable def extendFamilyNat : T.familyDiagram X ⟶ X.A where
  app _ := ↾fun q => T.extendFamily X q
  naturality c d f := by
    ext q
    exact (T.map_extendFamily X f q).symm

theorem extendFamily_injective (c : C) : Function.Injective (T.extendFamily X (c := c)) := by
  intro q r same
  have h := congrArg (T.restrictFamily X) same
  simpa only [restrict_extendFamily] using h

/-- The inherited order agrees with coordinatewise comparison on the open. -/
theorem extendFamily_le_extendFamily_iff {c : C} (q r : T.Family X.A c) :
    AlgebraOrder.Le X (T.extendFamily X q) (T.extendFamily X r) ↔
      ∀ (d : T.Worlds) (f : c ⟶ d.obj), AlgebraOrder.Le X (q.app f) (r.app f) := by
  rw [extendFamily_le_iff]
  simp only [extendFamily_at_open]

def familyOrdered : OrderedDiagram C where
  P := T.familyDiagram X
  le q r := AlgebraOrder.Le X (T.extendFamily X q) (T.extendFamily X r)
  refl q := AlgebraOrder.Le.refl X _
  trans := AlgebraOrder.Le.trans
  antisymm h k := T.extendFamily_injective X _ (AlgebraOrder.Le.antisymm h k)
  map_mono := by
    intro c d f q r h
    change AlgebraOrder.Le X (T.extendFamily X (q.restrict f))
      (T.extendFamily X (r.restrict f))
    rw [← map_extendFamily, ← map_extendFamily]
    exact AlgebraOrder.map_monotone X f h

noncomputable def familySup {c : C} (R : Behavior (T.familyDiagram X) c) : T.Family X.A c :=
  T.restrictFamily X (X.a.app c (R.map (T.extendFamilyNat X)))

theorem extendFamily_sup {c : C} (R : Behavior (T.familyDiagram X) c) :
    T.extendFamily X (T.familySup X R) = X.a.app c (R.map (T.extendFamilyNat X)) := by
  rw [familySup, extend_restrictFamily]
  apply Cut.action_fixed
  intro d f x member
  obtain ⟨q, _, rfl⟩ := (Behavior.mem_map (T.extendFamilyNat X) R f x).mp member
  exact T.extendFamily_fixed X q

noncomputable def familySuprema : (T.familyOrdered X).StableSuprema where
  sup := T.familySup X
  upper := by
    intro c R d f q member
    change AlgebraOrder.Le X (T.extendFamily X q)
      (T.extendFamily X ((T.familySup X R).restrict f))
    rw [← map_extendFamily, extendFamily_sup]
    exact AlgebraOrder.action_upper_bound X _ f _
      ((Behavior.mem_map (T.extendFamilyNat X) R f _).mpr ⟨q, member, rfl⟩)
  least := by
    intro c R q bound
    change AlgebraOrder.Le X (T.extendFamily X (T.familySup X R)) (T.extendFamily X q)
    rw [extendFamily_sup]
    apply AlgebraOrder.action_least
    intro d f x member
    obtain ⟨r, hr, rfl⟩ := (Behavior.mem_map (T.extendFamilyNat X) R f x).mp member
    have h := bound d f r hr
    change AlgebraOrder.Le X (T.extendFamily X r) (T.extendFamily X (q.restrict f)) at h
    rwa [← map_extendFamily] at h
  stable := by
    intro c d f R
    apply T.extendFamily_injective X d
    change T.extendFamily X ((T.familySup X R).restrict f) =
      T.extendFamily X (T.familySup X (R.restrict f))
    rw [← map_extendFamily, extendFamily_sup, extendFamily_sup, AlgebraOrder.map_action]
    rfl

noncomputable def familyAlgebra : Algebra C := (T.familySuprema X).algebra

theorem familyAlgebra_action {c : C} (R : Behavior (T.familyDiagram X) c) :
    (T.familyAlgebra X).a.app c R = T.familySup X R := rfl

/-- Least extension preserves the entire profile action. -/
noncomputable def extendFamilyHom : T.familyAlgebra X ⟶ X where
  f := T.extendFamilyNat X
  h := by
    ext c R
    exact (T.extendFamily_sup X R).symm


noncomputable def extendFixedHom : T.familyAlgebra X ⟶ (T.determined X).algebra :=
  (T.determined X).lift (T.extendFamilyHom X) (fun _ q => T.extendFamily_fixed X q)

/-- This is an isomorphism of full algebras, not only of their finite joins. -/
noncomputable def familyFixedIso : T.familyAlgebra X ≅ (T.determined X).algebra :=
  Monad.Algebra.isoMk
    (NatIso.ofComponents (fun c => (T.fixedFamilyEquiv X c).symm.toIso) (by
      intro c d f
      apply ConcreteCategory.hom_ext
      intro q
      apply Subtype.ext
      exact (T.map_extendFamily X f q).symm))
    (T.extendFixedHom X).h

noncomputable def restrictFamilyHom : X ⟶ T.familyAlgebra X :=
  (T.determined X).lift (T.cutHom X) (T.cutHom_determined X) ≫ (T.familyFixedIso X).inv

theorem restrictFamily_cut {c : C} (x : X.A.obj c) :
    T.restrictFamily X (cut X (T.cosieve c) x) = T.restrictFamily X x := by
  rw [← extend_restrictFamily, restrict_extendFamily]

theorem restrictFamilyHom_apply {c : C} (x : X.A.obj c) :
    (T.restrictFamilyHom X).f.app c x = T.restrictFamily X x :=
  T.restrictFamily_cut X x

theorem extend_restrictFamilyHom :
    T.extendFamilyHom X ≫ T.restrictFamilyHom X = 𝟙 (T.familyAlgebra X) := by
  apply Monad.Algebra.Hom.ext
  ext c q
  change (T.restrictFamilyHom X).f.app c (T.extendFamily X q) = q
  rw [restrictFamilyHom_apply, restrict_extendFamily]

theorem restrict_extendFamilyHom :
    T.restrictFamilyHom X ≫ T.extendFamilyHom X = T.cutHom X := by
  apply Monad.Algebra.Hom.ext
  ext c x
  change T.extendFamily X ((T.restrictFamilyHom X).f.app c x) = cut X (T.cosieve c) x
  rw [restrictFamilyHom_apply, extend_restrictFamily]


theorem familyAlgebra_fixed (c : C) (q : (T.familyAlgebra X).A.obj c) :
    (T.determined (T.familyAlgebra X)).mem c q := by
  apply T.extendFamily_injective X c
  change (T.extendFamilyHom X).f.app c (cut (T.familyAlgebra X) (T.cosieve c) q) =
    T.extendFamily X q
  rw [Cut.hom]
  exact T.extendFamily_fixed X q

variable {Y : Algebra C}

/-- Restriction is complete for maps out of a tope-fixed algebra. -/
noncomputable def fixedSourceHomEquiv
    (fixed : ∀ c (y : Y.A.obj c), (T.determined Y).mem c y) :
    (Y ⟶ X) ≃ (Y ⟶ T.familyAlgebra X) where
  toFun h := h ≫ T.restrictFamilyHom X
  invFun h := h ≫ T.extendFamilyHom X
  left_inv h := by
    change (h ≫ T.restrictFamilyHom X) ≫ T.extendFamilyHom X = h
    rw [Category.assoc, restrict_extendFamilyHom]
    apply Monad.Algebra.Hom.ext
    ext c y
    change cut X (T.cosieve c) (h.f.app c y) = h.f.app c y
    rw [← Cut.hom, show cut Y (T.cosieve c) y = y from fixed c y]
  right_inv h := by
    change (h ≫ T.extendFamilyHom X) ≫ T.restrictFamilyHom X = h
    rw [Category.assoc, extend_restrictFamilyHom, Category.comp_id]

/-- Restriction is also complete for maps into a tope-fixed algebra. -/
noncomputable def fixedTargetHomEquiv
    (fixed : ∀ c (y : Y.A.obj c), (T.determined Y).mem c y) :
    (X ⟶ Y) ≃ (T.familyAlgebra X ⟶ Y) where
  toFun h := T.extendFamilyHom X ≫ h
  invFun h := T.restrictFamilyHom X ≫ h
  left_inv h := by
    change T.restrictFamilyHom X ≫ T.extendFamilyHom X ≫ h = h
    rw [← Category.assoc, restrict_extendFamilyHom]
    apply Monad.Algebra.Hom.ext
    ext c x
    change h.f.app c (cut X (T.cosieve c) x) = h.f.app c x
    rw [Cut.hom]
    exact fixed c (h.f.app c x)
  right_inv h := by
    change T.extendFamilyHom X ≫ T.restrictFamilyHom X ≫ h = h
    rw [← Category.assoc, extend_restrictFamilyHom, Category.id_comp]

/-- A map from a fixed algebra is determined by its values at open worlds. -/
theorem hom_ext_of_fixed
    (fixed : ∀ c (y : Y.A.obj c), (T.determined Y).mem c y)
    {h k : Y ⟶ X} (same : ∀ c, T.holds c → h.f.app c = k.f.app c) : h = k := by
  apply (T.fixedSourceHomEquiv X fixed).injective
  apply Monad.Algebra.Hom.ext
  ext c y
  change (T.restrictFamilyHom X).f.app c (h.f.app c y) =
    (T.restrictFamilyHom X).f.app c (k.f.app c y)
  rw [restrictFamilyHom_apply, restrictFamilyHom_apply]
  apply FutureFamily.ext
  intro d f
  change X.A.map f (h.f.app c y) = X.A.map f (k.f.app c y)
  rw [← h.f.naturality_apply, ← k.f.naturality_apply]
  exact congrArg (fun m => m (Y.A.map f y)) (same d.obj d.property)

end MinervaOrder.FutureEvidence.Tope

/-- info: 'MinervaOrder.FutureEvidence.Tope.Worlds' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Worlds

/-- info: 'MinervaOrder.FutureEvidence.Tope.inclusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.inclusion

/-- info: 'MinervaOrder.FutureEvidence.Tope.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Family

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictFamily

/-- info: 'MinervaOrder.FutureEvidence.Tope.Family.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Family.profile

/-- info: 'MinervaOrder.FutureEvidence.Tope.Family.mem_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Family.mem_profile

/-- info: 'MinervaOrder.FutureEvidence.Tope.Family.profile_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Family.profile_restrict

/-- info: 'MinervaOrder.FutureEvidence.Tope.Family.profile_at_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Family.profile_at_open

/-- info: 'MinervaOrder.FutureEvidence.Tope.Family.profile_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Family.profile_mask

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictFamily_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictFamily_profile

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily

/-- info: 'MinervaOrder.FutureEvidence.Tope.map_extendFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.map_extendFamily

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily_at_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily_at_open

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrict_extendFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrict_extendFamily

/-- info: 'MinervaOrder.FutureEvidence.Tope.extend_restrictFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extend_restrictFamily

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily_fixed

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily_le_iff

/-- info: 'MinervaOrder.FutureEvidence.Tope.fixedFamilyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.fixedFamilyEquiv

/-- info: 'MinervaOrder.FutureEvidence.Tope.familyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familyDiagram

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictFamilyNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictFamilyNat

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamilyNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamilyNat

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily_injective

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily_le_extendFamily_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily_le_extendFamily_iff

/-- info: 'MinervaOrder.FutureEvidence.Tope.familyOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familyOrdered

/-- info: 'MinervaOrder.FutureEvidence.Tope.familySup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familySup

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamily_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamily_sup

/-- info: 'MinervaOrder.FutureEvidence.Tope.familySuprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familySuprema

/-- info: 'MinervaOrder.FutureEvidence.Tope.familyAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familyAlgebra

/-- info: 'MinervaOrder.FutureEvidence.Tope.familyAlgebra_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familyAlgebra_action

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFamilyHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFamilyHom

/-- info: 'MinervaOrder.FutureEvidence.Tope.extendFixedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extendFixedHom

/-- info: 'MinervaOrder.FutureEvidence.Tope.familyFixedIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familyFixedIso

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictFamilyHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictFamilyHom

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictFamily_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictFamily_cut

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictFamilyHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictFamilyHom_apply

/-- info: 'MinervaOrder.FutureEvidence.Tope.extend_restrictFamilyHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extend_restrictFamilyHom

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrict_extendFamilyHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrict_extendFamilyHom

/-- info: 'MinervaOrder.FutureEvidence.Tope.familyAlgebra_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.familyAlgebra_fixed

/-- info: 'MinervaOrder.FutureEvidence.Tope.fixedSourceHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.fixedSourceHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Tope.fixedTargetHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.fixedTargetHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Tope.hom_ext_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.hom_ext_of_fixed
