import MinervaOrder.FutureEvidenceAlgebra
import Mathlib.Data.Finset.Preimage

/-!
# Native inverse images along componentwise injections

Inverse image retains the complete future, including witnesses without a
current preimage. Endpoint finiteness uses injectivity, not a finite carrier.
The resulting map is an actual morphism of free native algebras.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A B D : C ⥤ Type u}

noncomputable def Behavior.preimage (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c : C}
    (R : Behavior B c) : Behavior A c := by
  classical
  refine ⟨fun {d} f => (R.app f).preimage (i.app d) (injective d).injOn, ?_⟩
  intro d e f g a member
  apply Finset.mem_preimage.mpr
  rw [i.naturality_apply]
  exact R.transport f g (Finset.mem_preimage.mp member)

@[simp]
theorem Behavior.mem_preimage (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c d : C}
    (R : Behavior B c) (f : c ⟶ d) (a : A.obj d) :
    a ∈ (R.preimage i injective).app f ↔ i.app d a ∈ R.app f :=
  Finset.mem_preimage (hf := (injective d).injOn)

theorem Behavior.preimage_restrict (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c d : C}
    (R : Behavior B c) (f : c ⟶ d) :
    (R.preimage i injective).restrict f = (R.restrict f).preimage i injective := rfl

noncomputable def preimage (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) : diagram B ⟶ diagram A where
  app _ := ↾fun R => R.preimage i injective
  naturality _ _ _ := rfl

theorem Behavior.preimage_join (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c : C}
    (Z : Behavior (diagram B) c) :
    Z.join.preimage i injective = (Z.map (FutureEvidence.preimage i injective)).join := by
  classical
  apply Behavior.ext
  intro d f
  ext a
  simp only [Behavior.mem_preimage, Behavior.join, Behavior.map,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨R, member, ha⟩
    exact ⟨R.preimage i injective, ⟨R, member, rfl⟩,
      (Behavior.mem_preimage i injective R (𝟙 d) a).mpr ha⟩
  · rintro ⟨R, ⟨T, member, rfl⟩, ha⟩
    exact ⟨T, member, (Behavior.mem_preimage i injective T (𝟙 d) a).mp ha⟩

/-- The certificate is the full native action equation, including delayed outer evidence. -/
noncomputable def freePreimage (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) :
    monad.free.obj B ⟶ monad.free.obj A where
  f := preimage i injective
  h := by
    ext c Z
    exact (Z.preimage_join i injective).symm

theorem Behavior.preimage_map (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c : C}
    (R : Behavior A c) : (R.map i).preimage i injective = R := by
  classical
  apply Behavior.ext
  intro d f
  ext a
  simp only [Behavior.mem_preimage, Behavior.map, Finset.mem_image]
  exact ⟨fun ⟨b, hb, same⟩ => (injective d same) ▸ hb,
    fun ha => ⟨a, ha, rfl⟩⟩

theorem Behavior.map_preimage_subset (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c d : C}
    (R : Behavior B c) (f : c ⟶ d) :
    ((R.preimage i injective).map i).app f ⊆ R.app f := by
  classical
  intro b member
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
  exact (Behavior.mem_preimage i injective R f a).mp ha

theorem free_map_preimage (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) :
    monad.free.map i ≫ freePreimage i injective = 𝟙 (monad.free.obj A) := by
  apply Monad.Algebra.Hom.ext
  ext c R
  exact R.preimage_map i injective

theorem Behavior.preimage_id {c : C} (R : Behavior A c) :
    R.preimage (𝟙 A) (fun _ => Function.injective_id) = R := by
  apply Behavior.ext
  intro d f
  ext a
  exact Behavior.mem_preimage _ _ R f a

theorem Behavior.preimage_comp (i : A ⟶ B) (j : B ⟶ D)
    (hi : ∀ c, Function.Injective (i.app c))
    (hj : ∀ c, Function.Injective (j.app c)) {c : C} (R : Behavior D c) :
    R.preimage (i ≫ j) (fun c => (hj c).comp (hi c)) =
      (R.preimage j hj).preimage i hi := by
  apply Behavior.ext
  intro d f
  ext a
  simp only [Behavior.mem_preimage]
  rfl

theorem freePreimage_comp (i : A ⟶ B) (j : B ⟶ D)
    (hi : ∀ c, Function.Injective (i.app c))
    (hj : ∀ c, Function.Injective (j.app c)) :
    freePreimage (i ≫ j) (fun c => (hj c).comp (hi c)) =
      freePreimage j hj ≫ freePreimage i hi := by
  apply Monad.Algebra.Hom.ext
  ext c R
  exact R.preimage_comp i j hi hj

variable {C' : Type u} [Category.{u} C']

/-- Reindexing retains the same preimage at every selected future arrow. -/
theorem Behavior.preimage_precompose (J : C' ⥤ C) (i : A ⟶ B)
    (injective : ∀ c, Function.Injective (i.app c)) {c : C'}
    (R : Behavior B (J.obj c)) :
    (R.preimage i injective).precompose J =
      (R.precompose J).preimage (Functor.whiskerLeft J i)
        (fun d => injective (J.obj d)) := rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_preimage

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage_restrict

/-- info: 'MinervaOrder.FutureEvidence.preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.preimage

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage_join

/-- info: 'MinervaOrder.FutureEvidence.freePreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.freePreimage

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage_map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.map_preimage_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.map_preimage_subset

/-- info: 'MinervaOrder.FutureEvidence.free_map_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.free_map_preimage

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage_id

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage_comp

/-- info: 'MinervaOrder.FutureEvidence.freePreimage_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.freePreimage_comp

/-- info: 'MinervaOrder.FutureEvidence.Behavior.preimage_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.preimage_precompose
