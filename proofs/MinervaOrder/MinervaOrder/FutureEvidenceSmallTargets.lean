import MinervaOrder.FutureEvidenceGeneratedBound
import Mathlib.Logic.Equiv.Set

/-! Full algebras coded on subsets of a fixed small carrier. -/

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory Cardinal

universe u

variable (C : Type u) [Category.{u} C] (R : Type u)

/-- The carrier sets and all arrow maps live in the same universe as the reservoir. -/
structure CarrierCode : Type u where
  obj : C → Set R
  map : ∀ {c d : C}, (c ⟶ d) → obj c → obj d
  map_id : ∀ c x, map (𝟙 c) x = x
  map_comp : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) x,
    map (f ≫ g) x = map g (map f x)

def CarrierCode.diagram (K : CarrierCode C R) : C ⥤ Type u where
  obj c := K.obj c
  map f := ↾K.map f
  map_id c := by apply ConcreteCategory.hom_ext; intro x; exact K.map_id c x
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; exact K.map_comp f g x

/-- Full action data, rather than just a code for the underlying carrier. -/
structure Code : Type u extends CarrierCode C R where
  action : FutureEvidence.diagram toCarrierCode.diagram ⟶ toCarrierCode.diagram
  unit : FutureEvidence.unit toCarrierCode.diagram ≫ action = 𝟙 _
  assoc : multiplication toCarrierCode.diagram ≫ action = FutureEvidence.map action ≫ action

def Code.algebra (K : Code C R) : Algebra C where
  A := K.toCarrierCode.diagram
  a := K.action
  unit := K.unit
  assoc := K.assoc

variable {C R}

private noncomputable def recodedCarrier (X : Algebra C)
    (e : ∀ c, X.A.obj c ↪ R) : CarrierCode C R where
  obj c := Set.range (e c)
  map {c d} f x := (Equiv.ofInjective (e d) (e d).injective)
    (X.A.map f ((Equiv.ofInjective (e c) (e c).injective).symm x))
  map_id c x := by simp
  map_comp f g x := by simp

private noncomputable def recodedIso (X : Algebra C) (e : ∀ c, X.A.obj c ↪ R) :
    X.A ≅ (recodedCarrier X e).diagram :=
  NatIso.ofComponents
    (fun c => (Equiv.ofInjective (e c) (e c).injective).toIso)
    (by intro c d f; ext x; simp [CarrierCode.diagram, recodedCarrier])

set_option backward.isDefEq.respectTransparency false in
private noncomputable def transported (X : Algebra C) {B : C ⥤ Type u}
    (e : X.A ≅ B) : Algebra C where
  A := B
  a := monad.map e.inv ≫ X.a ≫ e.hom
  unit := by
    rw [← Category.assoc, ← monad.η.naturality, Functor.id_map, Category.assoc,
      X.unit_assoc]
    exact e.inv_hom_id
  assoc := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← monad.μ.naturality_assoc, Functor.comp_map, X.assoc_assoc]
    simp only [← Functor.map_comp_assoc, e.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def transportedIso (X : Algebra C) {B : C ⥤ Type u}
    (e : X.A ≅ B) : X ≅ transported X e :=
  Monad.Algebra.isoMk e (by
    change monad.map e.hom ≫ monad.map e.inv ≫ X.a ≫ e.hom = _
    rw [← CategoryTheory.Functor.map_comp_assoc, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp])

private noncomputable def recoded (X : Algebra C) (e : ∀ c, X.A.obj c ↪ R) : Code C R where
  toCarrierCode := recodedCarrier X e
  action := (transported X (recodedIso X e)).a
  unit := (transported X (recodedIso X e)).unit
  assoc := (transported X (recodedIso X e)).assoc

/-- A total-carrier bound supplies an isomorphic code without enlarging the universe. -/
theorem exists_code (X : Algebra C) (small : #(Σ c, X.A.obj c) ≤ #R) :
    ∃ K : Code C R, Nonempty (X ≅ K.algebra) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp small
  let emb : ∀ c, X.A.obj c ↪ R := fun c =>
    ⟨fun x => e ⟨c, x⟩, fun _ _ same =>
      (sigma_mk_injective (i := c)) (e.injective same)⟩
  exact ⟨recoded X emb, ⟨transportedIso X (recodedIso X emb)⟩⟩

/-- A fixed carrier sufficient to code every generated image out of `X`. -/
noncomputable def generationCarrier (X : Algebra C) : Type u :=
  ((2 : Cardinal.{u}) ^ Sub.generationBudget X).out

variable {X Y : Algebra C}

/-- A small family of coequalizing maps, including all full action data. -/
structure CoequalizingCode (r s : X ⟶ Y) : Type u where
  target : Code C (generationCarrier Y)
  hom : Y ⟶ target.algebra
  condition : r ≫ hom = s ≫ hom

/-- Every coequalizing map factors through a member of the small coded family. -/
theorem exists_coequalizing_factor (r s : X ⟶ Y) {Z : Algebra C} (f : Y ⟶ Z)
    (same : r ≫ f = s ≫ f) :
    ∃ K : CoequalizingCode r s, ∃ g : K.target.algebra ⟶ Z, K.hom ≫ g = f := by
  have small : #(Σ c, (Sub.generatedImage f).algebra.A.obj c) ≤ #(generationCarrier Y) := by
    rw [generationCarrier, Cardinal.mk_out]
    exact Sub.generatedImage_cardinal_le_budget f
  obtain ⟨K, ⟨e⟩⟩ := exists_code (Sub.generatedImage f).algebra small
  let k : CoequalizingCode r s := {
    target := K
    hom := Sub.generatedImageMap f ≫ e.hom
    condition := by
      rw [← Category.assoc, ← Category.assoc,
        Sub.generatedImageMap_coequalizes f r s same] }
  refine ⟨k, e.inv ≫ (Sub.generatedImage f).incl, ?_⟩
  change (Sub.generatedImageMap f ≫ e.hom) ≫ e.inv ≫ _ = f
  simp only [Category.assoc, e.hom_inv_id_assoc, Sub.generatedImageMap_incl]

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.CarrierCode' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.CarrierCode

/-- info: 'MinervaOrder.FutureEvidence.Algebra.CarrierCode.diagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.CarrierCode.diagram

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Code

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Code.algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Code.algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.exists_code

/-- info: 'MinervaOrder.FutureEvidence.Algebra.generationCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.generationCarrier

/-- info: 'MinervaOrder.FutureEvidence.Algebra.CoequalizingCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.CoequalizingCode

/-- info: 'MinervaOrder.FutureEvidence.Algebra.exists_coequalizing_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.exists_coequalizing_factor
