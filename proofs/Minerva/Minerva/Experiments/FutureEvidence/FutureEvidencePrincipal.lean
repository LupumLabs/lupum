import MinervaOrder.FutureEvidenceFreeTransport
import Mathlib.Data.Finite.Sigma

/-!
# Principal delayed profiles

Finite outgoing-arrow sets make every profile a finite union of delayed births.
The hypothesis supplies finiteness, not an executable enumeration of futures.
Parallel arrows remain separate indices; finite-set images merge equal values.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

/-- Finiteness includes all targets and all parallel arrows from a fixed source. -/
class FiniteFutures (C : Type u) [Category.{u} C] : Prop where
  outgoing (c : C) : Finite (Σ d : C, c ⟶ d)

attribute [instance] FiniteFutures.outgoing

theorem FiniteFutures.ofFinite (C : Type u) [Category.{u} C] [Finite C]
    [∀ c d : C, Finite (c ⟶ d)] : FiniteFutures C :=
  ⟨fun _ => inferInstance⟩

variable {C : Type u} [Category.{u} C] [FiniteFutures C]
variable {B D : C ⥤ Type u} {c d e : C}

instance FiniteFutures.hom (c d : C) : Finite (c ⟶ d) :=
  Finite.of_injective (fun f : c ⟶ d => (⟨d, f⟩ : Σ e : C, c ⟶ e))
    (by intro f g h; simpa using h)

noncomputable def Behavior.principal (f : c ⟶ d) (x : B.obj d) : Behavior B c := by
  classical
  letI (a b : C) : Fintype (a ⟶ b) := Fintype.ofFinite _
  refine ⟨fun {e} k => (Finset.univ.filter (fun g : d ⟶ e => f ≫ g = k)).image
    (fun g => B.map g x), ?_⟩
  intro e z k h b member
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp member
  have factor := (Finset.mem_filter.mp hg).2
  refine Finset.mem_image.mpr ⟨g ≫ h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [← Category.assoc, factor]
  · exact B.map_comp_apply g h x

@[simp]
theorem Behavior.mem_principal (f : c ⟶ d) (x : B.obj d) (k : c ⟶ e) (y : B.obj e) :
    y ∈ (principal f x).app k ↔ ∃ g : d ⟶ e, f ≫ g = k ∧ B.map g x = y := by
  classical
  simp [principal]

theorem Behavior.principal_id (x : B.obj c) : principal (𝟙 c) x = pure x := by
  apply Behavior.ext
  intro d f
  ext y
  simp [pure, eq_comm]

theorem Behavior.principal_map (θ : B ⟶ D) (f : c ⟶ d) (x : B.obj d) :
    (principal f x).map θ = principal f (θ.app d x) := by
  classical
  apply Behavior.ext
  intro e k
  ext y
  simp only [map, Finset.mem_image, mem_principal]
  constructor
  · rintro ⟨b, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, (θ.naturality_apply g x).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨B.map g x, ⟨g, hg, rfl⟩, θ.naturality_apply g x⟩

/-- Every delayed generator is already forced by its witness in the profile. -/
theorem Behavior.principal_subset (R : Behavior B c) (f : c ⟶ d) {x : B.obj d}
    (member : x ∈ R.app f) (k : c ⟶ e) : (principal f x).app k ⊆ R.app k := by
  intro y hy
  obtain ⟨g, rfl, rfl⟩ := (mem_principal f x k y).mp hy
  exact R.transport f g member

/-- The finite union covers complete profiles, including witnesses acquired later. -/
theorem Behavior.principal_generation (R : Behavior B c) :
    R = FreeTransport.finUnion (Set.toFinite (Set.univ : Set (Σ d : C, c ⟶ d))).toFinset
      (fun f => FreeTransport.finUnion (R.app f.2) (principal f.2)) := by
  classical
  apply Behavior.ext
  intro d k
  ext y
  simp only [FreeTransport.finUnion, Finset.mem_biUnion, Set.Finite.mem_toFinset,
    Set.mem_univ, true_and, mem_principal]
  constructor
  · intro member
    exact ⟨⟨d, k⟩, y, member, 𝟙 d, Category.comp_id k, B.map_id_apply d y⟩
  · rintro ⟨⟨e, f⟩, x, member, g, rfl, rfl⟩
    exact R.transport f g member

/-- A square retains both outgoing arrows, even when their endpoints coincide. -/
structure FutureSquare (f : c ⟶ d) (h : c ⟶ e) where
  target : C
  right : d ⟶ target
  bottom : e ⟶ target
  commutes : f ≫ right = h ≫ bottom

instance FutureSquare.finite (f : c ⟶ d) (h : c ⟶ e) : Finite (FutureSquare f h) := by
  letI (out : Σ z : C, d ⟶ z) : Finite { k : e ⟶ out.1 // f ≫ out.2 = h ≫ k } :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let encoding : FutureSquare f h ≃
      (Σ out : Σ z : C, d ⟶ z, { k : e ⟶ out.1 // f ≫ out.2 = h ≫ k }) := {
    toFun := fun s => ⟨⟨s.target, s.right⟩, s.bottom, s.commutes⟩
    invFun := fun s => ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
    left_inv := by intro s; rfl
    right_inv := by intro s; rfl
  }
  exact Finite.of_injective encoding encoding.injective

theorem Behavior.principal_restrict (f : c ⟶ d) (h : c ⟶ e) (x : B.obj d) :
    (principal f x).restrict h =
      FreeTransport.finUnion (Set.toFinite (Set.univ : Set (FutureSquare f h))).toFinset
        (fun s => principal s.bottom (B.map s.right x)) := by
  classical
  apply Behavior.ext
  intro z k
  ext y
  simp only [restrict, mem_principal, FreeTransport.finUnion, Finset.mem_biUnion,
    Set.Finite.mem_toFinset, Set.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨z, g, k, hg⟩, 𝟙 z, Category.comp_id k, B.map_id_apply z (B.map g x)⟩
  · rintro ⟨s, g, hg, rfl⟩
    refine ⟨s.right ≫ g, ?_, B.map_comp_apply s.right g x⟩
    rw [← Category.assoc, s.commutes, Category.assoc, hg]

theorem Behavior.principal_join (f : c ⟶ d) (g : d ⟶ e) (x : B.obj e) :
    (principal f (principal g x)).join = principal (f ≫ g) x := by
  classical
  apply Behavior.ext
  intro z k
  ext y
  simp only [join, Finset.mem_biUnion, mem_principal]
  constructor
  · rintro ⟨R, ⟨h, hh, rfl⟩, hy⟩
    change y ∈ (principal g x).app (h ≫ 𝟙 z) at hy
    obtain ⟨a, ha, rfl⟩ := (mem_principal g x (h ≫ 𝟙 z) y).mp hy
    refine ⟨a, ?_, rfl⟩
    simpa only [Category.assoc, ha, Category.comp_id] using hh
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(principal g x).restrict (g ≫ a), ⟨g ≫ a, ?_, rfl⟩, ?_⟩
    · simpa only [Category.assoc] using ha
    · change B.map a x ∈ (principal g x).app ((g ≫ a) ≫ 𝟙 z)
      exact (mem_principal _ _ _ _).mpr ⟨a, (Category.comp_id _).symm, rfl⟩

/-- Context values determine the lifted target of each outgoing base arrow. -/
def elementsOutgoingEquiv (Γ : C ⥤ Type u) (x : Γ.Elements) :
    (Σ y : Γ.Elements, x ⟶ y) ≃ (Σ d : C, x.1 ⟶ d) where
  toFun p := ⟨p.1.1, p.2.val⟩
  invFun p := ⟨⟨p.1, Γ.map p.2 x.2⟩, p.2, rfl⟩
  left_inv := by
    rintro ⟨⟨d, y⟩, f, hf⟩
    dsimp at f
    dsimp at hf
    refine Sigma.ext (Sigma.ext rfl (heq_of_eq hf)) ?_
    exact (Subtype.heq_iff_coe_eq
      (fun k => Iff.of_eq (congrArg (fun y => Γ.map k x.2 = y) hf))).mpr rfl
  right_inv := by intro p; rfl

instance FiniteFutures.elements (Γ : C ⥤ Type u) : FiniteFutures Γ.Elements where
  outgoing x := Finite.of_injective (elementsOutgoingEquiv Γ x)
    (elementsOutgoingEquiv Γ x).injective

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.FiniteFutures.ofFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FiniteFutures.ofFinite

/-- info: 'MinervaOrder.FutureEvidence.FiniteFutures.hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FiniteFutures.hom

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_principal

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal_id

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal_map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal_subset

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal_generation

/-- info: 'MinervaOrder.FutureEvidence.FutureSquare.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FutureSquare.finite

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal_restrict

/-- info: 'MinervaOrder.FutureEvidence.Behavior.principal_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.principal_join

/-- info: 'MinervaOrder.FutureEvidence.elementsOutgoingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.elementsOutgoingEquiv

/-- info: 'MinervaOrder.FutureEvidence.FiniteFutures.elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FiniteFutures.elements
