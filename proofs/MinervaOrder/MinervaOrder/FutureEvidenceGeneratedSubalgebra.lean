import MinervaOrder.FutureEvidenceTransparentCore
import MinervaOrder.FutureEvidencePreimage

/-!
# Generation under the complete future action

Seeds generate the least full subalgebra, including world transport and delayed
evidence. Full maps out of it are determined by their values on the seeds.
The seed image need not itself be closed under the action.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

namespace Algebra.Sub

theorem profile_lift {X : Algebra C} (U : Sub X) {c : C} (R : Behavior X.A c)
    (supported : ∀ d (f : c ⟶ d), ∀ x ∈ R.app f, U.mem d x) :
    ∃! S : Behavior U.carrier c, S.map U.inclusion = R := by
  classical
  refine ⟨R.preimage U.inclusion (fun _ => Subtype.val_injective), ?_, ?_⟩
  · apply Behavior.ext
    intro d f
    apply Finset.Subset.antisymm (R.map_preimage_subset _ _ f)
    intro x member
    apply (Behavior.mem_map _ _ _ _).mpr
    refine ⟨⟨x, supported d f x member⟩, ?_, rfl⟩
    exact (Behavior.mem_preimage _ _ _ _ _).mpr member
  · intro S same
    rw [← same, Behavior.preimage_map]

variable (X : Algebra C) (seed : ∀ c, Set (X.A.obj c))

def generated : Sub X where
  mem c x := ∀ U : Sub X, (∀ d y, y ∈ seed d → U.mem d y) → U.mem c x
  map_mem := by
    intro c d f x member U contains
    exact U.map_mem f (member U contains)
  action_mem R members U contains :=
    U.action_mem R fun d f x member => members d f x member U contains

theorem subset_generated {c : C} {x : X.A.obj c} (member : x ∈ seed c) :
    (generated X seed).mem c x :=
  fun _ contains => contains c x member

theorem generated_le (U : Sub X) (contains : ∀ c x, x ∈ seed c → U.mem c x) :
    ∀ c x, (generated X seed).mem c x → U.mem c x :=
  fun _ _ member => member U contains

theorem generated_induction (p : ∀ c, X.A.obj c → Prop)
    (of_seed : ∀ c x, x ∈ seed c → p c x)
    (of_map : ∀ {c d} (f : c ⟶ d) {x}, p c x → p d (X.A.map f x))
    (of_action : ∀ {c} (R : Behavior X.A c),
      (∀ d (f : c ⟶ d), ∀ x ∈ R.app f, p d x) → p c (X.a.app c R))
    {c : C} {x : X.A.obj c} (member : (generated X seed).mem c x) : p c x :=
  member ⟨p, of_map, of_action⟩ of_seed

theorem generated_mono {other : ∀ c, Set (X.A.obj c)}
    (below : ∀ c, seed c ⊆ other c) :
    ∀ c x, (generated X seed).mem c x → (generated X other).mem c x :=
  generated_le X seed _ fun c _ member => subset_generated X other (below c member)

theorem generated_closed (U : Sub X) {c : C} {x : X.A.obj c} :
    (generated X U.mem).mem c x ↔ U.mem c x :=
  ⟨generated_le X U.mem U (fun _ _ member => member) c x,
    subset_generated X U.mem⟩

theorem generated_idempotent {c : C} {x : X.A.obj c} :
    (generated X (generated X seed).mem).mem c x ↔ (generated X seed).mem c x :=
  generated_closed X _

/-- A full map respects generation even when its image is not action-closed. -/
theorem map_generated {Y : Algebra C} (f : X ⟶ Y)
    (target : ∀ c, Set (Y.A.obj c))
    (on_seed : ∀ c x, x ∈ seed c → (generated Y target).mem c (f.f.app c x))
    {c : C} {x : X.A.obj c} (member : (generated X seed).mem c x) :
    (generated Y target).mem c (f.f.app c x) := by
  apply generated_induction X seed (fun c x => (generated Y target).mem c (f.f.app c x))
    on_seed ?_ ?_ member
  · intro c d g x hx
    rw [f.f.naturality_apply]
    exact (generated Y target).map_mem g hx
  · intro c R members
    rw [Algebra.hom_action f c R]
    apply (generated Y target).action_mem
    intro d g y hy
    obtain ⟨x, hx, rfl⟩ := (Behavior.mem_map _ _ _ _).mp hy
    exact members d g x hx

/-- Agreement on seeds determines maps whose domain is the ambient algebra's generated part. -/
theorem maps_agree_on_generated {Y : Algebra C} (f g : X ⟶ Y)
    (on_seed : ∀ c x, x ∈ seed c → f.f.app c x = g.f.app c x)
    {c : C} {x : X.A.obj c} (member : (generated X seed).mem c x) :
    f.f.app c x = g.f.app c x := by
  classical
  apply generated_induction X seed (fun c x => f.f.app c x = g.f.app c x) on_seed ?_ ?_ member
  · intro c d h x same
    rw [f.f.naturality_apply, g.f.naturality_apply, same]
  · intro c R same
    rw [Algebra.hom_action f c R, Algebra.hom_action g c R]
    congr 1
    apply Behavior.ext
    intro d h
    change (R.app h).image (f.f.app d) = (R.app h).image (g.f.app d)
    exact Finset.image_congr (same d h)

theorem generated_hom_ext {Y : Algebra C} (f g : (generated X seed).algebra ⟶ Y)
    (on_seed : ∀ c x (member : x ∈ seed c),
      f.f.app c ⟨x, subset_generated X seed member⟩ =
        g.f.app c ⟨x, subset_generated X seed member⟩) : f = g := by
  classical
  apply Monad.Algebra.Hom.ext
  ext c x
  have agrees : ∀ c x, (generated X seed).mem c x →
      (generated X seed).mem c x ∧
        ∀ member, f.f.app c ⟨x, member⟩ = g.f.app c ⟨x, member⟩ := by
    intro c x member
    apply generated_induction X seed
      (fun c x => (generated X seed).mem c x ∧
        ∀ member, f.f.app c ⟨x, member⟩ = g.f.app c ⟨x, member⟩)
      (fun c x hx => ⟨subset_generated X seed hx, fun _ => on_seed c x hx⟩) ?_ ?_ member
    · intro c d h x same
      refine ⟨(generated X seed).map_mem h same.1, ?_⟩
      intro hx
      have natural := congrArg (Y.A.map h) (same.2 same.1)
      exact (f.f.naturality_apply h ⟨x, same.1⟩).trans
        (natural.trans (g.f.naturality_apply h ⟨x, same.1⟩).symm)
    · intro c R same
      have supported : ∀ d (h : c ⟶ d), ∀ x ∈ R.app h, (generated X seed).mem d x :=
        fun d h x member => (same d h x member).1
      refine ⟨(generated X seed).action_mem R supported, ?_⟩
      intro hx
      obtain ⟨S, lifted, _⟩ := profile_lift (generated X seed) R supported
      have value : (⟨X.a.app c R, hx⟩ : (generated X seed).carrier.obj c) =
          (generated X seed).algebra.a.app c S := by
        apply Subtype.ext
        change X.a.app c R = X.a.app c (S.map _)
        rw [lifted]
      rw [value, Algebra.hom_action, Algebra.hom_action]
      congr 1
      apply Behavior.ext
      intro d h
      apply Finset.image_congr
      intro x member
      exact (same d h x.val (by
        rw [← lifted]
        exact (Behavior.mem_map _ _ _ _).mpr ⟨x, member, rfl⟩)).2 x.property
  exact (agrees c x.val x.property).2 x.property

variable {X}

def generatedImage {Y : Algebra C} (f : X ⟶ Y) : Sub Y :=
  generated Y (fun c => Set.range (f.f.app c))

noncomputable def generatedImageMap {Y : Algebra C} (f : X ⟶ Y) :
    X ⟶ (generatedImage f).algebra :=
  (generatedImage f).lift f fun _ x => subset_generated Y _ ⟨x, rfl⟩

theorem generatedImageMap_incl {Y : Algebra C} (f : X ⟶ Y) :
    generatedImageMap f ≫ (generatedImage f).incl = f :=
  (generatedImage f).lift_incl f _

theorem generatedImageMap_coequalizes {Y Z : Algebra C} (f : X ⟶ Y) (r s : Z ⟶ X)
    (same : r ≫ f = s ≫ f) : r ≫ generatedImageMap f = s ≫ generatedImageMap f := by
  apply (generatedImage f).hom_ext
  simpa only [Category.assoc, generatedImageMap_incl] using same

/-- The generated factor is epic in full algebras; its carrier map need not be surjective. -/
theorem generatedImage_hom_ext {Y Z : Algebra C} (f : X ⟶ Y)
    (g h : (generatedImage f).algebra ⟶ Z)
    (same : generatedImageMap f ≫ g = generatedImageMap f ≫ h) : g = h := by
  apply generated_hom_ext Y (fun c => Set.range (f.f.app c)) g h
  intro c y member
  obtain ⟨x, rfl⟩ := member
  exact congrArg (fun k : X ⟶ Z => k.f.app c x) same

end Algebra.Sub
end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.profile_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.profile_lift

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.subset_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.subset_generated

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_le

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_induction

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_mono

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_closed

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_idempotent

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.map_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.map_generated

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.maps_agree_on_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.maps_agree_on_generated

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_hom_ext

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImageMap

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImageMap_incl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImageMap_incl

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImageMap_coequalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImageMap_coequalizes

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage_hom_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage_hom_ext
