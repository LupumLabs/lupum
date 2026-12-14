import MinervaOrder.FutureEvidenceReturnDisplay
import MinervaOrder.FutureEvidenceKleisliCoherence
import MinervaOrder.FutureEvidenceReturnRule

/-!
# Effectful maps retaining the displayed return index

Every future output keeps the input's projected value. Empty and delayed
outputs are allowed; the invariant does not require a deterministic witness.
-/

namespace MinervaOrder.FutureEvidence.ReturnDisplay

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A X Y Z W : C ⥤ Type u}

structure Kernel (π : X ⟶ A) (ρ : Y ⟶ A) where
  map : X ⟶ diagram Y
  support : ∀ {c d : C} (x : X.obj c) (f : c ⟶ d) (y : Y.obj d),
    y ∈ (map.app c x).app f → ρ.app d y = A.map f (π.app c x)

namespace Kernel

variable {π : X ⟶ A} {ρ : Y ⟶ A} {τ : Z ⟶ A} {υ : W ⟶ A}

@[ext]
theorem ext {h k : Kernel π ρ} (same : h.map = k.map) : h = k := by
  cases h
  cases k
  cases same
  rfl

theorem projection_included (h : Kernel π ρ) (c : C) (x : X.obj c) :
    ((h.map.app c x).map ρ).Included (Behavior.pure (π.app c x)) := by
  intro d f a member
  obtain ⟨y, hy, rfl⟩ := (Behavior.mem_map _ _ _ _).mp member
  exact (Behavior.pure_app_mem _ f _).mpr (h.support x f y hy)

/-- Equality of projected profiles additionally requires coverage at every future. -/
theorem projection_eq_pure_iff (h : Kernel π ρ) (c : C) (x : X.obj c) :
    (h.map.app c x).map ρ = Behavior.pure (π.app c x) ↔
      ∀ (d : C) (f : c ⟶ d), ((h.map.app c x).app f).Nonempty := by
  constructor
  · intro same d f
    have member : A.map f (π.app c x) ∈ ((h.map.app c x).map ρ).app f := by
      rw [same]
      exact (Behavior.pure_app_mem _ f _).mpr rfl
    obtain ⟨y, hy, _⟩ := (Behavior.mem_map _ _ _ _).mp member
    exact ⟨y, hy⟩
  · intro covers
    apply Behavior.ext
    intro d f
    apply Finset.Subset.antisymm (h.projection_included c x d f)
    intro a member
    obtain ⟨y, hy⟩ := covers d f
    have same := (Behavior.pure_app_mem _ f a).mp member
    exact (Behavior.mem_map _ _ _ _).mpr ⟨y, hy, (h.support x f y hy).trans same.symm⟩

def ofMap (h : Over.mk π ⟶ Over.mk ρ) : Kernel π ρ where
  map := h.left ≫ unit Y
  support x f y member := by
    have same := (Behavior.pure_app_mem _ f y).mp member
    rw [same]
    change ρ.app _ (Y.map f (h.left.app _ x)) = _
    rw [ρ.naturality_apply]
    exact congrArg (A.map f) (congrArg (fun k => k.app _ x) h.w)

def id (π : X ⟶ A) : Kernel π π := ofMap (𝟙 (Over.mk π))

noncomputable def comp (h : Kernel π ρ) (k : Kernel ρ τ) : Kernel π τ where
  map := KleisliRefinement.composeKernel h.map k.map
  support x f z member := by
    classical
    change z ∈ ((Safety.kleisli k.map).app _ (h.map.app _ x)).app f at member
    rw [Safety.kleisli_component] at member
    obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp member
    have step := k.support y (𝟙 _) z hz
    simpa only [A.map_id, types_id_apply] using step.trans
      (by simpa only [A.map_id, types_id_apply] using h.support x f y hy)

theorem id_comp (h : Kernel π ρ) : (id π).comp h = h := by
  apply ext
  exact KleisliRefinement.unit_kleisli h.map

theorem comp_id (h : Kernel π ρ) : h.comp (id ρ) = h := by
  apply ext
  change h.map ≫ Safety.kleisli (unit Y) = h.map
  rw [KleisliRefinement.kleisli_unit, Category.comp_id]

theorem comp_assoc (h : Kernel π ρ) (k : Kernel ρ τ) (l : Kernel τ υ) :
    (h.comp k).comp l = h.comp (k.comp l) := by
  apply ext
  change (h.map ≫ Safety.kleisli k.map) ≫ Safety.kleisli l.map =
    h.map ≫ Safety.kleisli (KleisliRefinement.composeKernel k.map l.map)
  rw [KleisliRefinement.kleisli_composition, Category.assoc]

def empty (π : X ⟶ A) (ρ : Y ⟶ A) : Kernel π ρ where
  map := { app := fun _ => ↾fun _ => Behavior.empty }
  support _ _ _ member := False.elim (Finset.notMem_empty _ member)

theorem empty_comp (k : Kernel ρ τ) : (empty π ρ).comp k = empty π τ := by
  apply ext
  ext c x
  apply Behavior.ext
  intro d f
  change ((Safety.kleisli k.map).app c Behavior.empty).app f = ∅
  rw [Safety.kleisli_component]
  simp only [Behavior.empty, Finset.biUnion_empty]

theorem comp_empty (h : Kernel π ρ) : h.comp (empty ρ τ) = empty π τ := by
  classical
  apply ext
  ext c x
  apply Behavior.ext
  intro d f
  change ((Safety.kleisli (empty ρ τ).map).app c (h.map.app c x)).app f = ∅
  rw [Safety.kleisli_component]
  change ((h.map.app c x).app f).biUnion (fun _ => ∅) = ∅
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z member
  obtain ⟨_, _, impossible⟩ := Finset.mem_biUnion.mp member
  exact Finset.notMem_empty z impossible

noncomputable def union (h k : Kernel π ρ) : Kernel π ρ where
  map :=
    { app := fun c => ↾fun x => (h.map.app c x).union (k.map.app c x)
      naturality := by
        intro c d f
        apply ConcreteCategory.hom_ext
        intro x
        change (h.map.app d (X.map f x)).union (k.map.app d (X.map f x)) = _
        rw [h.map.naturality_apply, k.map.naturality_apply]
        exact (Behavior.restrict_union _ _ f).symm }
  support x f y member := by
    classical
    rcases Finset.mem_union.mp member with member | member
    · exact h.support x f y member
    · exact k.support x f y member

theorem union_self (h : Kernel π ρ) : h.union h = h := by
  apply ext
  ext c x
  exact Behavior.union_self _

/-- Enumerate the finite fiber at every future, including witnesses acquired later. -/
noncomputable def enumerate (π : X ⟶ A) (ρ : Y ⟶ A)
    (finite : ∀ c a, Set.Finite {y : Y.obj c | ρ.app c y = a}) : Kernel π ρ where
  map :=
    { app := fun c => ↾fun x =>
        { app := fun {d} f => (finite d (A.map f (π.app c x))).toFinset
          transport := by
            intro d e f g y member
            have same := (Set.Finite.mem_toFinset _).mp member
            apply (Set.Finite.mem_toFinset _).mpr
            change ρ.app e (Y.map g y) = A.map (f ≫ g) (π.app c x)
            rw [ρ.naturality_apply, same, A.map_comp_apply] }
      naturality := by
        intro c d f
        apply ConcreteCategory.hom_ext
        intro x
        apply Behavior.ext
        intro e g
        apply Finset.ext
        intro y
        change y ∈ (finite e (A.map g (π.app d (X.map f x)))).toFinset ↔
          y ∈ (finite e (A.map (f ≫ g) (π.app c x))).toFinset
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        change (ρ.app e y = A.map g (π.app d (X.map f x))) ↔
          (ρ.app e y = A.map (f ≫ g) (π.app c x))
        rw [π.naturality_apply, A.map_comp_apply] }
  support {c d} x f y member := (finite d (A.map f (π.app c x))).mem_toFinset.mp member

theorem mem_enumerate (finite : ∀ c a, Set.Finite {y : Y.obj c | ρ.app c y = a})
    {c d : C} (x : X.obj c) (f : c ⟶ d) (y : Y.obj d) :
    y ∈ ((enumerate π ρ finite).map.app c x).app f ↔ ρ.app d y = A.map f (π.app c x) :=
  (finite d (A.map f (π.app c x))).mem_toFinset

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
noncomputable def liftProfile (h : Kernel π ρ)
    (x : (totalFunctor (tail A)).Elements) (w : (totalFamily π).obj x) :
    Behavior (totalFamily ρ) x where
  app {y} f := ((h.map.app x.1 w.val).app f.val).subtype
    (fun b => y.2.1 = Behavior.pure (ρ.app y.1 b))
  transport := by
    intro y z f g b member
    apply Finset.mem_subtype.mpr
    exact (h.map.app x.1 w.val).transport f.val g.val (Finset.mem_subtype.mp member)

theorem mem_liftProfile (h : Kernel π ρ)
    {x y : (totalFunctor (tail A)).Elements} (w : (totalFamily π).obj x)
    (f : x ⟶ y) (b : (totalFamily ρ).obj y) :
    b ∈ (h.liftProfile x w).app f ↔ b.val ∈ (h.map.app x.1 w.val).app f.val :=
  by classical exact Finset.mem_subtype

def witness (h : Kernel π ρ) {x y : (totalFunctor (tail A)).Elements}
    (w : (totalFamily π).obj x) (f : x ⟶ y) (b : Y.obj y.1)
    (member : b ∈ (h.map.app x.1 w.val).app f.val) : (totalFamily ρ).obj y :=
  ⟨b, ((totalFamily π).map f w).property.trans (congrArg Behavior.pure
    ((π.naturality_apply f.val w.val).trans (h.support w.val f.val b member).symm))⟩

open scoped Classical in
theorem liftProfile_complete (h : Kernel π ρ) {x y : (totalFunctor (tail A)).Elements}
    (w : (totalFamily π).obj x) (f : x ⟶ y) :
    ((h.liftProfile x w).app f).image Subtype.val = (h.map.app x.1 w.val).app f.val := by
  classical
  apply Finset.ext
  intro b
  constructor
  · intro member
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
    exact (mem_liftProfile h w f a).mp ha
  · intro member
    exact Finset.mem_image.mpr ⟨h.witness w f b member,
      (mem_liftProfile h w f _).mpr member, rfl⟩

noncomputable def lift (h : Kernel π ρ) : totalFamily π ⟶ diagram (totalFamily ρ) where
  app x := ↾h.liftProfile x
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro w
    apply Behavior.ext
    intro z g
    apply Finset.ext
    intro b
    change b ∈ (h.liftProfile y ((totalFamily π).map f w)).app g ↔
      b ∈ (h.liftProfile x w).app (f ≫ g)
    rw [mem_liftProfile, mem_liftProfile]
    have natural := h.map.naturality_apply f.val w.val
    change h.map.app y.1 (X.map f.val w.val) = (h.map.app x.1 w.val).restrict f.val at natural
    exact iff_of_eq (congrArg (fun R : Behavior Y y.1 => b.val ∈ R.app g.val) natural)

noncomputable def algebraMap (h : Kernel π ρ) : positiveMotive π ⟶ positiveMotive ρ :=
  (Algebra.homEquiv (totalFamily π) (positiveMotive ρ)).symm h.lift

theorem algebraMap_pure (h : Kernel π ρ)
    (x : (totalFunctor (tail A)).Elements) (w : (totalFamily π).obj x) :
    h.algebraMap.f.app x (Behavior.pure w) = h.liftProfile x w :=
  congrArg (fun k => k.app x w) ((Algebra.homEquiv (totalFamily π) (positiveMotive ρ)).apply_symm_apply h.lift)

theorem algebraMap_mem (h : Kernel π ρ)
    {x y : (totalFunctor (tail A)).Elements} (v : Behavior (totalFamily π) x)
    (f : x ⟶ y) (b : (totalFamily ρ).obj y) :
    b ∈ (h.algebraMap.f.app x v).app f ↔
      ∃ w ∈ v.app f, b.val ∈ (h.map.app y.1 w.val).app (𝟙 y.1) := by
  classical
  change b ∈ ((Safety.kleisli h.lift).app x v).app f ↔ _
  rw [Safety.kleisli_component, Finset.mem_biUnion]
  change (∃ w ∈ v.app f, b ∈ (h.liftProfile y w).app (𝟙 y)) ↔ _
  simp only [mem_liftProfile]
  rfl

private theorem profile_ext {D : C ⥤ Type u} (θ : D ⟶ totalFunctor (tail A)) {x : D.Elements}
    {R S : Behavior (totalFamily ρ) ((CategoryOfElements.map θ).obj x)}
    (same : ∀ (y : D.Elements) (f : x ⟶ y),
      R.app ((CategoryOfElements.map θ).map f) = S.app ((CategoryOfElements.map θ).map f)) : R = S := by
  have eq : R.precompose (CategoryOfElements.map θ) = S.precompose (CategoryOfElements.map θ) :=
    Behavior.ext same
  have lifted := congrArg (fun v => v.extendContext θ) eq
  simpa only [Behavior.extendContext_precompose] using lifted

set_option backward.isDefEq.respectTransparency false in
noncomputable def positiveMap (h : Kernel π ρ) : PositiveMap (positiveFamily π) (positiveFamily ρ) where
  map := h.algebraMap
  preserves := by
    classical
    apply Monad.Algebra.Hom.ext
    ext x v
    apply profile_ext (largerTail (tail A))
    intro y f
    apply Finset.ext
    intro b
    change b ∈ ((positiveTransport ρ).f.app x (h.algebraMap.f.app _ v)).app
        ((CategoryOfElements.map (largerTail (tail A))).map f) ↔
      b ∈ (h.algebraMap.f.app _ ((positiveTransport π).f.app x v)).app
        ((CategoryOfElements.map (largerTail (tail A))).map f)
    rw [positiveTransport_future, algebraMap_mem]
    constructor
    · rintro ⟨lower, member, same⟩
      obtain ⟨w, hw, hb⟩ := (algebraMap_mem h v _ lower).mp member
      change lower.val = b.val at same
      rw [same] at hb
      have projection : ρ.app y.1 b.val = π.app y.1 w.val := by
        exact (h.support (c := y.1) w.val (𝟙 y.1) b.val hb).trans
          (A.map_id_apply y.1 (π.app y.1 w.val))
      let upper : (upperFamily π).obj y := ⟨w.val, b.property.trans (congrArg Behavior.pure projection)⟩
      exact ⟨upper, (positiveTransport_future π f v upper).mpr ⟨w, hw, rfl⟩, hb⟩
    · rintro ⟨upper, member, hb⟩
      obtain ⟨w, hw, same⟩ := (positiveTransport_future π f v upper).mp member
      change w.val = upper.val at same
      change b.val ∈ (h.map.app y.1 upper.val).app (𝟙 y.1) at hb
      rw [← same] at hb
      have projection : ρ.app y.1 b.val = π.app y.1 w.val := by
        exact (h.support (c := y.1) w.val (𝟙 y.1) b.val hb).trans
          (A.map_id_apply y.1 (π.app y.1 w.val))
      let lower : (lowerFamily ρ).obj y := ⟨b.val, w.property.trans (congrArg Behavior.pure projection.symm)⟩
      exact ⟨lower, (algebraMap_mem h v _ lower).mpr ⟨w, hw, hb⟩, rfl⟩

theorem positiveMap_pure (h : Kernel π ρ)
    (x : (totalFunctor (tail A)).Elements) (w : (totalFamily π).obj x) :
    h.positiveMap.map.f.app x (Behavior.pure w) = h.liftProfile x w :=
  h.algebraMap_pure x w

set_option backward.isDefEq.respectTransparency false in
theorem positiveMap_ofMap (h : Over.mk π ⟶ Over.mk ρ) :
    (ofMap h).positiveMap = ReturnDisplay.positiveMap π h := by
  apply PositiveMap.ext
  apply (Algebra.homEquiv (totalFamily π) (positiveMotive ρ)).injective
  ext x w
  change (ofMap h).algebraMap.f.app x (Behavior.pure w) =
    (ReturnDisplay.positiveMap π h).map.f.app x (Behavior.pure w)
  rw [algebraMap_pure, ReturnDisplay.positiveMap_pure]
  apply Behavior.ext
  intro y f
  apply Finset.ext
  intro b
  rw [mem_liftProfile, Behavior.pure_app_mem]
  change b.val ∈ (Behavior.pure (h.left.app x.1 w.val)).app f.val ↔ _
  rw [Behavior.pure_app_mem]
  exact ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩

theorem positiveMap_id (π : X ⟶ A) :
    (id π).positiveMap = PositiveMap.id (positiveFamily π) :=
  (positiveMap_ofMap (𝟙 (Over.mk π))).trans (ReturnDisplay.positiveMap_id π)

set_option backward.isDefEq.respectTransparency false in
theorem positiveMap_comp (h : Kernel π ρ) (k : Kernel ρ τ) :
    (h.comp k).positiveMap = h.positiveMap.comp k.positiveMap := by
  classical
  apply PositiveMap.ext
  apply (Algebra.homEquiv (totalFamily π) (positiveMotive τ)).injective
  ext x w
  change (h.comp k).algebraMap.f.app x (Behavior.pure w) =
    k.algebraMap.f.app x (h.algebraMap.f.app x (Behavior.pure w))
  rw [algebraMap_pure, algebraMap_pure]
  apply Behavior.ext
  intro y f
  apply Finset.ext
  intro b
  rw [mem_liftProfile, algebraMap_mem]
  change b.val ∈ ((Safety.kleisli k.map).app x.1 (h.map.app x.1 w.val)).app f.val ↔ _
  rw [Safety.kleisli_component, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨h.witness w f a ha, (mem_liftProfile h w f _).mpr ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a.val, (mem_liftProfile h w f a).mp ha, hb⟩

set_option backward.isDefEq.respectTransparency false in
theorem positiveMap_injective : Function.Injective (fun h : Kernel π ρ => h.positiveMap) := by
  classical
  intro h k same
  apply ext
  ext c a
  apply Behavior.ext
  intro d f
  let source : (totalFunctor (tail A)).Elements := ⟨c, ⟨Behavior.pure (π.app c a), PUnit.unit⟩⟩
  let target : (totalFunctor (tail A)).Elements := ⟨d, (totalFunctor (tail A)).map f source.2⟩
  let arrow : source ⟶ target := CategoryOfElements.homMk _ _ f rfl
  let w : (totalFamily π).obj source := ⟨a, rfl⟩
  have profiles := congrArg (fun p : PositiveMap (positiveFamily π) (positiveFamily ρ) =>
    p.map.f.app source (Behavior.pure w)) same
  change h.algebraMap.f.app source (Behavior.pure w) = k.algebraMap.f.app source (Behavior.pure w) at profiles
  rw [algebraMap_pure, algebraMap_pure] at profiles
  have components := congrArg (fun R : Behavior (totalFamily ρ) source =>
    (R.app arrow).image Subtype.val) profiles
  rw [liftProfile_complete, liftProfile_complete] at components
  exact components

theorem interpret_comp (h : Kernel π ρ) (k : Kernel ρ τ)
    (term : Derivation A (tail A) (negative A) (positiveMotive π) (positiveFamily π)) :
    (Derivation.map (h.comp k).positiveMap term).interpret.val =
      (Derivation.map k.positiveMap (Derivation.map h.positiveMap term)).interpret.val := by
  rw [positiveMap_comp]
  exact (Category.assoc term.interpret.val h.algebraMap.f k.algebraMap.f).symm

noncomputable def derivation (h : Kernel (𝟙 A) ρ) :
    Derivation A (tail A) (negative A) (positiveMotive ρ) (positiveFamily ρ) :=
  .map h.positiveMap (ReturnAdmission.derivation A)

theorem interpret_pure (h : Kernel (𝟙 A) ρ) (c : C) (a : A.obj c) :
    h.derivation.interpret.val.app ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ PUnit.unit =
      h.liftProfile ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ ⟨a, rfl⟩ := by
  change h.positiveMap.map.f.app _
    ((ReturnAdmission.derivation A).interpret.val.app _ PUnit.unit) = _
  rw [ReturnAdmission.interpret_pure]
  exact h.positiveMap_pure _ _

theorem derivation_comp (h : Kernel (𝟙 A) ρ) (k : Kernel ρ τ) :
    (h.comp k).derivation.interpret.val =
      (Derivation.map k.positiveMap h.derivation).interpret.val :=
  interpret_comp h k (ReturnAdmission.derivation A)

end Kernel
end MinervaOrder.FutureEvidence.ReturnDisplay

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.ext

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.projection_included' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.projection_included

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.projection_eq_pure_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.projection_eq_pure_iff

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.ofMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.ofMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.id_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.id_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp_assoc

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.empty_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.empty_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.comp_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.union

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.union_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.union_self

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.enumerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.enumerate

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_enumerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_enumerate

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.liftProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.liftProfile

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_liftProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_liftProfile

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.witness

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.liftProfile_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.liftProfile_complete

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.lift

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.algebraMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.algebraMap_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.algebraMap_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.algebraMap_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.algebraMap_mem

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_ofMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_ofMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.positiveMap_injective

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.interpret_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.interpret_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.derivation

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.interpret_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.interpret_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.derivation_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.derivation_comp
