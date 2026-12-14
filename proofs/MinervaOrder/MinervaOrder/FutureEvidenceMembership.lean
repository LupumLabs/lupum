import MinervaOrder.FutureEvidencePreimage
import MinervaOrder.RestrictedEvidenceSupport

/-!
# Free membership algebras on the existing support display

Values are all native subbehaviors of the bound. Refinement includes their
payloads unchanged; reverse transport takes the complete native inverse image.
Neither operation asserts a finite seed representation or a runtime decision.
-/

namespace MinervaOrder.FutureEvidence.Membership

open CategoryTheory RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

theorem inclusion_injective (M : Computation A) (c : C) :
    Function.Injective (M.supportInclusion.app c) := Subtype.val_injective

def Supported (M : Computation A) {c : C} (R : Behavior A c) : Prop :=
  ∀ d (f : c ⟶ d), R.app f ⊆ M.app d

theorem supported_restrict (M : Computation A) {c d : C} (R : Behavior A c)
    (supported : Supported M R) (f : c ⟶ d) : Supported M (R.restrict f) :=
  fun e g => supported e (f ≫ g)

theorem map_supported (M : Computation A) {c : C} (R : Behavior M.support c) :
    Supported M (R.map M.supportInclusion) := by
  classical
  intro d f a member
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
  exact b.property

theorem map_preimage_of_supported (M : Computation A) {c : C} (R : Behavior A c)
    (supported : Supported M R) :
    (R.preimage M.supportInclusion (inclusion_injective M)).map M.supportInclusion = R := by
  classical
  apply Behavior.ext
  intro d f
  apply Finset.Subset.antisymm
  · exact R.map_preimage_subset M.supportInclusion (inclusion_injective M) f
  · intro a member
    refine Finset.mem_image.mpr ⟨⟨a, supported d f member⟩, ?_, rfl⟩
    exact (Behavior.mem_preimage _ _ R f _).mpr member

/-- The carrier includes every bounded native behavior, irrespective of its representation. -/
noncomputable def valueEquiv (M : Computation A) (c : C) :
    Behavior M.support c ≃ {R : Behavior A c // Supported M R} where
  toFun R := ⟨R.map M.supportInclusion, map_supported M R⟩
  invFun R := R.val.preimage M.supportInclusion (inclusion_injective M)
  left_inv R := R.preimage_map M.supportInclusion (inclusion_injective M)
  right_inv R := Subtype.ext (map_preimage_of_supported M R.val R.property)

theorem valueEquiv_restrict (M : Computation A) {c d : C} (R : Behavior M.support c)
    (f : c ⟶ d) :
    (valueEquiv M c R).val.restrict f = (valueEquiv M d (R.restrict f)).val := rfl

def refineSupport {M N : Computation A} (included : ∀ c, M.app c ⊆ N.app c) :
    M.support ⟶ N.support where
  app c := ↾fun a => ⟨a.val, included c a.property⟩
  naturality _ _ _ := rfl

theorem refineSupport_injective {M N : Computation A}
    (included : ∀ c, M.app c ⊆ N.app c) (c : C) :
    Function.Injective ((refineSupport included).app c) := by
  intro a b same
  exact Subtype.ext (congrArg (fun x : N.support.obj c => x.val) same)

theorem refineSupport_inclusion {M N : Computation A}
    (included : ∀ c, M.app c ⊆ N.app c) :
    refineSupport included ≫ N.supportInclusion = M.supportInclusion := rfl

theorem refineSupport_id (M : Computation A) :
    refineSupport (fun c => Finset.Subset.refl (M.app c)) = 𝟙 M.support := rfl

theorem refineSupport_comp {M N P : Computation A}
    (left : ∀ c, M.app c ⊆ N.app c) (right : ∀ c, N.app c ⊆ P.app c) :
    refineSupport left ≫ refineSupport right =
      refineSupport (fun c => (left c).trans (right c)) := rfl

noncomputable def forward {M N : Computation A}
    (included : ∀ c, M.app c ⊆ N.app c) :
    monad.free.obj M.support ⟶ monad.free.obj N.support :=
  monad.free.map (refineSupport included)

noncomputable def backward {M N : Computation A}
    (included : ∀ c, M.app c ⊆ N.app c) :
    monad.free.obj N.support ⟶ monad.free.obj M.support :=
  freePreimage (refineSupport included) (refineSupport_injective included)

theorem forward_id (M : Computation A) :
    forward (fun c => Finset.Subset.refl (M.app c)) = 𝟙 (monad.free.obj M.support) := by
  unfold forward
  rw [refineSupport_id, monad.free.map_id]

theorem forward_comp {M N P : Computation A}
    (left : ∀ c, M.app c ⊆ N.app c) (right : ∀ c, N.app c ⊆ P.app c) :
    forward (fun c => (left c).trans (right c)) = forward left ≫ forward right := by
  unfold forward
  rw [← refineSupport_comp left right, monad.free.map_comp]

theorem backward_id (M : Computation A) :
    backward (fun c => Finset.Subset.refl (M.app c)) = 𝟙 (monad.free.obj M.support) := by
  apply Monad.Algebra.Hom.ext
  ext c R
  exact R.preimage_id

theorem forward_backward {M N : Computation A}
    (included : ∀ c, M.app c ⊆ N.app c) :
    forward included ≫ backward included = 𝟙 (monad.free.obj M.support) :=
  free_map_preimage _ _

/-- Erasure of the membership proof commutes with the actual forward algebra map. -/
theorem forward_observation {M N : Computation A}
    (included : ∀ c, M.app c ⊆ N.app c) :
    forward included ≫ monad.free.map N.supportInclusion =
      monad.free.map M.supportInclusion := by
  change monad.free.map (refineSupport included) ≫ _ = _
  rw [← monad.free.map_comp, refineSupport_inclusion]

theorem backward_comp {M N P : Computation A}
    (left : ∀ c, M.app c ⊆ N.app c) (right : ∀ c, N.app c ⊆ P.app c) :
    backward (fun c => (left c).trans (right c)) = backward right ≫ backward left := by
  exact freePreimage_comp (refineSupport left) (refineSupport right)
    (refineSupport_injective left) (refineSupport_injective right)

/-- The tautological computation ranges over all native behavior parameters. -/
def nativeEvidence (A : C ⥤ Type u) :
    Computation (CategoryOfElements.π (diagram A) ⋙ A) where
  app x := x.2.app (𝟙 x.1)
  transport := by
    intro x y f a member
    have moved := x.2.transport (𝟙 x.1) f.val member
    have same := congrArg (fun R : Behavior A y.1 => R.app (𝟙 y.1)) f.property
    change x.2.app (f.val ≫ 𝟙 y.1) = y.2.app (𝟙 y.1) at same
    change A.map f.val a ∈ y.2.app (𝟙 y.1)
    rw [← same]
    simpa only [Category.id_comp, Category.comp_id] using moved

def family (A : C ⥤ Type u) : (diagram A).Elements ⥤ Type u :=
  (nativeEvidence A).support

theorem native_component (x y : (diagram A).Elements) (f : x ⟶ y) :
    (nativeEvidence A).app y = x.2.app f.val := by
  have same := congrArg (fun R : Behavior A y.1 => R.app (𝟙 y.1)) f.property
  change x.2.app (f.val ≫ 𝟙 y.1) = y.2.app (𝟙 y.1) at same
  change y.2.app (𝟙 y.1) = x.2.app f.val
  simpa only [Category.comp_id] using same.symm

/-- This section packages every native witness, including births absent at the root. -/
def allWitnesses (A : C ⥤ Type u) : Section (diagram (family A)) :=
  classify (nativeEvidence A).selected

theorem allWitnesses_observation (A : C ⥤ Type u) :
    allWitnesses A ≫ map (nativeEvidence A).supportInclusion =
      classify (nativeEvidence A) := by
  classical
  ext x t
  apply Behavior.ext
  intro y f
  ext a
  change (a ∈ ((nativeEvidence A).app y).attach.image Subtype.val) ↔
    a ∈ (nativeEvidence A).app y
  simp

end MinervaOrder.FutureEvidence.Membership

/-- info: 'MinervaOrder.FutureEvidence.Membership.inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.inclusion_injective

/-- info: 'MinervaOrder.FutureEvidence.Membership.Supported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.Supported

/-- info: 'MinervaOrder.FutureEvidence.Membership.supported_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.supported_restrict

/-- info: 'MinervaOrder.FutureEvidence.Membership.map_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.map_supported

/-- info: 'MinervaOrder.FutureEvidence.Membership.map_preimage_of_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.map_preimage_of_supported

/-- info: 'MinervaOrder.FutureEvidence.Membership.valueEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.valueEquiv

/-- info: 'MinervaOrder.FutureEvidence.Membership.valueEquiv_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.valueEquiv_restrict

/-- info: 'MinervaOrder.FutureEvidence.Membership.refineSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.refineSupport

/-- info: 'MinervaOrder.FutureEvidence.Membership.refineSupport_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.refineSupport_injective

/-- info: 'MinervaOrder.FutureEvidence.Membership.refineSupport_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.refineSupport_inclusion

/-- info: 'MinervaOrder.FutureEvidence.Membership.refineSupport_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.refineSupport_id

/-- info: 'MinervaOrder.FutureEvidence.Membership.refineSupport_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.refineSupport_comp

/-- info: 'MinervaOrder.FutureEvidence.Membership.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.forward

/-- info: 'MinervaOrder.FutureEvidence.Membership.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.backward

/-- info: 'MinervaOrder.FutureEvidence.Membership.forward_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.forward_id

/-- info: 'MinervaOrder.FutureEvidence.Membership.forward_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.forward_comp

/-- info: 'MinervaOrder.FutureEvidence.Membership.backward_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.backward_id

/-- info: 'MinervaOrder.FutureEvidence.Membership.forward_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.forward_backward

/-- info: 'MinervaOrder.FutureEvidence.Membership.forward_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.forward_observation

/-- info: 'MinervaOrder.FutureEvidence.Membership.backward_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.backward_comp

/-- info: 'MinervaOrder.FutureEvidence.Membership.nativeEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.nativeEvidence

/-- info: 'MinervaOrder.FutureEvidence.Membership.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.family

/-- info: 'MinervaOrder.FutureEvidence.Membership.native_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.native_component

/-- info: 'MinervaOrder.FutureEvidence.Membership.allWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.allWitnesses

/-- info: 'MinervaOrder.FutureEvidence.Membership.allWitnesses_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Membership.allWitnesses_observation
