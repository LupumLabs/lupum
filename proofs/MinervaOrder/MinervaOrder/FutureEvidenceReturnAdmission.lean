import MinervaOrder.FutureEvidenceCoupledFree
import MinervaOrder.FutureEvidenceTransportObstruction

/-!
# Admission of exact return witnesses

The motive remembers a value and equality of its entire profile to a singleton.
Its free algebra admits `return (value, refl)` into the resolved coupling without
a supplied branch certificate. Signed maps require their separate preservation
laws. This construction does not extract a value from an arbitrary profile.
-/

namespace MinervaOrder.FutureEvidence.ReturnAdmission

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

def family : (diagram A).Elements ⥤ Type u where
  obj z := { a : A.obj z.1 // z.2 = Behavior.pure a }
  map {x y} f := ↾fun w => ⟨A.map f.val w.val,
    f.property.symm.trans ((congrArg
      (fun R : Behavior A x.1 => R.restrict f.val) w.property).trans
        (Behavior.restrict_pure w.val f.val))⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Subtype.ext (A.map_id_apply x.1 w.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Subtype.ext (A.map_comp_apply f.val g.val w.val)

noncomputable abbrev motive := monad.free.obj (family A)

private theorem seed_heq {c : C} {R S : Behavior A c} (same : R = S)
    (a : A.obj c) (hr : R = Behavior.pure a) (hs : S = Behavior.pure a) :
    HEq (⟨a, hr⟩ : (family A).obj ⟨c, R⟩)
      (⟨a, hs⟩ : (family A).obj ⟨c, S⟩) := by
  subst S
  rfl

def seeds : A ⟶ totalFunctor (family A) where
  app _ := ↾fun a => ⟨Behavior.pure a, ⟨a, rfl⟩⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Sigma.ext (Behavior.restrict_pure a f).symm
    exact seed_heq A (Behavior.restrict_pure a f).symm _ _ _

noncomputable def generators : A ⟶ totalFunctor (motive A).A :=
  seeds A ≫ totalNatTrans (unit (family A))

theorem generators_over :
    generators A ≫ totalProjection (motive A).A = unit A := rfl

noncomputable def fullSection : Algebra.FullSection
    (ResolvedIndex.projection (monad.free.obj A) (motive A)) :=
  ResolvedIndex.freeSection (motive A) (generators A) (generators_over A)

theorem section_pure (c : C) (a : A.obj c) :
    (fullSection A).val.f.app c (Behavior.pure a) =
      (⟨Behavior.pure a, Behavior.pure ⟨a, rfl⟩⟩ : (totalFunctor (motive A).A).obj c) :=
  ResolvedIndex.freeSection_pure (motive A) (generators A) (generators_over A) c a

theorem section_unique
    (s : Algebra.FullSection (ResolvedIndex.projection (monad.free.obj A) (motive A)))
    (returns : unit A ≫ s.val.f = generators A) : s = fullSection A :=
  ResolvedIndex.freeSection_unique (motive A) (generators A) (generators_over A) s returns

theorem pure_nonbottom (c : C) (a : A.obj c) :
    (Behavior.pure (B := family A) (c := ⟨c, Behavior.pure a⟩) ⟨a, rfl⟩) ≠
      Algebra.bottom (motive A) ⟨c, Behavior.pure a⟩ := by
  intro same
  have current := congrArg (fun R : Behavior (family A) ⟨c, Behavior.pure a⟩ =>
    R.app (𝟙 _)) same
  have member : (⟨a, rfl⟩ : (family A).obj ⟨c, Behavior.pure a⟩) ∈
      (Behavior.pure (B := family A) (c := ⟨c, Behavior.pure a⟩) ⟨a, rfl⟩).app (𝟙 _) := by
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  rw [current] at member
  exact Finset.notMem_empty _ member

set_option backward.isDefEq.respectTransparency false in
/-- Current absence alone is insufficient: a future restriction may become a singleton. -/
theorem section_bottom_of_no_future_return (c : C) (R : Behavior A c)
    (absent : ∀ (d : C) (f : c ⟶ d) (a : A.obj d), R.restrict f ≠ Behavior.pure a) :
    (fullSection A).val.f.app c R =
      (⟨R, Algebra.bottom (motive A) ⟨c, R⟩⟩ : (totalFunctor (motive A).A).obj c) := by
  let point : (diagram A).Elements := ⟨c, R⟩
  have empty (z : (diagram A).Elements) (f : point ⟶ z) :
      IsEmpty ((family A).obj z) :=
    ⟨fun w => absent z.1 f.val w.val (f.property.trans w.property)⟩
  have single := Algebra.free_empty_subsingleton (family A) ⟨c, R⟩ empty
  have projects := (fullSection A).projection_apply c R
  generalize (fullSection A).val.f.app c R = value at *
  rcases value with ⟨index, payload⟩
  change index = R at projects
  subst index
  exact congrArg (fun p => (⟨R, p⟩ : (totalFunctor (motive A).A).obj c))
    (single.elim payload _)

end MinervaOrder.FutureEvidence.ReturnAdmission

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.family

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.motive

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.seeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.seeds

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.generators

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.generators_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.generators_over

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.fullSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.fullSection

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.section_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.section_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.section_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.section_unique

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.pure_nonbottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.pure_nonbottom

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.section_bottom_of_no_future_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.section_bottom_of_no_future_return
