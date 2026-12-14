import MinervaOrder.FutureEvidenceOpenAlgebra

/-!
# Restriction and extension along an open tope

Restriction has the compatible-family extension as both a left and a right
adjoint. Evaluation on the open is invertible; the ambient composites split
the tope cut.
-/

namespace MinervaOrder.FutureEvidence.Tope

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] (T : Tope C)

noncomputable def restrictionUnit (X : Algebra C) :
    X ⟶ (T.restriction ⋙ T.extension).obj X :=
  T.restrictFamilyHom X ≫ (T.restrictedFamilyIso X).inv

theorem restrictionUnit_apply (X : Algebra C) {c : C} (x : X.A.obj c) :
    (T.restrictionUnit X).f.app c x = T.restrictFamily X x :=
  T.restrictFamilyHom_apply X x

noncomputable def extensionCounit (X : Algebra C) :
    (T.restriction ⋙ T.extension).obj X ⟶ X :=
  (T.restrictedFamilyIso X).hom ≫ T.extendFamilyHom X

theorem extensionCounit_apply (X : Algebra C) {c : C} (q : T.Family X.A c) :
    (T.extensionCounit X).f.app c q = T.extendFamily X q := rfl

noncomputable def evaluation : T.extension ⋙ T.restriction ≅ 𝟭 (Algebra T.Worlds) :=
  NatIso.ofComponents (T.evaluationIso) (by
    intro X Y h
    apply Monad.Algebra.Hom.ext
    ext d q
    rfl)

noncomputable def restrictionUnitNat : 𝟭 (Algebra C) ⟶ T.restriction ⋙ T.extension where
  app := T.restrictionUnit
  naturality X Y h := by
    apply Monad.Algebra.Hom.ext
    ext c x
    change (T.restrictionUnit Y).f.app c (h.f.app c x) =
      ((T.extension.map (T.restriction.map h)).f.app c) ((T.restrictionUnit X).f.app c x)
    rw [restrictionUnit_apply, restrictionUnit_apply]
    apply FutureFamily.ext
    intro d f
    exact (h.f.naturality_apply f x).symm

noncomputable def restrictionAdjunction : T.restriction ⊣ T.extension where
  unit := T.restrictionUnitNat
  counit := (T.evaluation).hom
  left_triangle_components X := by
    apply Monad.Algebra.Hom.ext
    ext d x
    change ((T.restrictionUnit X).f.app d.obj x).app (𝟙 d.obj) = x
    rw [restrictionUnit_apply]
    exact X.A.map_id_apply d.obj x
  right_triangle_components X := by
    apply Monad.Algebra.Hom.ext
    ext c q
    change FutureFamily.map ((T.restrictionUnit (T.openAlgebra X)).f.app c q)
      (T.openEvaluation X.A) = q
    rw [restrictionUnit_apply]
    apply FutureFamily.ext
    intro d f
    change q.app (f ≫ 𝟙 d.obj) = q.app f
    exact congrArg (fun f => q.app (d := d) f) (Category.comp_id f)

set_option backward.isDefEq.respectTransparency false in
noncomputable def extensionCounitNat : T.restriction ⋙ T.extension ⟶ 𝟭 (Algebra C) where
  app := T.extensionCounit
  naturality X Y h := by
    apply T.hom_ext_of_fixed Y (T.openAlgebra_fixed (T.restrictedAlgebra X))
    intro c hc
    apply ConcreteCategory.hom_ext
    intro q
    change T.extendFamily Y (q.map (Functor.whiskerLeft T.inclusion h.f)) =
      h.f.app c (T.extendFamily X q)
    have left := T.extendFamily_at_open Y
      (q.map (Functor.whiskerLeft T.inclusion h.f)) (d := ⟨c, hc⟩) (𝟙 c)
    have right := T.extendFamily_at_open X q (d := ⟨c, hc⟩) (𝟙 c)
    rw [Y.A.map_id_apply] at left
    rw [X.A.map_id_apply] at right
    rw [left, right]
    rfl

noncomputable def extensionAdjunction : T.extension ⊣ T.restriction where
  unit := (T.evaluation).inv
  counit := T.extensionCounitNat
  left_triangle_components X := by
    apply T.hom_ext_of_fixed (T.openAlgebra X) (T.openAlgebra_fixed X)
    intro c hc
    apply ConcreteCategory.hom_ext
    intro q
    change T.extendFamily (T.openAlgebra X)
      (q.map (T.evaluationIso X).inv.f) = q
    have h := T.extendFamily_at_open (T.openAlgebra X)
      (q.map (T.evaluationIso X).inv.f) (d := ⟨c, hc⟩) (𝟙 c)
    rw [(T.openAlgebra X).A.map_id_apply] at h
    exact h.trans ((T.openEvaluationEquiv X.A ⟨c, hc⟩).symm_apply_apply q)
  right_triangle_components X := by
    apply Monad.Algebra.Hom.ext
    ext d x
    change T.extendFamily X ((T.openEvaluationEquiv (T.inclusion ⋙ X.A) d).symm x) = x
    have h := T.extendFamily_at_open X
      ((T.openEvaluationEquiv (T.inclusion ⋙ X.A) d).symm x) (d := d) (𝟙 d.obj)
    rw [X.A.map_id_apply] at h
    exact h.trans (X.A.map_id_apply d.obj x)

theorem restrictionUnit_extensionCounit (X : Algebra C) :
    T.restrictionUnit X ≫ T.extensionCounit X = T.cutHom X := by
  apply Monad.Algebra.Hom.ext
  ext c x
  change T.extendFamily X ((T.restrictionUnit X).f.app c x) = cut X (T.cosieve c) x
  rw [restrictionUnit_apply, extend_restrictFamily]

theorem extensionCounit_restrictionUnit (X : Algebra C) :
    T.extensionCounit X ≫ T.restrictionUnit X = 𝟙 ((T.restriction ⋙ T.extension).obj X) := by
  apply Monad.Algebra.Hom.ext
  ext c q
  change (T.restrictionUnit X).f.app c (T.extendFamily X q) = q
  rw [restrictionUnit_apply, restrict_extendFamily]

end MinervaOrder.FutureEvidence.Tope

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictionUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictionUnit

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictionUnit_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictionUnit_apply

/-- info: 'MinervaOrder.FutureEvidence.Tope.extensionCounit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extensionCounit

/-- info: 'MinervaOrder.FutureEvidence.Tope.extensionCounit_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extensionCounit_apply

/-- info: 'MinervaOrder.FutureEvidence.Tope.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.evaluation

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictionUnitNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictionUnitNat

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictionAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictionAdjunction

/-- info: 'MinervaOrder.FutureEvidence.Tope.extensionCounitNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extensionCounitNat

/-- info: 'MinervaOrder.FutureEvidence.Tope.extensionAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extensionAdjunction

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictionUnit_extensionCounit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictionUnit_extensionCounit

/-- info: 'MinervaOrder.FutureEvidence.Tope.extensionCounit_restrictionUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extensionCounit_restrictionUnit
