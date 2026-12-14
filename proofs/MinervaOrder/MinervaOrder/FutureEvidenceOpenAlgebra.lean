import MinervaOrder.FutureEvidenceTopeExtension
import MinervaOrder.FutureEvidenceFamilyAlgebra

/-!
# Algebras defined on an open subcategory

Compatible families extend an algebra on the open worlds to all worlds. The
order is coordinatewise; the action evaluates each open future profile in the
original algebra. No ambient algebra or finiteness of the open is required.
-/

namespace MinervaOrder.FutureEvidence.Tope

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] (T : Tope C)

abbrev openDiagram (B : T.Worlds ⥤ Type u) := FamilyAlgebra.diagram T.inclusion B

def openEvaluation (B : T.Worlds ⥤ Type u) : T.inclusion ⋙ T.openDiagram B ⟶ B :=
  FamilyAlgebra.evaluation T.inclusion B

variable {T} {B : T.Worlds ⥤ Type u}

noncomputable def openProfile {c : C} (R : Behavior (T.openDiagram B) c)
    {d : T.Worlds} (f : c ⟶ d.obj) : Behavior B d :=
  FamilyAlgebra.profile R f

theorem mem_openProfile {c : C} (R : Behavior (T.openDiagram B) c)
    {d e : T.Worlds} (f : c ⟶ d.obj) (g : d ⟶ e) (x : B.obj e) :
    x ∈ (openProfile R f).app g ↔
      ∃ q ∈ R.app (f ≫ g.hom), q.app (𝟙 e.obj) = x :=
  FamilyAlgebra.mem_profile R f g x

theorem openProfile_restrict {c : C} (R : Behavior (T.openDiagram B) c)
    {d e : T.Worlds} (f : c ⟶ d.obj) (g : d ⟶ e) :
    (openProfile R f).restrict g = openProfile R (f ≫ g.hom) :=
  FamilyAlgebra.profile_restrict R f g

theorem openProfile_transport {c d : C} (R : Behavior (T.openDiagram B) c)
    (f : c ⟶ d) {e : T.Worlds} (g : d ⟶ e.obj) :
    openProfile (R.restrict f) g = openProfile R (f ≫ g) :=
  FamilyAlgebra.profile_transport R f g

variable (T) (X : Algebra T.Worlds)

def openOrdered : OrderedDiagram C := FamilyAlgebra.ordered T.inclusion X

noncomputable def openSup {c : C} (R : Behavior (T.openDiagram X.A) c) :
    FutureFamily T.inclusion X.A c := FamilyAlgebra.sup T.inclusion X R

noncomputable def openSuprema : (T.openOrdered X).StableSuprema :=
  FamilyAlgebra.suprema T.inclusion X

noncomputable def openAlgebra : Algebra C := FamilyAlgebra.algebra T.inclusion X

theorem openAlgebra_action {c : C} (R : Behavior (T.openDiagram X.A) c)
    {d : T.Worlds} (f : c ⟶ d.obj) :
    ((T.openAlgebra X).a.app c R).app f = X.a.app d (openProfile R f) := rfl

theorem openAlgebra_le_iff {c : C} (q r : FutureFamily T.inclusion X.A c) :
    AlgebraOrder.Le (T.openAlgebra X) q r ↔
      ∀ (d : T.Worlds) (f : c ⟶ d.obj), AlgebraOrder.Le X (q.app f) (r.app f) :=
  FamilyAlgebra.algebra_le_iff T.inclusion X q r

/-- Every future of an open world is still in the open. -/
def liftOpenProfile {B : C ⥤ Type u} {c : T.Worlds}
    (R : Behavior (T.inclusion ⋙ B) c) : Behavior B c.obj where
  app f := R.app (ObjectProperty.homMk (Y := ⟨_, T.up f c.property⟩) f)
  transport := by
    intro d e f g b member
    exact R.transport _
      (ObjectProperty.homMk (Y := ⟨_, T.up (f ≫ g) c.property⟩) g) member

theorem liftOpenProfile_restrict {B : C ⥤ Type u} {c d : T.Worlds}
    (R : Behavior (T.inclusion ⋙ B) c) (f : c ⟶ d) :
    T.liftOpenProfile (R.restrict f) = (T.liftOpenProfile R).restrict f.hom := rfl

theorem liftOpenProfile_precompose {B : C ⥤ Type u} {c : T.Worlds}
    (R : Behavior B c.obj) : T.liftOpenProfile (R.precompose T.inclusion) = R := rfl

theorem precompose_liftOpenProfile {B : C ⥤ Type u} {c : T.Worlds}
    (R : Behavior (T.inclusion ⋙ B) c) :
    (T.liftOpenProfile R).precompose T.inclusion = R := rfl

variable (Y : Algebra C)

def restrictedOrdered : OrderedDiagram T.Worlds where
  P := T.inclusion ⋙ Y.A
  le := AlgebraOrder.Le Y
  refl := AlgebraOrder.Le.refl Y
  trans := AlgebraOrder.Le.trans
  antisymm := AlgebraOrder.Le.antisymm
  map_mono f := AlgebraOrder.map_monotone Y f.hom

noncomputable def restrictedSuprema : (T.restrictedOrdered Y).StableSuprema where
  sup R := Y.a.app _ (T.liftOpenProfile R)
  upper := by
    intro c R d f x member
    exact AlgebraOrder.action_upper_bound Y (T.liftOpenProfile R) f.hom x member
  least := by
    intro c R x bound
    apply AlgebraOrder.action_least
    intro d f y member
    exact bound ⟨d, T.up f c.property⟩ (ObjectProperty.homMk f) y member
  stable f R := AlgebraOrder.map_action Y f.hom (T.liftOpenProfile R)

noncomputable def restrictedAlgebra : Algebra T.Worlds := (T.restrictedSuprema Y).algebra

theorem restrictedAlgebra_action {c : T.Worlds} (R : Behavior (T.inclusion ⋙ Y.A) c) :
    (T.restrictedAlgebra Y).a.app c R = Y.a.app c.obj (T.liftOpenProfile R) := rfl

theorem restrictedAlgebra_le_iff {c : T.Worlds} (x y : Y.A.obj c.obj) :
    AlgebraOrder.Le (T.restrictedAlgebra Y) x y ↔ AlgebraOrder.Le Y x y :=
  (T.restrictedSuprema Y).le_iff x y

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic open action agrees with the action inherited from an ambient algebra. -/
theorem openAlgebra_restricted_action {c : C} (R : Behavior (T.familyDiagram Y) c) :
    (T.openAlgebra (T.restrictedAlgebra Y)).a.app c R = (T.familyAlgebra Y).a.app c R := by
  apply FutureFamily.ext
  intro d f
  change Y.a.app d.obj (T.liftOpenProfile (openProfile R f)) =
    Y.A.map f (Y.a.app c (R.map (T.extendFamilyNat Y)))
  rw [AlgebraOrder.map_action]
  apply congrArg (Y.a.app d.obj)
  apply Behavior.ext
  intro e g
  apply Finset.ext
  intro x
  change x ∈ (openProfile R f).app
    (ObjectProperty.homMk (Y := ⟨e, T.up g d.property⟩) g) ↔
      x ∈ (R.map (T.extendFamilyNat Y)).app (f ≫ g)
  rw [mem_openProfile, Behavior.mem_map]
  constructor
  · rintro ⟨q, member, rfl⟩
    refine ⟨q, member, ?_⟩
    have h := T.extendFamily_at_open Y q (d := ⟨e, T.up g d.property⟩) (𝟙 e)
    rw [Y.A.map_id_apply] at h
    exact h
  · rintro ⟨q, member, rfl⟩
    refine ⟨q, member, ?_⟩
    have h := T.extendFamily_at_open Y q (d := ⟨e, T.up g d.property⟩) (𝟙 e)
    rw [Y.A.map_id_apply] at h
    exact h.symm

noncomputable def restrictedFamilyIso : T.openAlgebra (T.restrictedAlgebra Y) ≅ T.familyAlgebra Y :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext c R
    exact (T.openAlgebra_restricted_action Y R).symm)

variable {T X}

def openMap {B D : T.Worlds ⥤ Type u} (h : B ⟶ D) : T.openDiagram B ⟶ T.openDiagram D where
  app _ := ↾fun q => q.map h
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem openProfile_map {B D : T.Worlds ⥤ Type u} (h : B ⟶ D)
    {c : C} (R : Behavior (T.openDiagram B) c) {d : T.Worlds} (f : c ⟶ d.obj) :
    openProfile (R.map (openMap h)) f = (openProfile R f).map h := by
  ext e g x
  rw [mem_openProfile, Behavior.mem_map]
  constructor
  · rintro ⟨q, member, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (Behavior.mem_map (openMap h) R _ q).mp member
    exact ⟨r.app (𝟙 e.obj), (mem_openProfile R f g _).mpr ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨y, member, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (mem_openProfile R f g y).mp member
    exact ⟨q.map h, (Behavior.mem_map (openMap h) R _ _).mpr ⟨q, hq, rfl⟩, rfl⟩

variable (T)

noncomputable def extension : Algebra T.Worlds ⥤ Algebra C where
  obj := T.openAlgebra
  map {X Y} h := {
    f := openMap h.f
    h := by
      ext c R
      apply FutureFamily.ext
      intro d f
      change Y.a.app d (openProfile (R.map (openMap h.f)) f) =
        h.f.app d (X.a.app d (openProfile R f))
      rw [openProfile_map, Algebra.hom_action]
  }
  map_id _ := by
    apply Monad.Algebra.Hom.ext
    ext c q
    apply FutureFamily.ext
    intro d f
    rfl
  map_comp _ _ := by
    apply Monad.Algebra.Hom.ext
    ext c q
    apply FutureFamily.ext
    intro d f
    rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def restriction : Algebra C ⥤ Algebra T.Worlds where
  obj := T.restrictedAlgebra
  map {X Y} h := {
    f := Functor.whiskerLeft T.inclusion h.f
    h := by
      ext c R
      change Y.a.app c.obj (T.liftOpenProfile (R.map (Functor.whiskerLeft T.inclusion h.f))) =
        h.f.app c.obj (X.a.app c.obj (T.liftOpenProfile R))
      rw [Algebra.hom_action]
      rfl
  }
  map_id _ := by
    apply Monad.Algebra.Hom.ext
    rfl
  map_comp _ _ := by
    apply Monad.Algebra.Hom.ext
    rfl

/-- Evaluation at the identity determines a family based at an open world. -/
def openEvaluationEquiv (B : T.Worlds ⥤ Type u) (d : T.Worlds) :
    FutureFamily T.inclusion B d.obj ≃ B.obj d where
  toFun q := q.app (𝟙 d.obj)
  invFun x := {
    app f := B.map (ObjectProperty.homMk f) x
    naturality f g := (B.map_comp_apply (ObjectProperty.homMk f) g x).symm
  }
  left_inv q := by
    apply FutureFamily.ext
    intro e f
    have h := q.naturality (𝟙 d.obj) (ObjectProperty.homMk (Y := e) f)
    change B.map (ObjectProperty.homMk f) (q.app (𝟙 d.obj)) = q.app (𝟙 d.obj ≫ f) at h
    exact h.trans (congrArg (fun f => q.app (d := e) f) (Category.id_comp f))
  right_inv x := B.map_id_apply d x

noncomputable def evaluationIso (X : Algebra T.Worlds) :
    T.restrictedAlgebra (T.openAlgebra X) ≅ X :=
  Monad.Algebra.isoMk
    (NatIso.ofComponents (fun d => (T.openEvaluationEquiv X.A d).toIso)
      (fun g => (T.openEvaluation X.A).naturality g)) (by
        classical
        ext d R
        change X.a.app d (R.map (T.openEvaluation X.A)) =
          X.a.app d (openProfile (T.liftOpenProfile R) (𝟙 d.obj))
        apply congrArg (X.a.app d)
        apply Behavior.ext
        intro e g
        change _ = (R.app (ObjectProperty.homMk (𝟙 d.obj ≫ g.hom))).image _
        rw [Category.id_comp]
        rfl)

theorem openProfile_mask {B : T.Worlds ⥤ Type u} {c : C}
    (R : Behavior (T.openDiagram B) c) {d : T.Worlds} (f : c ⟶ d.obj) :
    openProfile (R.mask (T.cosieve c)) f = openProfile R f := by
  ext e g x
  simp only [mem_openProfile, Behavior.mem_mask]
  exact ⟨fun ⟨q, h, same⟩ => ⟨q, h.2, same⟩,
    fun ⟨q, h, same⟩ => ⟨q, ⟨e.property, h⟩, same⟩⟩

theorem openAlgebra_fixed (X : Algebra T.Worlds) (c : C)
    (q : (T.openAlgebra X).A.obj c) : (T.determined (T.openAlgebra X)).mem c q := by
  change (T.openAlgebra X).a.app c ((Behavior.pure q).mask (T.cosieve c)) = q
  calc
    _ = (T.openAlgebra X).a.app c (Behavior.pure q) := by
      apply FutureFamily.ext
      intro d f
      exact congrArg (X.a.app d) (T.openProfile_mask (Behavior.pure q) f)
    _ = q := Algebra.action_pure _ _ _

end MinervaOrder.FutureEvidence.Tope

/-- info: 'MinervaOrder.FutureEvidence.Tope.openDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openDiagram

/-- info: 'MinervaOrder.FutureEvidence.Tope.openEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openEvaluation

/-- info: 'MinervaOrder.FutureEvidence.Tope.openProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openProfile

/-- info: 'MinervaOrder.FutureEvidence.Tope.mem_openProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.mem_openProfile

/-- info: 'MinervaOrder.FutureEvidence.Tope.openProfile_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openProfile_restrict

/-- info: 'MinervaOrder.FutureEvidence.Tope.openProfile_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openProfile_transport

/-- info: 'MinervaOrder.FutureEvidence.Tope.openOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openOrdered

/-- info: 'MinervaOrder.FutureEvidence.Tope.openSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openSup

/-- info: 'MinervaOrder.FutureEvidence.Tope.openSuprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openSuprema

/-- info: 'MinervaOrder.FutureEvidence.Tope.openAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openAlgebra

/-- info: 'MinervaOrder.FutureEvidence.Tope.openAlgebra_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openAlgebra_action

/-- info: 'MinervaOrder.FutureEvidence.Tope.openAlgebra_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openAlgebra_le_iff

/-- info: 'MinervaOrder.FutureEvidence.Tope.liftOpenProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.liftOpenProfile

/-- info: 'MinervaOrder.FutureEvidence.Tope.liftOpenProfile_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.liftOpenProfile_restrict

/-- info: 'MinervaOrder.FutureEvidence.Tope.liftOpenProfile_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.liftOpenProfile_precompose

/-- info: 'MinervaOrder.FutureEvidence.Tope.precompose_liftOpenProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.precompose_liftOpenProfile

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictedOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictedOrdered

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictedSuprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictedSuprema

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictedAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictedAlgebra

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictedAlgebra_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictedAlgebra_action

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictedAlgebra_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictedAlgebra_le_iff

/-- info: 'MinervaOrder.FutureEvidence.Tope.openAlgebra_restricted_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openAlgebra_restricted_action

/-- info: 'MinervaOrder.FutureEvidence.Tope.restrictedFamilyIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restrictedFamilyIso

/-- info: 'MinervaOrder.FutureEvidence.Tope.openMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openMap

/-- info: 'MinervaOrder.FutureEvidence.Tope.openProfile_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openProfile_map

/-- info: 'MinervaOrder.FutureEvidence.Tope.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.extension

/-- info: 'MinervaOrder.FutureEvidence.Tope.restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.restriction

/-- info: 'MinervaOrder.FutureEvidence.Tope.openEvaluationEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openEvaluationEquiv

/-- info: 'MinervaOrder.FutureEvidence.Tope.evaluationIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.evaluationIso

/-- info: 'MinervaOrder.FutureEvidence.Tope.openProfile_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openProfile_mask

/-- info: 'MinervaOrder.FutureEvidence.Tope.openAlgebra_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.openAlgebra_fixed
