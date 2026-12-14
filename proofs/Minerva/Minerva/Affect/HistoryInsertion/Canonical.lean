import MinervaOrder.FutureEvidenceAggregateAdjunction
import MinervaOrder.FutureEvidenceHistoryErasure
import MinervaOrder.FutureEvidenceTrajectory

/-!
# Canonical exact history filters

The target of the aggregate handler is the existing algebra of compatible
future families. Its coordinates include late histories. Evaluation is a full
map after display restriction, so descent defines filters on the entire
aggregate, without a carrier-generation or inhabitance premise.
-/

namespace Minerva.Affect.HistoryInsertion

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.FunctorToTypesSlice
open MinervaOrder.FutureEvidence.WorldLift

universe u

variable {C : Type u} [Category.{u} C] (H : C ⥤ Type u) (X : Algebra C)

noncomputable abbrev pulled : Algebra H.Elements := (Aggregate.displayRestriction H).obj X

private abbrev displayExact := (projection_uniqueFutureLift H).exact

noncomputable def baseProfile {x : H.Elements} (R : Behavior (pulled H X).A x) :
    Behavior X.A x.1 := hullProfile (CategoryOfElements.π H) (displayExact H).finite R

set_option backward.isDefEq.respectTransparency false in
theorem baseProfile_app {x : H.Elements} (R : Behavior (pulled H X).A x)
    {d : C} (f : x.1 ⟶ d) : (baseProfile H X R).app f = R.app (liftArrow x f) := by
  apply Finset.ext
  intro y
  change y ∈ (hullProfile (CategoryOfElements.π H) (displayExact H).finite R).app
    ((CategoryOfElements.π H).map (liftArrow x f)) ↔ y ∈ R.app (liftArrow x f)
  rw [mem_hullProfile,
    hull_map_eq _ (projection_uniqueFutureLift H)]
  rfl

theorem baseProfile_precompose {c : C} (h : H.obj c) (R : Behavior X.A c) :
    baseProfile H X (R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩)) = R :=
  hullProfile_precompose _ (profileBijective_of_uniqueFutureLift _ (projection_uniqueFutureLift H))
    (displayExact H).finite (B := X.A) (d := ⟨c, h⟩) R

theorem pulled_action {x : H.Elements} (R : Behavior (pulled H X).A x) :
    (pulled H X).a.app x R = X.a.app x.1 (baseProfile H X R) := rfl

private theorem family_evaluation_full {D : Type u} [Category.{u} D] (J : D ⥤ C)
    (bijective : ProfileBijective J) (exact : Exact J) (P : Algebra D) :
    map (FamilyAlgebra.evaluation J P.A) ≫ P.a =
      (restrictObj J exact (FamilyAlgebra.algebra J P)).a ≫ FamilyAlgebra.evaluation J P.A := by
  ext d R
  change P.a.app d (R.map (FamilyAlgebra.evaluation J P.A)) =
    P.a.app d (FamilyAlgebra.profile (hullProfile J exact.finite R) (𝟙 (J.obj d)))
  congr 1
  apply Behavior.ext_mem
  intro e f y
  rw [FamilyAlgebra.mem_profile, Behavior.mem_map]
  simp only [Category.id_comp]
  have back := precompose_hullProfile J bijective exact.finite R
  have component := congrArg (fun Q : Behavior (J ⋙ FamilyAlgebra.diagram J P.A) d => Q.app f) back
  change (hullProfile J exact.finite R).app (J.map f) = R.app f at component
  rw [component]
  rfl

noncomputable def displayEvaluation (P : Algebra H.Elements) :
    (Aggregate.displayRestriction H).obj (FamilyAlgebra.algebra (CategoryOfElements.π H) P) ⟶ P where
  f := FamilyAlgebra.evaluation (CategoryOfElements.π H) P.A
  h := family_evaluation_full _ (profileBijective_of_uniqueFutureLift _
    (projection_uniqueFutureLift H)) (displayExact H) P

set_option backward.isDefEq.respectTransparency false in
theorem selected_pure {c : C} (h k : H.obj c) (x : X.A.obj c) :
    baseProfile H X (selectProfile (⟨c, h⟩ : H.Elements)
      (Behavior.pure (B := totalFunctor (pulled H X).A) ⟨k, x⟩)) =
        (Behavior.pure x).mask (merge H h k) := by
  apply Behavior.ext_mem
  intro d f y
  rw [baseProfile_app, mem_selectProfile, Behavior.pure_app_mem, Behavior.mem_mask,
    Behavior.pure_app_mem]
  change (⟨H.map f h, y⟩ : Σ a : H.obj d, X.A.obj d) = ⟨H.map f k, X.A.map f x⟩ ↔
    H.map f h = H.map f k ∧ y = X.A.map f x
  constructor
  · intro same
    exact ⟨congrArg Sigma.fst same, eq_of_heq (Sigma.mk.inj same).2⟩
  · rintro ⟨tags, payload⟩
    exact Sigma.ext tags (heq_of_eq payload)

theorem detector_overlap {c : C} (h k : H.obj c) (x : X.A.obj c) :
    ((Trajectory.detector (pulled H X)).app c ⟨k, x⟩).app
      (d := ⟨c, h⟩) (𝟙 c) = mergeCut X H h k x := by
  rw [Trajectory.detector_app, Behavior.restrict_pure, (totalFunctor (pulled H X).A).map_id_apply,
    pulled_action, selected_pure]
  rfl

variable (G : Aggregate (pulled H X))

/-- The canonical family is full over the history display, on all aggregate elements. -/
noncomputable def filterFull :
    (Aggregate.displayRestriction H).obj G.algebra ⟶ pulled H X :=
  (Aggregate.displayRestriction H).map (G.desc (Trajectory.handler (pulled H X))) ≫
    displayEvaluation H (pulled H X)

noncomputable def filter {c : C} (h : H.obj c) (v : G.algebra.A.obj c) : X.A.obj c :=
  (filterFull H X G).f.app ⟨c, h⟩ v

theorem filter_unit {c : C} (h k : H.obj c) (x : X.A.obj c) :
    filter H X G h (G.unit.j.app c ⟨k, x⟩) = mergeCut X H h k x := by
  have beta := congrArg (fun j : DependentHandler (pulled H X) _ => j.j.app c ⟨k, x⟩)
    (G.fac (Trajectory.handler (pulled H X)))
  change (G.desc (Trajectory.handler (pulled H X))).f.app c (G.unit.j.app c ⟨k, x⟩) =
    (Trajectory.detector (pulled H X)).app c ⟨k, x⟩ at beta
  change ((G.desc (Trajectory.handler (pulled H X))).f.app c
    (G.unit.j.app c ⟨k, x⟩)).app (d := ⟨c, h⟩) (𝟙 c) = _
  rw [beta]
  exact detector_overlap H X h k x

theorem filter_map {c d : C} (f : c ⟶ d) (h : H.obj c) (v : G.algebra.A.obj c) :
    X.A.map f (filter H X G h v) = filter H X G (H.map f h) (G.algebra.A.map f v) :=
  ((filterFull H X G).f.naturality_apply (liftArrow ⟨c, h⟩ f) v).symm

theorem filter_mono {c : C} (h : H.obj c) {v w : G.algebra.A.obj c}
    (below : AlgebraOrder.Le G.algebra v w) :
    AlgebraOrder.Le X (filter H X G h v) (filter H X G h w) := by
  apply (restrictObj_le_iff _ (displayExact H) X _ _).mp
  apply AlgebraOrder.hom_monotone (filterFull H X G)
  exact (restrictObj_le_iff _ (displayExact H) G.algebra _ _).mpr below

set_option backward.isDefEq.respectTransparency false in
/-- Full trajectory action is stronger than the minimal monotone-filter interface. -/
theorem filter_action {c : C} (h : H.obj c) (R : Behavior G.algebra.A c) :
    filter H X G h (G.algebra.a.app c R) =
      X.a.app c (insertProfile (filter H X G) (filter_map H X G) h R) := by
  classical
  have law := Algebra.hom_action (filterFull H X G) ⟨c, h⟩
    (R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩))
  change filter H X G h (G.algebra.a.app c
      (baseProfile H G.algebra (R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩)))) =
    X.a.app c (baseProfile H X ((R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩)).map
      (filterFull H X G).f)) at law
  rw [baseProfile_precompose] at law
  rw [law]
  congr 1
  apply Behavior.ext_mem
  intro d f y
  rw [baseProfile_app, Behavior.mem_map]
  change (∃ v ∈ R.app f, filter H X G (H.map f h) v = y) ↔
    y ∈ (R.app f).image (filter H X G (H.map f h))
  exact Finset.mem_image.symm

def insert {c : C} (h : H.obj c) (x : X.A.obj c) : G.algebra.A.obj c :=
  G.unit.j.app c ⟨h, x⟩

theorem insert_map {c d : C} (f : c ⟶ d) (h : H.obj c) (x : X.A.obj c) :
    G.algebra.A.map f (insert H X G h x) = insert H X G (H.map f h) (X.A.map f x) :=
  (G.unit.j.naturality_apply f ⟨h, x⟩).symm

private theorem inserted_profile {c : C} (h : H.obj c) (R : Behavior X.A c) :
    (tag (R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩))).map G.unit.j =
      insertProfile (insert H X G) (insert_map H X G) h R := by
  classical
  apply Behavior.ext_mem
  intro d f y
  rw [Behavior.mem_map]
  change (∃ w ∈ (tag (R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩))).app f,
      G.unit.j.app d w = y) ↔ y ∈ (R.app f).image (insert H X G (H.map f h))
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, same⟩
    obtain ⟨x, hx, rfl⟩ := (mem_tag _ f w).mp hw
    exact ⟨x, hx, same⟩
  · rintro ⟨x, hx, same⟩
    exact ⟨⟨H.map f h, x⟩, (mem_tag _ f _).mpr ⟨x, hx, rfl⟩, same⟩

set_option backward.isDefEq.respectTransparency false in
theorem insert_action {c : C} (h : H.obj c) (R : Behavior X.A c) :
    insert H X G h (X.a.app c R) =
      G.algebra.a.app c (insertProfile (insert H X G) (insert_map H X G) h R) := by
  have law := G.unit.full ⟨c, h⟩ (R.precompose (CategoryOfElements.π H))
  rw [pulled_action, baseProfile_precompose] at law
  change insert H X G h (X.a.app c R) = G.algebra.a.app c
    ((tag (R.precompose (CategoryOfElements.π H) (c := ⟨c, h⟩))).map G.unit.j) at law
  rw [inserted_profile] at law
  exact law

theorem insert_mono {c : C} (h : H.obj c) {x y : X.A.obj c}
    (below : AlgebraOrder.Le X x y) :
    AlgebraOrder.Le G.algebra (insert H X G h x) (insert H X G h y) := by
  change AlgebraOrder.join G.algebra _ _ = _
  have localBelow := (restrictObj_le_iff _ (displayExact H) X (d := ⟨c, h⟩) x y).mpr below
  exact (G.unit.fiber_join ⟨c, h⟩ x y).symm.trans
    (congrArg (fun z => G.unit.j.app c ⟨h, z⟩) localBelow)

private def payload : totalFunctor (pulled H X).A ⟶ X.A where
  app c := ↾fun w => w.2
  naturality := by intro c d f; ext w; rfl

noncomputable def identityHandler : DependentHandler (pulled H X) X where
  j := payload H X
  full x R := by
    change (pulled H X).a.app x R = X.a.app x.1 ((tag R).map (payload H X))
    rw [pulled_action]
    congr 1
    apply Behavior.ext_mem
    intro d f y
    rw [baseProfile_app, Behavior.mem_map]
    constructor
    · intro member
      exact ⟨⟨H.map f x.2, y⟩, (mem_tag R f _).mpr ⟨y, member, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (mem_tag R f w).mp hw
      exact hp

noncomputable def fold : G.algebra ⟶ X := G.desc (identityHandler H X)

theorem fold_insert {c : C} (h : H.obj c) (x : X.A.obj c) :
    (fold H X G).f.app c (insert H X G h x) = x :=
  congrArg (fun j : DependentHandler (pulled H X) X => j.j.app c ⟨h, x⟩)
    (G.fac (identityHandler H X))

theorem common {c : C} (h k : H.obj c) (x : X.A.obj c) :
    insert H X G h (mergeCut X H h k x) = insert H X G k (mergeCut X H h k x) := by
  classical
  let R := (Behavior.pure (B := X.A) x).mask (merge H h k)
  have left := insert_action H X G h R
  have right := insert_action H X G k R
  change insert H X G h (X.a.app c R) = insert H X G k (X.a.app c R)
  rw [left, right]
  congr 1
  apply Behavior.ext_mem
  intro d f y
  change y ∈ (R.app f).image (insert H X G (H.map f h)) ↔
    y ∈ (R.app f).image (insert H X G (H.map f k))
  rw [Finset.mem_image, Finset.mem_image]
  have tags : ∀ z ∈ R.app f, H.map f h = H.map f k := by
    intro z member
    exact ((Behavior.mem_mask _ _ f z).mp member).1
  constructor
  · rintro ⟨z, hz, same⟩
    exact ⟨z, hz, by rw [← tags z hz]; exact same⟩
  · rintro ⟨z, hz, same⟩
    exact ⟨z, hz, by rw [tags z hz]; exact same⟩

theorem joint {Q : Algebra C} (a b : G.algebra ⟶ Q)
    (same : ∀ (c : C) (h : H.obj c) (x : X.A.obj c),
      a.f.app c (insert H X G h x) = b.f.app c (insert H X G h x)) : a = b := by
  apply G.uniq
  apply DependentHandler.ext
  ext c w
  exact same c w.1 w.2

/-- Exact insertion on the supplied aggregate, with no inhabited-history assumption. -/
noncomputable def ofAggregate : MinervaOrder.FutureEvidence.HistoryInsertion X H G.algebra where
  fold := fold H X G
  ins := insert H X G
  filt := filter H X G
  ins_map := insert_map H X G
  ins_action := insert_action H X G
  ins_mono := insert_mono H X G
  filt_mono := filter_mono H X G
  fold_ins := fold_insert H X G
  filt_ins := filter_unit H X G
  common := common H X G
  joint := joint H X G

/-- The chosen canonical aggregate therefore discharges the general insertion interface. -/
noncomputable def canonical :
    MinervaOrder.FutureEvidence.HistoryInsertion X H (Aggregate.canonical (pulled H X)).algebra :=
  ofAggregate H X (Aggregate.canonical (pulled H X))

theorem exists_insertion :
    ∃ G : Algebra C, Nonempty (MinervaOrder.FutureEvidence.HistoryInsertion X H G) :=
  ⟨(Aggregate.canonical (pulled H X)).algebra, ⟨canonical H X⟩⟩

end Minerva.Affect.HistoryInsertion

/-- info: 'Minerva.Affect.HistoryInsertion.pulled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.pulled

/-- info: 'Minerva.Affect.HistoryInsertion.baseProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.baseProfile

/-- info: 'Minerva.Affect.HistoryInsertion.baseProfile_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.baseProfile_app

/-- info: 'Minerva.Affect.HistoryInsertion.baseProfile_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.baseProfile_precompose

/-- info: 'Minerva.Affect.HistoryInsertion.pulled_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.pulled_action

/-- info: 'Minerva.Affect.HistoryInsertion.displayEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.displayEvaluation

/-- info: 'Minerva.Affect.HistoryInsertion.selected_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.selected_pure

/-- info: 'Minerva.Affect.HistoryInsertion.detector_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.detector_overlap

/-- info: 'Minerva.Affect.HistoryInsertion.filterFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.filterFull

/-- info: 'Minerva.Affect.HistoryInsertion.filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.filter

/-- info: 'Minerva.Affect.HistoryInsertion.filter_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.filter_unit

/-- info: 'Minerva.Affect.HistoryInsertion.filter_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.filter_map

/-- info: 'Minerva.Affect.HistoryInsertion.filter_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.filter_mono

/-- info: 'Minerva.Affect.HistoryInsertion.filter_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.filter_action

/-- info: 'Minerva.Affect.HistoryInsertion.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert

/-- info: 'Minerva.Affect.HistoryInsertion.insert_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_map

/-- info: 'Minerva.Affect.HistoryInsertion.insert_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_action

/-- info: 'Minerva.Affect.HistoryInsertion.insert_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_mono

/-- info: 'Minerva.Affect.HistoryInsertion.identityHandler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.identityHandler

/-- info: 'Minerva.Affect.HistoryInsertion.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.fold

/-- info: 'Minerva.Affect.HistoryInsertion.fold_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.fold_insert

/-- info: 'Minerva.Affect.HistoryInsertion.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.common

/-- info: 'Minerva.Affect.HistoryInsertion.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.joint

/-- info: 'Minerva.Affect.HistoryInsertion.ofAggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.ofAggregate

/-- info: 'Minerva.Affect.HistoryInsertion.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.canonical

/-- info: 'Minerva.Affect.HistoryInsertion.exists_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.exists_insertion
