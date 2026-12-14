import Vav.RecordAggregate
import MinervaOrder.FutureEvidenceAssignmentWorld
import MinervaOrder.FutureEvidenceFreeWorldRestriction

/-! Certified world change rebuilds the complete record display and its free aggregate. -/

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

universe u

namespace Vav.RecordSigma

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  (J : D ⥤ C) (A : C ⥤ Type u)

private def entryEquiv {d : D}
    (x : (totalFunctor (MembershipTransport.generators (Assignment.assign A))).obj (J.obj d)) :
    (entries A).obj ⟨J.obj d, x⟩ ≃
      (entries (J ⋙ A)).obj ⟨d, (Assignment.worldGeneratorsComparison J A).app d x⟩ :=
  Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.arrowCongr (finCongr (Assignment.lookup_precompose J x.1.2 x.2).symm) (Equiv.refl _))

private theorem entry_hext {d : D}
    {x y : (totalFunctor (MembershipTransport.generators (Assignment.assign (J ⋙ A)))).obj d}
    (same : x = y) (p : (entries (J ⋙ A)).obj ⟨d, x⟩) (q : (entries (J ⋙ A)).obj ⟨d, y⟩)
    (label : p.1 = q.1)
    (values : ∀ (i : Fin (Assignment.lookup x.1.2 x.2))
      (j : Fin (Assignment.lookup y.1.2 y.2)), i.val = j.val → p.2 i = q.2 j) : HEq p q := by
  subst y
  apply heq_of_eq
  apply Prod.ext label
  funext i
  exact values i i rfl

set_option backward.isDefEq.respectTransparency false in
def worldComparison : J ⋙ totalFunctor (entries A) ⟶ totalFunctor (entries (J ⋙ A)) where
  app d := ↾fun x => ⟨(Assignment.worldGeneratorsComparison J A).app d x.1, entryEquiv J A x.1 x.2⟩
  naturality := by
    intro d e h
    ext x
    apply Sigma.ext
    · exact (Assignment.worldGeneratorsComparison J A).naturality_apply h x.1
    · apply entry_hext J A ((Assignment.worldGeneratorsComparison J A).naturality_apply h x.1)
      · rfl
      · intro i j same
        apply congrArg x.2.2
        exact Fin.ext same

private noncomputable def valueEquiv (lifts : WorldLift.UniqueFutureLift J) (d : D) :
    (totalFunctor (entries A)).obj (J.obj d) ≃ (totalFunctor (entries (J ⋙ A))).obj d :=
  Equiv.sigmaCongr ((Assignment.worldGeneratorsIso J lifts A).app d).toEquiv
    (fun x => entryEquiv J A x)

noncomputable def worldIso (lifts : WorldLift.UniqueFutureLift J) :
    J ⋙ totalFunctor (entries A) ≅ totalFunctor (entries (J ⋙ A)) :=
  NatIso.ofComponents (fun d =>
    (Equiv.ofBijective ((worldComparison J A).app d) (valueEquiv J A lifts d).bijective).toIso)
    (fun h => (worldComparison J A).naturality h)

theorem worldIso_hom (lifts : WorldLift.UniqueFutureLift J) :
    (worldIso J A lifts).hom = worldComparison J A := rfl

theorem worldComparison_identity : worldComparison (𝟭 C) A = 𝟙 (totalFunctor (entries A)) := by
  ext c x
  rfl

theorem worldComparison_comp {E : Type u} [Category.{u} E] (I : E ⥤ D) :
    worldComparison (I ⋙ J) A =
      Functor.whiskerLeft I (worldComparison J A) ≫ worldComparison I (J ⋙ A) := by
  ext e x
  rfl

noncomputable def aggregateWorldIso (lifts : WorldLift.UniqueFutureLift J)
    (exact : WorldLift.Exact J) :
    WorldLift.restrictObj J exact (aggregate A).algebra ≅ (aggregate (J ⋙ A)).algebra :=
  WorldLift.freeRestrictionIso J (WorldLift.profileBijective_of_uniqueFutureLift J lifts) exact
    (totalFunctor (entries A)) ≪≫ monad.free.mapIso (worldIso J A lifts)

theorem aggregateWorldIso_pure (lifts : WorldLift.UniqueFutureLift J)
    (exact : WorldLift.Exact J) (d : D) (x : (totalFunctor (entries A)).obj (J.obj d)) :
    (aggregateWorldIso J A lifts exact).hom.f.app d (Behavior.pure x) =
      Behavior.pure ((worldComparison J A).app d x) :=
  Behavior.map_pure (worldComparison J A) x

set_option backward.isDefEq.respectTransparency false in
theorem aggregateWorldIso_identity (exact : WorldLift.Exact (𝟭 C)) :
    (aggregateWorldIso (𝟭 C) A WorldLift.uniqueFutureLift_id exact).hom =
      (WorldLift.restrictionIdentity exact).hom.app (aggregate A).algebra := by
  apply WorldLift.restricted_free_hom_ext (𝟭 C) WorldLift.identity_profileBijective exact
    (totalFunctor (entries A))
  intro c x
  exact (aggregateWorldIso_pure (𝟭 C) A WorldLift.uniqueFutureLift_id exact c x).trans
    (congrArg Behavior.pure (congrArg (fun f => f.app c x) (worldComparison_identity A)))

set_option backward.isDefEq.respectTransparency false in
theorem aggregateWorldIso_comp {E : Type u} [Category.{u} E] (I : E ⥤ D)
    (jlifts : WorldLift.UniqueFutureLift J) (ilifts : WorldLift.UniqueFutureLift I)
    (jexact : WorldLift.Exact J) (iexact : WorldLift.Exact I) :
    (aggregateWorldIso (I ⋙ J) A (jlifts.comp J I ilifts) (jexact.comp J I iexact)).hom =
      (WorldLift.restrictionComposition J I jexact iexact).hom.app (aggregate A).algebra ≫
        (WorldLift.restriction I iexact).map (aggregateWorldIso J A jlifts jexact).hom ≫
        (aggregateWorldIso I (J ⋙ A) ilifts iexact).hom := by
  apply WorldLift.restricted_free_hom_ext (I ⋙ J)
    (WorldLift.profileBijective_of_uniqueFutureLift _ (jlifts.comp J I ilifts))
    (jexact.comp J I iexact) (totalFunctor (entries A))
  intro e x
  change (aggregateWorldIso (I ⋙ J) A _ _).hom.f.app e (Behavior.pure x) =
    (aggregateWorldIso I (J ⋙ A) ilifts iexact).hom.f.app e
      ((aggregateWorldIso J A jlifts jexact).hom.f.app (I.obj e) (Behavior.pure x))
  rw [aggregateWorldIso_pure, aggregateWorldIso_pure, aggregateWorldIso_pure,
    worldComparison_comp]
  rfl

theorem worldComparison_context {d : D} (x : (totalFunctor (entries A)).obj (J.obj d)) :
    ((worldComparison J A).app d x).1.1 =
      (Assignment.worldContextComparison J A).app d x.1.1 := rfl

theorem worldComparison_label {d : D} (x : (totalFunctor (entries A)).obj (J.obj d)) :
    ((worldComparison J A).app d x).2.1 = x.2.1 := rfl

theorem worldComparison_witness {d : D} (x : (totalFunctor (entries A)).obj (J.obj d)) :
    ((worldComparison J A).app d x).1.2.val = x.1.2.val := rfl

theorem worldComparison_length {d : D} (x : (totalFunctor (entries A)).obj (J.obj d)) :
    Assignment.lookup ((worldComparison J A).app d x).1.1.2
      ((worldComparison J A).app d x).1.2 = Assignment.lookup x.1.1.2 x.1.2 :=
  Assignment.lookup_precompose J x.1.1.2 x.1.2

theorem worldComparison_entry {d : D} (x : (totalFunctor (entries A)).obj (J.obj d))
    (i : Fin (Assignment.lookup ((worldComparison J A).app d x).1.1.2
      ((worldComparison J A).app d x).1.2)) :
    ((worldComparison J A).app d x).2.2 i =
      x.2.2 (Fin.cast (worldComparison_length J A x) i) := rfl

noncomputable def worldProjection (lifts : WorldLift.UniqueFutureLift J)
    (exact : WorldLift.Exact J) {E : Algebra C} (r : E ⟶ (aggregate A).algebra) :
    WorldLift.restrictObj J exact E ⟶ (aggregate (J ⋙ A)).algebra :=
  (WorldLift.restriction J exact).map r ≫ (aggregateWorldIso J A lifts exact).hom

set_option backward.isDefEq.respectTransparency false in
noncomputable def worldSection (lifts : WorldLift.UniqueFutureLift J)
    (exact : WorldLift.Exact J) {E : Algebra C} {r : E ⟶ (aggregate A).algebra}
    (s : Algebra.FullSection r) : Algebra.FullSection (worldProjection J A lifts exact r) :=
  ⟨(aggregateWorldIso J A lifts exact).inv ≫ (WorldLift.restriction J exact).map s.val, by
    dsimp only [worldProjection]
    rw [Category.assoc, ← Category.assoc ((WorldLift.restriction J exact).map s.val),
      ← Functor.map_comp, s.property, (WorldLift.restriction J exact).map_id, Category.id_comp, Iso.inv_hom_id]⟩

theorem worldSection_pure (lifts : WorldLift.UniqueFutureLift J)
    (exact : WorldLift.Exact J) {E : Algebra C} {r : E ⟶ (aggregate A).algebra}
    (s : Algebra.FullSection r) (d : D) (x : (totalFunctor (entries A)).obj (J.obj d)) :
    (worldSection J A lifts exact s).val.f.app d (Behavior.pure ((worldComparison J A).app d x)) =
      s.val.f.app (J.obj d) (Behavior.pure x) := by
  rw [← aggregateWorldIso_pure J A lifts exact]
  change s.val.f.app (J.obj d)
    (((aggregateWorldIso J A lifts exact).hom ≫ (aggregateWorldIso J A lifts exact).inv).f.app d
      (Behavior.pure x)) = _
  rw [Iso.hom_inv_id]
  rfl

noncomputable def worldBranchLift (lifts : WorldLift.UniqueFutureLift J)
    (exact : WorldLift.Exact J) {E : Algebra C} {r : E ⟶ (aggregate A).algebra}
    (h : (aggregate A).BranchLift r) :
    (aggregate (J ⋙ A)).BranchLift (worldProjection J A lifts exact r) :=
  (aggregate (J ⋙ A)).sectionEquiv _ (worldSection J A lifts exact ((aggregate A).liftSection h))

set_option backward.isDefEq.respectTransparency false in
theorem worldComparison_labeled {parameters : Nat} (code : Observation.RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {d : D} (R : Behavior A (J.obj d))
    (witness : (Assignment.support A).obj ⟨J.obj d, R⟩) :
    (worldComparison J A).app d (code.labeled readout values label R witness) =
      code.labeled (Functor.whiskerLeft J readout) values label (R.precompose J)
        (Assignment.worldSupportEquiv J R witness) := by
  have context : (Assignment.worldContextComparison J A).app d
      (code.context readout values R).2 =
      (code.context (Functor.whiskerLeft J readout) values (R.precompose J)).2 := by
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Assignment.ext
    intro e f a m
    rfl
  have generators : ((worldComparison J A).app d (code.labeled readout values label R witness)).1 =
      (code.labeled (Functor.whiskerLeft J readout) values label (R.precompose J)
        (Assignment.worldSupportEquiv J R witness)).1 := by
    apply Sigma.ext context
    rfl
  apply Sigma.ext generators
  apply entry_hext J A generators
  · rfl
  · intro i j same
    exact congrArg ULift.up (Observation.Continuation.eval_congr code.descriptor code.body values rfl i j same)

end Vav.RecordSigma

namespace Vav.Observation

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
  {A : C ⥤ Type u} {parameters : Nat}

set_option backward.isDefEq.respectTransparency false in
theorem RecordCode.lift_rebuilt_world (code : RecordCode parameters)
    {E : Algebra C} {r : E ⟶ (RecordSigma.aggregate A).algebra}
    (h : (RecordSigma.aggregate A).BranchLift r)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {d : D} (R : Behavior A (J.obj d))
    (witness : (Assignment.support A).obj ⟨J.obj d, R⟩) :
    (code.lift (RecordSigma.worldBranchLift J A lifts exact h)
      (Functor.whiskerLeft J readout) values label (R.precompose J)
      (Assignment.worldSupportEquiv J R witness)).val =
        (code.lift h readout values label R witness).val := by
  have lifted := ((RecordSigma.aggregate (J ⋙ A)).sectionEquiv _).left_inv
    (RecordSigma.worldSection J A lifts exact ((RecordSigma.aggregate A).liftSection h))
  refine (congrArg (fun s : Algebra.FullSection (RecordSigma.worldProjection J A lifts exact r) =>
    s.val.f.app d (Behavior.pure (code.labeled (Functor.whiskerLeft J readout) values label
      (R.precompose J) (Assignment.worldSupportEquiv J R witness)))) lifted).trans ?_
  rw [← RecordSigma.worldComparison_labeled J A]
  exact RecordSigma.worldSection_pure J A lifts exact _ d _

end Vav.Observation

/-- info: 'Vav.RecordSigma.worldComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison

/-- info: 'Vav.RecordSigma.worldIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldIso

/-- info: 'Vav.RecordSigma.worldIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldIso_hom

/-- info: 'Vav.RecordSigma.worldComparison_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_identity

/-- info: 'Vav.RecordSigma.worldComparison_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_comp

/-- info: 'Vav.RecordSigma.aggregateWorldIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.aggregateWorldIso

/-- info: 'Vav.RecordSigma.aggregateWorldIso_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.aggregateWorldIso_pure

/-- info: 'Vav.RecordSigma.aggregateWorldIso_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.aggregateWorldIso_identity

/-- info: 'Vav.RecordSigma.aggregateWorldIso_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.aggregateWorldIso_comp

/-- info: 'Vav.RecordSigma.worldComparison_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_context

/-- info: 'Vav.RecordSigma.worldComparison_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_label

/-- info: 'Vav.RecordSigma.worldComparison_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_witness

/-- info: 'Vav.RecordSigma.worldComparison_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_length

/-- info: 'Vav.RecordSigma.worldComparison_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_entry

/-- info: 'Vav.RecordSigma.worldProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldProjection

/-- info: 'Vav.RecordSigma.worldSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldSection

/-- info: 'Vav.RecordSigma.worldSection_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldSection_pure

/-- info: 'Vav.RecordSigma.worldBranchLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldBranchLift

/-- info: 'Vav.RecordSigma.worldComparison_labeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.worldComparison_labeled

/-- info: 'Vav.Observation.RecordCode.lift_rebuilt_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_rebuilt_world
