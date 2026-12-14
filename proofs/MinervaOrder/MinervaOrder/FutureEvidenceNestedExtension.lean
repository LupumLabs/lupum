import MinervaOrder.FutureEvidenceChosenRefinement
import MinervaOrder.FutureEvidenceKleisliPositive

/-!+# Nested native evidence along a Kleisli map

Inner evidence is transported as a whole behavior before the outer algebra
action. The endpoint set is finite; its members retain every future component.
-/

namespace MinervaOrder.FutureEvidence.NestedExtension

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def transportEvidence (F : PositiveFamily N P) :
    reindex (smallerTail Θ N) (FutureEvidence.diagram P.A) ⟶
      reindex (largerTail Θ) (FutureEvidence.diagram P.A) :=
  (contextIso (smallerTail Θ N) P.A).hom ≫ FutureEvidence.map F.transport.f ≫
    (contextIso (largerTail Θ) P.A).inv

theorem transportEvidence_action (F : PositiveFamily N P) :
    transportEvidence F ≫ Functor.whiskerLeft (CategoryOfElements.map (largerTail Θ)) P.a =
      Functor.whiskerLeft (CategoryOfElements.map (smallerTail Θ N)) P.a ≫ F.transport.f := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro R
  have h := F.action x (R.precompose (CategoryOfElements.map (smallerTail Θ N)))
  rw [Algebra.reindex_action, Behavior.extendContext_precompose, Algebra.reindex_action] at h
  exact h.symm

open scoped Classical in
theorem transportEvidence_current (F : PositiveFamily N P) (p : (tailContext Θ).Elements)
    (R : Behavior P.A ((CategoryOfElements.map (smallerTail Θ N)).obj p)) :
    ((transportEvidence F).app p R).app
        (𝟙 ((CategoryOfElements.map (largerTail Θ)).obj p)) =
      (R.app (𝟙 ((CategoryOfElements.map (smallerTail Θ N)).obj p))).image
        (F.transport.f.app p) := by
  have h := congrArg (fun S => S.app (𝟙 p))
    (Behavior.precompose_extendContext (largerTail Θ)
      ((R.precompose (CategoryOfElements.map (smallerTail Θ N))).map F.transport.f))
  exact h

open scoped Classical in
theorem transported_evidence_current (F : PositiveFamily N P) (b : Body P)
    (p : (tailContext Θ).Elements) :
    ((transportEvidence F).app p ((classify (evidence F b)).app
      ((CategoryOfElements.map (smallerTail Θ N)).obj p) PUnit.unit)).app
        (𝟙 ((CategoryOfElements.map (largerTail Θ)).obj p)) =
      (p.2.1.lower.app (𝟙 p.1)).attach.image (fun a =>
        (chosenMap F b).app ((CategoryOfElements.map (largerTail Θ)).obj p)
          ((MembershipTransport.inclusion Θ N).app p a)) := by
  rw [transportEvidence_current]
  change ((evidence F b).app ((CategoryOfElements.map (smallerTail Θ N)).obj p)).image
    (F.transport.f.app p) = _
  rw [evidence_app]
  erw [Finset.image_image]
  exact Finset.image_congr (fun a _ => chosenMap_refinement F b p a)

private noncomputable def sectionAlong {D E : C ⥤ Type u} {θ ρ : D ⟶ E}
    (same : θ = ρ) {X : E.Elements ⥤ Type u} (s : Section X) : Section (reindex ρ X) :=
  s.precompose (CategoryOfElements.map θ) ≫ eqToHom (congrArg (fun f => reindex f X) same)

private theorem sectionAlong_eq {D E : C ⥤ Type u} {θ ρ : D ⟶ E}
    (same : θ = ρ) {X : E.Elements ⥤ Type u} (s : Section X) :
    sectionAlong same s = s.precompose (CategoryOfElements.map ρ) := by
  subst same
  rfl

variable {A : C ⥤ Type u} (g : A ⟶ FutureEvidence.diagram B)

noncomputable def pulledSection (s : Section P.A) :
    Section ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).A :=
  s.precompose (CategoryOfElements.map (KleisliRefinement.lift g Θ))

noncomputable def body (s : Section P.A) :
    Body ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P) :=
  (pulledSection g s).precompose
    (CategoryOfElements.map (unitLift (reindex (Safety.kleisli g) Θ)))

noncomputable def comparedBody (s : Section P.A) :
    Body ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P) :=
  sectionAlong (KleisliRefinement.singletonComparison_lift g Θ) s

noncomputable def nestedSection (F : PositiveFamily N P) (b : Body P) :
    Section (reindex (projection (reindex (Safety.kleisli g) Θ))
      (FutureEvidence.diagram ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).A)) :=
  (classify (evidence F b)).precompose
      (CategoryOfElements.map (choose (reindex (Safety.kleisli g) Θ) ≫
        KleisliRefinement.liftPair g Θ ≫ smallerTail Θ N)) ≫
    Functor.whiskerLeft
      (CategoryOfElements.map (choose (reindex (Safety.kleisli g) Θ) ≫
        KleisliRefinement.liftPair g Θ)) (transportEvidence F) ≫
      Functor.whiskerLeft
        (CategoryOfElements.map (projection (reindex (Safety.kleisli g) Θ)))
        (contextIso (KleisliRefinement.lift g Θ) P.A).hom

noncomputable def nestedMap (F : PositiveFamily N P) (b : Body P) :
    MembershipTransport.generators (reindex (Safety.kleisli g) Θ) ⟶
      FutureEvidence.diagram ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).A where
  app x := ↾fun a => (nestedSection g F b).app ⟨x.1, ⟨x.2, a⟩⟩ PUnit.unit
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro a
    let source : (MembershipTransport.generators (reindex (Safety.kleisli g) Θ)).Elements := ⟨x, a⟩
    let target : (MembershipTransport.generators (reindex (Safety.kleisli g) Θ)).Elements :=
      ⟨y, (MembershipTransport.generators (reindex (Safety.kleisli g) Θ)).map f a⟩
    let k : source ⟶ target := CategoryOfElements.homMk _ _ f rfl
    exact (nestedSection g F b).naturality_apply ((flattenElements _).map k) PUnit.unit

noncomputable def nestedEvidence (F : PositiveFamily N P) (b : Body P) :
    Computation (FutureEvidence.diagram ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).A) :=
  (bound (Θ := reindex (Safety.kleisli g) Θ)).selected.map (nestedMap g F b)

open scoped Classical in
theorem nestedEvidence_app (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements) :
    (nestedEvidence g F b).app x =
      (x.2.1.app (𝟙 x.1)).attach.image ((nestedMap g F b).app x) := rfl

private noncomputable def selectedPair
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements)
    (a : (MembershipTransport.generators (reindex (Safety.kleisli g) Θ)).obj x) :
    (tailContext Θ).Elements :=
  (CategoryOfElements.map
    (choose (reindex (Safety.kleisli g) Θ) ≫ KleisliRefinement.liftPair g Θ)).obj
      ⟨x.1, ⟨x.2, a⟩⟩

open scoped Classical in
private theorem nestedMap_current (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements)
    (a : (MembershipTransport.generators (reindex (Safety.kleisli g) Θ)).obj x) :
    ((nestedMap g F b).app x a).app (𝟙 x) =
      ((selectedPair g x a).2.1.lower.app (𝟙 x.1)).attach.image (fun d =>
        (chosenMap F b).app ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x)
          ((MembershipTransport.inclusion Θ N).app (selectedPair g x a) d)) :=
  transported_evidence_current F b (selectedPair g x a)

private theorem section_cast {D E : C ⥤ Type u} {θ ρ : D ⟶ E} (same : θ = ρ)
    {X : E.Elements ⥤ Type u} (s : Section X) (x : D.Elements) :
    (eqToHom (congrArg (fun f => reindex f X) same)).app x
        (s.app ((CategoryOfElements.map θ).obj x) PUnit.unit) =
      s.app ((CategoryOfElements.map ρ).obj x) PUnit.unit := by
  subst same
  rfl

theorem body_comparison (s : Section P.A) : comparedBody g s = body g s := by
  exact sectionAlong_eq (KleisliRefinement.singletonComparison_lift g Θ) s

theorem nestedMap_action (F : PositiveFamily N P) (b : Body P) :
    nestedMap g F b ≫ ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).a =
      chosenMap (KleisliRefinement.positiveFamily g F) (body g (extend F b)) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro a
  let w : (witnesses (reindex (Safety.kleisli g) Θ)).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let p := (CategoryOfElements.map
    (choose (reindex (Safety.kleisli g) Θ) ≫ KleisliRefinement.liftPair g Θ)).obj w
  let E := (classify (evidence F b)).app
    ((CategoryOfElements.map (smallerTail Θ N)).obj p) PUnit.unit
  let R := (transportEvidence F).app p E
  have action := congrArg (fun f => f.app p E) (transportEvidence_action F)
  have moved := section_cast
    (bodyIndex_lift (reindex (Safety.kleisli g) Θ) (KleisliRefinement.negativeTail g N))
    (pulledSection g (extend F b)) w
  change ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).a.app x
    (R.precompose (CategoryOfElements.map (KleisliRefinement.lift g Θ))) = _
  rw [Algebra.reindex_action, Behavior.extendContext_precompose]
  exact action.trans (congrArg (F.transport.f.app p) moved.symm)

theorem nestedEvidence_action (F : PositiveFamily N P) (b : Body P) :
    (nestedEvidence g F b).map ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).a =
      evidence (KleisliRefinement.positiveFamily g F) (body g (extend F b)) := by
  classical
  unfold nestedEvidence evidence
  rw [← nestedMap_action g F b]
  apply Computation.ext
  intro x
  exact Finset.image_image

theorem extend_nested (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements) :
    (extend (KleisliRefinement.positiveFamily g F) (body g (extend F b))).app x PUnit.unit =
      ((Algebra.reindex (KleisliRefinement.lift g Θ)).obj P).a.app x
        (((classify (nestedEvidence g F b)).app x PUnit.unit).join) := by
  rw [extend_apply, ← nestedEvidence_action, classify_map]
  exact (Algebra.action_join _ x ((classify (nestedEvidence g F b)).app x PUnit.unit)).symm

theorem nestedEvidence_join (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor (reindex (Safety.kleisli g) Θ)).Elements) :
    ((classify (nestedEvidence g F b)).app x PUnit.unit).join =
      ((classify (evidence F b)).app
        ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj x) PUnit.unit).precompose
          (CategoryOfElements.map (KleisliRefinement.lift g Θ)) := by
  classical
  apply Behavior.ext
  intro y k
  change ((nestedEvidence g F b).app y).biUnion (fun R => R.app (𝟙 y)) =
    (evidence F b).app ((CategoryOfElements.map (KleisliRefinement.lift g Θ)).obj y)
  rw [nestedEvidence_app, evidence_app]
  ext v
  constructor
  · intro member
    obtain ⟨R, hr, hv⟩ := Finset.mem_biUnion.mp member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    rw [nestedMap_current] at hv
    obtain ⟨d, _, same⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr
      ⟨(MembershipTransport.inclusion Θ N).app (selectedPair g y a) d,
        Finset.mem_attach _ _, same⟩
  · intro member
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp member
    have hd := d.property
    change d.val ∈ ((Safety.kleisli g).app y.1 y.2.1).app (𝟙 y.1) at hd
    rw [Safety.kleisli_component] at hd
    obtain ⟨a, ha, had⟩ := Finset.mem_biUnion.mp hd
    let selected : (MembershipTransport.generators (reindex (Safety.kleisli g) Θ)).obj y :=
      ⟨a, ha⟩
    let p := selectedPair g y selected
    have small : d.val ∈ p.2.1.lower.app (𝟙 y.1) := by
      change d.val ∈ ((Safety.kleisli g).app y.1 (Behavior.pure a)).app (𝟙 y.1)
      have single := congrArg (fun f => f.app y.1 a) (KleisliRefinement.unit_kleisli g)
      change (Safety.kleisli g).app y.1 (Behavior.pure a) = g.app y.1 a at single
      exact (congrArg (fun R : Behavior B y.1 => d.val ∈ R.app (𝟙 y.1)) single).mpr had
    let inner : (MembershipTransport.generators Θ).obj
        ((CategoryOfElements.map (smallerTail Θ N)).obj p) := ⟨d.val, small⟩
    refine Finset.mem_biUnion.mpr ⟨(nestedMap g F b).app y selected,
      Finset.mem_image.mpr ⟨selected, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [nestedMap_current]
    exact Finset.mem_image.mpr ⟨inner, Finset.mem_attach _ _, rfl⟩

theorem composition (F : PositiveFamily N P) (b : Body P) :
    extend (KleisliRefinement.positiveFamily g F) (body g (extend F b)) =
      pulledSection g (extend F b) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [extend_nested, nestedEvidence_join, Algebra.reindex_action,
    Behavior.extendContext_precompose]
  rfl

theorem composition_comparison (F : PositiveFamily N P) (b : Body P) :
    extend (KleisliRefinement.positiveFamily g F) (comparedBody g (extend F b)) =
      pulledSection g (extend F b) := by
  rw [body_comparison]
  exact composition g F b

end MinervaOrder.FutureEvidence.NestedExtension

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.transportEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.transportEvidence

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.transportEvidence_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.transportEvidence_action

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.transportEvidence_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.transportEvidence_current

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.transported_evidence_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.transported_evidence_current

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.pulledSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.pulledSection

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.body

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.comparedBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.comparedBody

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedSection

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedMap

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence_app

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.body_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.body_comparison

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedMap_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedMap_action

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence_action

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.extend_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.extend_nested

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.nestedEvidence_join

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.composition

/-- info: 'MinervaOrder.FutureEvidence.NestedExtension.composition_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NestedExtension.composition_comparison
