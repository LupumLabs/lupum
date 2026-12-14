import MinervaOrder.FutureEvidenceBasePositive

/-!
# Dependent extension commutes with ordinary base substitution

The witness lift preserves current membership. The body comparison retains
the dependent cast supplied by the singleton telescope square.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u}

theorem Behavior.extendContext_current {c : D.Elements} (R : Behavior (reindex θ A) c) :
    (R.extendContext θ).app (𝟙 ((CategoryOfElements.map θ).obj c)) = R.app (𝟙 c) := by
  have h := congrArg (fun S => S.app (𝟙 c)) (R.precompose_extendContext θ)
  exact h

namespace BaseSubstitution

variable (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

noncomputable def generators : MembershipTransport.generators (native θ A ⋙ Θ) ⟶
    elementsLift (CategoryOfElements.map θ) (lift θ Θ) ⋙ MembershipTransport.generators Θ where
  app x := ↾fun a => ⟨a.val, by
    change a.val ∈ (x.2.1.extendContext θ).app (𝟙 _)
    rw [Behavior.extendContext_current]
    exact a.property⟩
  naturality _ _ _ := rfl

theorem generators_bijective (x : (totalFunctor (native θ A ⋙ Θ)).Elements) :
    Function.Bijective ((generators θ Θ).app x) := by
  constructor
  · intro a b same
    have values := congrArg Subtype.val same
    exact Subtype.ext values
  · intro a
    have member := a.property
    change a.val ∈ (x.2.1.extendContext θ).app (𝟙 _) at member
    rw [Behavior.extendContext_current] at member
    exact ⟨⟨a.val, member⟩, rfl⟩

noncomputable def onWitnesses : witnesses (native θ A ⋙ Θ) ⟶
    CategoryOfElements.map θ ⋙ witnesses Θ :=
  totalNatTrans (generators θ Θ) ≫
    totalLift (CategoryOfElements.map θ) (lift θ Θ) (MembershipTransport.generators Θ)

theorem witnesses_projection :
    onWitnesses θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (projection Θ) =
      projection (native θ A ⋙ Θ) ≫ lift θ Θ := rfl

theorem witnesses_argument :
    onWitnesses θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (argument Θ) =
      argument (native θ A ⋙ Θ) := rfl

theorem witnesses_choose :
    onWitnesses θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (choose Θ) =
      choose (native θ A ⋙ Θ) ≫ liftPair θ Θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext ?_ ?_
  · apply Refinement.ext
    · exact (Behavior.extendContext_pure θ c x.2.val).symm
    · rfl
  · rfl

theorem bodyIndex_square (N : NegativeTail Θ) :
    bodyIndex (native θ A ⋙ Θ) (negativeTail θ N) ≫ singletonLift θ Θ =
      onWitnesses θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (bodyIndex Θ N) := by
  have first :
      (bodyIndex (native θ A ⋙ Θ) (negativeTail θ N) ≫ singletonLift θ Θ) ≫
          Functor.whiskerLeft (CategoryOfElements.map θ) (totalProjection (reindex (unit A) Θ)) =
        (onWitnesses θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (bodyIndex Θ N)) ≫
          Functor.whiskerLeft (CategoryOfElements.map θ) (totalProjection (reindex (unit A) Θ)) := by
    erw [Category.assoc, singletonLift_projection, bodyIndex_argument, Category.assoc,
      ← Functor.whiskerLeft_comp, bodyIndex_argument, witnesses_argument]
    rfl
  have second :
      (bodyIndex (native θ A ⋙ Θ) (negativeTail θ N) ≫ singletonLift θ Θ) ≫
          Functor.whiskerLeft (CategoryOfElements.map θ) (unitLift Θ) =
        (onWitnesses θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (bodyIndex Θ N)) ≫
          Functor.whiskerLeft (CategoryOfElements.map θ) (unitLift Θ) := by
    rw [Category.assoc, singletonLift_unit, ← Category.assoc, bodyIndex_lift,
      Category.assoc, ← liftPair_smaller, ← Category.assoc, ← witnesses_choose,
      Category.assoc, ← Functor.whiskerLeft_comp, ← bodyIndex_lift,
      Functor.whiskerLeft_comp, ← Category.assoc]
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Limits.Types.ext_of_isPullback
    ((Algebra.comprehension_isPullback (unit A) Θ).map
      ((evaluation _ (Type u)).obj ((CategoryOfElements.map θ).obj c)))
  · exact congrArg (fun f => f.app c x) first
  · exact congrArg (fun f => f.app c x) second

variable {Θ} {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def body (b : Body P) : Body ((motive θ Θ).obj P) :=
  b.precompose (elementsLift (CategoryOfElements.map θ) (singletonLift θ Θ)) ≫
    eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A)
      (singletonLift_unit θ Θ))

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem section_value_heq {K : Type u} [Category.{u} K] {X : K ⥤ Type u}
    (s : Section X) {x y : K} (same : x = y) : s.app x PUnit.unit ≍ s.app y PUnit.unit := by
  subst same
  rfl

private theorem transformation_value_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (α : X ⟶ Y) {x y : K} (same : x = y) {v : X.obj x} {w : X.obj y}
    (value : v ≍ w) : α.app x v ≍ α.app y w := by
  subst same
  cases value
  rfl

theorem chosenMap_pull (F : PositiveFamily N P) (b : Body P) :
    chosenMap (positiveFamily θ F) (body θ b) =
      generators θ Θ ≫ Functor.whiskerLeft
        (elementsLift (CategoryOfElements.map θ) (lift θ Θ)) (chosenMap F b) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro a
  let w : (witnesses (native θ A ⋙ Θ)).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let w' := (elementsLift (CategoryOfElements.map θ) (onWitnesses θ Θ)).obj w
  let p := (CategoryOfElements.map (choose (native θ A ⋙ Θ))).obj w
  let v := (eqToHom (congrArg (fun f => reindex f ((motive θ Θ).obj P).A)
    (bodyIndex_lift (native θ A ⋙ Θ) (negativeTail θ N)))).app w
      ((body θ b).app
        ((CategoryOfElements.map (bodyIndex (native θ A ⋙ Θ) (negativeTail θ N))).obj w)
        PUnit.unit)
  let v' := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N))).app w'
    (b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj w') PUnit.unit)
  have moved : v ≍ v' :=
    (family_cast_heq
      (congrArg (fun f => reindex f ((motive θ Θ).obj P).A)
        (bodyIndex_lift (native θ A ⋙ Θ) (negativeTail θ N))) w _).trans
      ((family_cast_heq
        (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A)
          (singletonLift_unit θ Θ)) _ _).trans
        ((section_value_heq b
          (congrArg (fun f => (elementsLift (CategoryOfElements.map θ) f).obj w)
            (bodyIndex_square θ Θ N))).trans
          (family_cast_heq
            (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N)) w' _).symm))
  change (positiveTransport θ F.transport).f.app p v =
    F.transport.f.app ((CategoryOfElements.map (choose Θ)).obj w') v'
  rw [positiveTransport_apply]
  apply eq_of_heq
  exact transformation_value_heq F.transport.f
    (congrArg (fun f => (elementsLift (CategoryOfElements.map θ) f).obj w)
      (witnesses_choose θ Θ).symm) moved

theorem evidence_pull (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor (native θ A ⋙ Θ)).Elements) :
    (evidence (positiveFamily θ F) (body θ b)).app x =
      (evidence F b).app ((elementsLift (CategoryOfElements.map θ) (lift θ Θ)).obj x) := by
  ext v
  erw [mem_evidence_iff, mem_evidence_iff, chosenMap_pull]
  constructor
  · rintro ⟨a, same⟩
    exact ⟨(generators θ Θ).app x a, same⟩
  · rintro ⟨a, same⟩
    obtain ⟨a', rfl⟩ := (generators_bijective θ Θ x).surjective a
    exact ⟨a', same⟩

theorem evidence_behavior (F : PositiveFamily N P) (b : Body P)
    (x : (totalFunctor (native θ A ⋙ Θ)).Elements) :
    (classify (evidence (positiveFamily θ F) (body θ b))).app x PUnit.unit =
      ((classify (evidence F b)).app
        ((elementsLift (CategoryOfElements.map θ) (lift θ Θ)).obj x) PUnit.unit).precompose
          (elementsLift (CategoryOfElements.map θ) (lift θ Θ)) := by
  apply Behavior.ext
  intro y f
  exact evidence_pull θ F b y

theorem extend_pull (F : PositiveFamily N P) (b : Body P) :
    extend (positiveFamily θ F) (body θ b) =
      (extend F b).precompose (elementsLift (CategoryOfElements.map θ) (lift θ Θ)) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  erw [extend_apply, evidence_behavior, Algebra.liftReindex_action]
  have cancel := congrArg (fun f => f.app x
    ((classify (evidence F b)).app
      ((elementsLift (CategoryOfElements.map θ) (lift θ Θ)).obj x) PUnit.unit))
    (liftedContextIso θ (lift θ Θ) P.A).hom_inv_id
  change (liftedContextIso θ (lift θ Θ) P.A).inv.app x
    (((classify (evidence F b)).app
      ((elementsLift (CategoryOfElements.map θ) (lift θ Θ)).obj x) PUnit.unit).precompose
        (elementsLift (CategoryOfElements.map θ) (lift θ Θ))) = _ at cancel
  rw [cancel]
  rfl

end BaseSubstitution
end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.extendContext_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.extendContext_current

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.generators

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.generators_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.generators_bijective

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.onWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.onWitnesses

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.witnesses_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.witnesses_projection

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.witnesses_argument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.witnesses_argument

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.witnesses_choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.witnesses_choose

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.bodyIndex_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.bodyIndex_square

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.body

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.chosenMap_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.chosenMap_pull

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.evidence_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.evidence_pull

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.evidence_behavior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.evidence_behavior

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.extend_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.extend_pull
