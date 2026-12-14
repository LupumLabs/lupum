import MinervaOrder.FutureEvidenceBaseExtension
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# Identity and composition for signed base substitution

The comparison acts on the dependent tail before lifting total contexts.
-/

namespace MinervaOrder.FutureEvidence.BaseSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {D E G : C ⥤ Type u}

noncomputable def tailIdentity {A : D.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    native (𝟙 D) A ⋙ Θ ≅ Θ :=
  eqToIso (congrArg (fun K => K ⋙ Θ) (native_identity A))

noncomputable def tailComposition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    native (θ ≫ ρ) A ⋙ Θ ≅ native θ (reindex ρ A) ⋙ native ρ A ⋙ Θ :=
  eqToIso (congrArg (fun K => K ⋙ Θ) (native_composition θ ρ A))

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem transformation_value_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (α : X ⟶ Y) {x y : K} (same : x = y) {v : X.obj x} {w : X.obj y}
    (value : v ≍ w) : α.app x v ≍ α.app y w := by
  subst same
  cases value
  rfl

private theorem tailIdentity_apply_heq {A : D.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)
    (x : (FutureEvidence.diagram A).Elements) (v : (native (𝟙 D) A ⋙ Θ).obj x) :
    (tailIdentity Θ).hom.app x v ≍ v :=
  family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_identity A)) x v

private theorem tailComposition_apply_heq (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)
    (x : (FutureEvidence.diagram (reindex (θ ≫ ρ) A)).Elements)
    (v : (native (θ ≫ ρ) A ⋙ Θ).obj x) : (tailComposition θ ρ Θ).hom.app x v ≍ v :=
  family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_composition θ ρ A)) x v

theorem tail_identity_left (θ : D ⟶ E) {A : E.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    tailComposition (𝟙 D) θ Θ ≪≫ tailIdentity (native θ A ⋙ Θ) =
      Iso.refl (native θ A ⋙ Θ) := by
  apply Iso.ext
  ext x v
  exact eq_of_heq ((tailIdentity_apply_heq (native θ A ⋙ Θ) x _).trans
    (tailComposition_apply_heq (𝟙 D) θ Θ x v))

theorem tail_identity_right (θ : D ⟶ E) {A : E.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    tailComposition θ (𝟙 E) Θ ≪≫ Functor.isoWhiskerLeft (native θ A) (tailIdentity Θ) =
      Iso.refl (native θ A ⋙ Θ) := by
  apply Iso.ext
  ext x v
  exact eq_of_heq ((tailIdentity_apply_heq Θ ((native θ A).obj x) _).trans
    (tailComposition_apply_heq θ (𝟙 E) Θ x v))

theorem tail_associativity (θ : D ⟶ E) (ρ : E ⟶ G) {H : C ⥤ Type u} (σ : G ⟶ H)
    {A : H.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    tailComposition θ (ρ ≫ σ) Θ ≪≫
        Functor.isoWhiskerLeft (native θ (reindex (ρ ≫ σ) A)) (tailComposition ρ σ Θ) =
      tailComposition (θ ≫ ρ) σ Θ ≪≫ tailComposition θ ρ (native σ A ⋙ Θ) := by
  apply Iso.ext
  ext x v
  have left := (tailComposition_apply_heq ρ σ Θ ((native θ (reindex (ρ ≫ σ) A)).obj x)
    ((tailComposition θ (ρ ≫ σ) Θ).hom.app x v)).trans
    (tailComposition_apply_heq θ (ρ ≫ σ) Θ x v)
  have right := (tailComposition_apply_heq θ ρ (native σ A ⋙ Θ) x
    ((tailComposition (θ ≫ ρ) σ Θ).hom.app x v)).trans
    (tailComposition_apply_heq (θ ≫ ρ) σ Θ x v)
  exact eq_of_heq (left.trans right.symm)

noncomputable def negativeIdentity {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ) :
    NegativeMap (negativeTail (𝟙 D) N) N where
  map := (tailIdentity Θ).hom
  preserves := by
    ext x δ
    apply eq_of_heq
    exact (transformation_value_heq N.restriction
      (congrArg (fun K => K.obj x) (pairs_identity A)).symm
      (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_identity A)) _ δ)).trans
        (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_identity A))
          ((CategoryOfElements.map (lowerProjection (reindex (𝟙 D) A))).obj x)
          (N.restriction.app ((pairs (𝟙 D) A).obj x) δ)).symm

noncomputable def negativeComposition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) :
    NegativeMap (negativeTail (θ ≫ ρ) N) (negativeTail θ (negativeTail ρ N)) where
  map := (tailComposition θ ρ Θ).hom
  preserves := by
    ext x δ
    apply eq_of_heq
    exact (transformation_value_heq N.restriction
      (congrArg (fun K => K.obj x) (pairs_composition θ ρ A)).symm
      (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_composition θ ρ A)) _ δ)).trans
        (family_cast_heq (congrArg (fun K => K ⋙ Θ) (native_composition θ ρ A))
          ((CategoryOfElements.map (lowerProjection (reindex (θ ≫ ρ) A))).obj x)
          (N.restriction.app ((pairs (θ ≫ ρ) A).obj x) δ)).symm

theorem lift_identity {A : D.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    lift (𝟙 D) Θ = totalNatTrans (tailIdentity Θ).hom := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (Behavior.extendContext_identity A c x.1) ?_
  exact (family_cast_heq
    (congrArg (fun K => K ⋙ Θ) (native_identity A)) ⟨c, x.1⟩ x.2).symm

theorem lift_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    lift (θ ≫ ρ) Θ = totalNatTrans (tailComposition θ ρ Θ).hom ≫
      lift θ (native ρ A ⋙ Θ) ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (lift ρ Θ) := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (Behavior.extendContext_composition θ ρ A c x.1).symm ?_
  exact (family_cast_heq
    (congrArg (fun K => K ⋙ Θ) (native_composition θ ρ A)) ⟨c, x.1⟩ x.2).symm

theorem liftPair_identity {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ) :
    liftPair (𝟙 D) Θ = (negativeIdentity N).onTail := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext ?_ ?_
  · apply Refinement.ext
    · exact Behavior.extendContext_identity A c x.1.lower
    · exact Behavior.extendContext_identity A c x.1.upper
  · exact (family_cast_heq
      (congrArg (fun K => K ⋙ Θ) (native_identity A)) ⟨c, x.1.upper⟩ x.2).symm

theorem liftPair_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) :
    liftPair (θ ≫ ρ) Θ = (negativeComposition θ ρ N).onTail ≫
      liftPair θ (native ρ A ⋙ Θ) ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (liftPair ρ Θ) := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext ?_ ?_
  · apply Refinement.ext
    · exact (Behavior.extendContext_composition θ ρ A c x.1.lower).symm
    · exact (Behavior.extendContext_composition θ ρ A c x.1.upper).symm
  · exact (family_cast_heq
      (congrArg (fun K => K ⋙ Θ) (native_composition θ ρ A)) ⟨c, x.1.upper⟩ x.2).symm

theorem singletonLift_identity {A : D.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    singletonLift (𝟙 D) Θ =
      totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map (unit A))
        (tailIdentity Θ).hom) := by
  apply (Algebra.comprehension_isPullback (unit A) Θ).hom_ext
  · rfl
  · change singletonLift (𝟙 D) Θ ≫ unitLift Θ = _
    erw [singletonLift_unit, lift_identity]
    rfl

theorem singletonLift_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    singletonLift (θ ≫ ρ) Θ =
      totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map (unit (reindex (θ ≫ ρ) A)))
        (tailComposition θ ρ Θ).hom) ≫
      singletonLift θ (native ρ A ⋙ Θ) ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (singletonLift ρ Θ) := by
  have square : singletonLift (θ ≫ ρ) Θ ≫
        Functor.whiskerLeft (CategoryOfElements.map (θ ≫ ρ)) (unitLift Θ) =
      (totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map (unit (reindex (θ ≫ ρ) A)))
        (tailComposition θ ρ Θ).hom) ≫
      singletonLift θ (native ρ A ⋙ Θ) ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (singletonLift ρ Θ)) ≫
          Functor.whiskerLeft (CategoryOfElements.map (θ ≫ ρ)) (unitLift Θ) := by
    rw [singletonLift_unit, lift_composition]
    change unitLift (native (θ ≫ ρ) A ⋙ Θ) ≫ _ =
      (totalNatTrans _ ≫ singletonLift θ (native ρ A ⋙ Θ) ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (singletonLift ρ Θ)) ≫
          Functor.whiskerLeft (CategoryOfElements.map θ)
            (Functor.whiskerLeft (CategoryOfElements.map ρ) (unitLift Θ))
    simp only [Category.assoc]
    erw [← Functor.whiskerLeft_comp, singletonLift_unit, Functor.whiskerLeft_comp,
      ← Category.assoc (singletonLift θ (native ρ A ⋙ Θ))]
    erw [singletonLift_unit]
    rfl
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Limits.Types.ext_of_isPullback
    ((Algebra.comprehension_isPullback (unit A) Θ).map
      ((evaluation _ (Type u)).obj ((CategoryOfElements.map (θ ≫ ρ)).obj c)))
  · rfl
  · exact congrArg (fun f => f.app c x) square

noncomputable def motiveIdentity {A : D.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    motive (𝟙 D) Θ ≅ Algebra.reindex (totalNatTrans (tailIdentity Θ).hom) :=
  eqToIso (congrArg (fun f => Algebra.liftReindex (𝟙 D) f) (lift_identity Θ)) ≪≫
    Algebra.liftReindexIdentityBase (totalNatTrans (tailIdentity Θ).hom)

noncomputable def motiveComposition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    motive (θ ≫ ρ) Θ ≅ motive ρ Θ ⋙ motive θ (native ρ A ⋙ Θ) ⋙
      Algebra.reindex (totalNatTrans (tailComposition θ ρ Θ).hom) :=
  Algebra.liftReindexFactorization θ (lift θ (native ρ A ⋙ Θ)) ρ (lift ρ Θ)
    (totalNatTrans (tailComposition θ ρ Θ).hom) (lift (θ ≫ ρ) Θ) (lift_composition θ ρ Θ)

private theorem functor_eqToHom_app_f {K L : Type u} [Category.{u} K] [Category.{u} L]
    {F G : Algebra K ⥤ Algebra L} (h : F = G) (P : Algebra K) :
    ((eqToHom h).app P).f = eqToHom (congrArg (fun H => (H.obj P).A) h) := by
  subst h
  rfl

theorem motiveIdentity_hom {A : D.Elements ⥤ Type u}
    (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)
    (P : Algebra (totalFunctor Θ).Elements) :
    ((motiveIdentity Θ).hom.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map (𝟙 D)) f ⋙ P.A)
        (lift_identity Θ)) := by
  change ((eqToHom (congrArg (fun f => Algebra.liftReindex (𝟙 D) f)
    (lift_identity Θ))).app P).f = _
  rw [functor_eqToHom_app_f]
  rfl

theorem motiveComposition_hom (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)
    (P : Algebra (totalFunctor Θ).Elements) :
    ((motiveComposition θ ρ Θ).hom.app P).f =
      eqToHom (congrArg (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
        (lift_composition θ ρ Θ)) := by
  exact Algebra.liftReindexFactorization_hom θ (lift θ (native ρ A ⋙ Θ)) ρ (lift ρ Θ)
    (totalNatTrans (tailComposition θ ρ Θ).hom) (lift (θ ≫ ρ) Θ) (lift_composition θ ρ Θ) P

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.tailIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.tailIdentity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.tailComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.tailComposition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.tail_identity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.tail_identity_left

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.tail_identity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.tail_identity_right

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.tail_associativity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.tail_associativity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeIdentity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeComposition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.lift_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.lift_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.lift_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.lift_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveIdentity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveComposition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveIdentity_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveIdentity_hom

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.motiveComposition_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.motiveComposition_hom
