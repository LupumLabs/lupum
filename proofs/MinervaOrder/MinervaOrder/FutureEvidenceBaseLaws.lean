import MinervaOrder.FutureEvidenceBaseCoherence
import MinervaOrder.FutureEvidenceDependentExtensionMaps

/-!
# Signed families and extension under coherent base substitution
-/

namespace MinervaOrder.FutureEvidence.BaseSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {D E G : C ⥤ Type u}

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem carrier_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (h : X ⟶ Y) (same : X = Y) (carrier : h = eqToHom same) (x : K) (v : X.obj x) :
    h.app x v ≍ v := by
  rw [carrier]
  exact family_cast_heq same x v

private theorem transport_value_heq {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω : (FutureEvidence.diagram T).Elements ⥤ Type u} {M : NegativeTail Ω}
    {P : Algebra (totalFunctor Ω).Elements} (α : PositiveTransport Ω M P)
    {x y : (tailContext Ω).Elements} (same : x = y)
    {v : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj x)}
    {w : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj y)}
    (value : v ≍ w) : α.f.app x v ≍ α.f.app y w := by
  subst same
  cases value
  rfl

private theorem section_value_heq {K : Type u} [Category.{u} K] {X : K ⥤ Type u}
    (s : Section X) {x y : K} (same : x = y) : s.app x PUnit.unit ≍ s.app y PUnit.unit := by
  subst same
  rfl

private theorem tail_transport_heq {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω Ψ : (FutureEvidence.diagram T).Elements ⥤ Type u}
    {M : NegativeTail Ω} {N : NegativeTail Ψ} (h : NegativeMap M N)
    {P : Algebra (totalFunctor Ψ).Elements} (α : PositiveTransport Ψ N P)
    (x : (tailContext Ω).Elements) (y : (tailContext Ψ).Elements)
    (same : (CategoryOfElements.map h.onTail).obj x = y)
    (v : P.A.obj ((CategoryOfElements.map
      (smallerTail Ω M ≫ totalNatTrans h.map)).obj x))
    (w : P.A.obj ((CategoryOfElements.map (smallerTail Ψ N)).obj y)) (values : v ≍ w) :
    (h.positiveTransport α).f.app x v ≍ α.f.app y w := by
  rw [NegativeMap.positiveTransport_apply]
  exact transport_value_heq α same ((family_cast_heq
    (congrArg (fun f => reindex f P.A) h.smaller_square.symm) x v).trans values)

private theorem body_value_heq (θ : D ⟶ E) {A : E.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {P : Algebra (totalFunctor Θ).Elements} (b : Body P)
    (x : (singletonContext (native θ A ⋙ Θ)).Elements) :
    (body θ b).app x PUnit.unit ≍
      b.app ((elementsLift (CategoryOfElements.map θ) (singletonLift θ Θ)).obj x) PUnit.unit :=
  family_cast_heq
    (congrArg (fun f => elementsLift (CategoryOfElements.map θ) f ⋙ P.A)
      (singletonLift_unit θ Θ)) x _

private def positiveMapOfHom {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω : (FutureEvidence.diagram T).Elements ⥤ Type u} {M : NegativeTail Ω}
    {P Q : Algebra (totalFunctor Ω).Elements} {F : PositiveFamily M P} {G : PositiveFamily M Q}
    (h : P ⟶ Q)
    (preserves : ∀ (x : (tailContext Ω).Elements)
      (v : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj x)),
      G.transport.f.app x (h.f.app ((CategoryOfElements.map (smallerTail Ω M)).obj x) v) =
        h.f.app ((CategoryOfElements.map (largerTail Ω)).obj x) (F.transport.f.app x v)) :
    PositiveMap F G where
  map := h
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact preserves x v

private theorem iterated_transport_apply (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (α : PositiveTransport Θ N P)
    (x : (tailContext (native θ (reindex ρ A) ⋙ native ρ A ⋙ Θ)).Elements)
    (v : P.A.obj ((elementsLift (CategoryOfElements.map θ) (liftPair θ (native ρ A ⋙ Θ)) ⋙
      elementsLift (CategoryOfElements.map ρ) (liftPair ρ Θ) ⋙
      CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (positiveTransport θ (positiveTransport ρ α)).f.app x v =
      α.f.app ((elementsLift (CategoryOfElements.map ρ) (liftPair ρ Θ)).obj
        ((elementsLift (CategoryOfElements.map θ) (liftPair θ (native ρ A ⋙ Θ))).obj x)) v := by
  rw [positiveTransport_apply, positiveTransport_apply]

private theorem identity_preserves {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (α : PositiveTransport Θ N P)
    (k : elementsLift (CategoryOfElements.map (𝟙 D)) (lift (𝟙 D) Θ) ⋙ P.A ⟶
      CategoryOfElements.map (totalNatTrans (tailIdentity Θ).hom) ⋙ P.A)
    (carrier : k = eqToHom (congrArg
      (fun f => elementsLift (CategoryOfElements.map (𝟙 D)) f ⋙ P.A) (lift_identity Θ)))
    (x : (tailContext (native (𝟙 D) A ⋙ Θ)).Elements)
    (v : (elementsLift (CategoryOfElements.map (𝟙 D)) (lift (𝟙 D) Θ) ⋙ P.A).obj
      ((CategoryOfElements.map (smallerTail _ (negativeTail (𝟙 D) N))).obj x)) :
    ((negativeIdentity N).positiveTransport α).f.app x
        (k.app ((CategoryOfElements.map (smallerTail _ (negativeTail (𝟙 D) N))).obj x) v) =
      k.app ((CategoryOfElements.map (largerTail _)).obj x)
        ((positiveTransport (𝟙 D) α).f.app x v) := by
  let z := (CategoryOfElements.map (smallerTail _ (negativeTail (𝟙 D) N))).obj x
  let z' := (CategoryOfElements.map (largerTail (native (𝟙 D) A ⋙ Θ))).obj x
  let q := (elementsLift (CategoryOfElements.map (𝟙 D)) (liftPair (𝟙 D) Θ)).obj x
  have input := carrier_cast_heq k
    (congrArg (fun f => elementsLift (CategoryOfElements.map (𝟙 D)) f ⋙ P.A)
      (lift_identity Θ)) carrier z v
  have left := tail_transport_heq (negativeIdentity N) α x q
    (congrArg (fun f => (elementsLift (CategoryOfElements.map (𝟙 D)) f).obj x)
      (liftPair_identity N)).symm (k.app z v) v input
  have right : k.app z' ((positiveTransport (𝟙 D) α).f.app x v) ≍
      α.f.app q v :=
    carrier_cast_heq k
      (congrArg (fun f => elementsLift (CategoryOfElements.map (𝟙 D)) f ⋙ P.A)
        (lift_identity Θ)) carrier z' ((positiveTransport (𝟙 D) α).f.app x v)
  exact eq_of_heq (left.trans right.symm)

noncomputable def positiveIdentity {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveMap (positiveFamily (𝟙 D) F) ((negativeIdentity N).positiveFamily F) :=
  positiveMapOfHom ((motiveIdentity Θ).hom.app P)
    (identity_preserves F.transport ((motiveIdentity Θ).hom.app P).f (motiveIdentity_hom Θ P))

private theorem composition_transport_heq (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (α : PositiveTransport Θ N P)
    (x : (tailContext (native (θ ≫ ρ) A ⋙ Θ)).Elements)
    (v : ((motive θ (native ρ A ⋙ Θ)).obj ((motive ρ Θ).obj P)).A.obj
      ((CategoryOfElements.map (smallerTail _ (negativeTail (θ ≫ ρ) N) ≫
        totalNatTrans (tailComposition θ ρ Θ).hom)).obj x))
    (w : P.A.obj ((elementsLift (CategoryOfElements.map (θ ≫ ρ)) (liftPair (θ ≫ ρ) Θ) ⋙
      CategoryOfElements.map (smallerTail Θ N)).obj x)) (values : v ≍ w) :
    ((negativeComposition θ ρ N).positiveTransport
        (positiveTransport θ (positiveTransport ρ α))).f.app x v ≍
      α.f.app ((elementsLift (CategoryOfElements.map (θ ≫ ρ)) (liftPair (θ ≫ ρ) Θ)).obj x) w := by
  let p := (CategoryOfElements.map (negativeComposition θ ρ N).onTail).obj x
  let q := (elementsLift (CategoryOfElements.map (θ ≫ ρ)) (liftPair (θ ≫ ρ) Θ)).obj x
  let p' := (elementsLift (CategoryOfElements.map ρ) (liftPair ρ Θ)).obj
    ((elementsLift (CategoryOfElements.map θ) (liftPair θ (native ρ A ⋙ Θ))).obj p)
  let v' := (eqToHom (congrArg
    (fun f => reindex f ((motive θ (native ρ A ⋙ Θ)).obj ((motive ρ Θ).obj P)).A)
    (negativeComposition θ ρ N).smaller_square.symm)).app x v
  have cast_input : v' ≍ v := family_cast_heq
    (congrArg (fun f => reindex f ((motive θ (native ρ A ⋙ Θ)).obj ((motive ρ Θ).obj P)).A)
      (negativeComposition θ ρ N).smaller_square.symm) x v
  have left := tail_transport_heq (negativeComposition θ ρ N)
    (positiveTransport θ (positiveTransport ρ α)) x p rfl v v' cast_input.symm
  have same : p' = q :=
    (congrArg (fun f => (elementsLift (CategoryOfElements.map (θ ≫ ρ)) f).obj x)
      (liftPair_composition θ ρ N)).symm
  have moved : α.f.app p' v' ≍ α.f.app q w :=
    transport_value_heq α same (cast_input.trans values)
  have iterated := heq_of_eq (iterated_transport_apply θ ρ α p v')
  exact left.trans (iterated.trans moved)

private theorem composition_preserves (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements} (α : PositiveTransport Θ N P)
    (k : elementsLift (CategoryOfElements.map (θ ≫ ρ)) (lift (θ ≫ ρ) Θ) ⋙ P.A ⟶
      CategoryOfElements.map (totalNatTrans (tailComposition θ ρ Θ).hom) ⋙
        elementsLift (CategoryOfElements.map θ) (lift θ (native ρ A ⋙ Θ)) ⋙
        elementsLift (CategoryOfElements.map ρ) (lift ρ Θ) ⋙ P.A)
    (carrier : k = eqToHom (congrArg
      (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
      (lift_composition θ ρ Θ)))
    (x : (tailContext (native (θ ≫ ρ) A ⋙ Θ)).Elements)
    (v : (elementsLift (CategoryOfElements.map (θ ≫ ρ)) (lift (θ ≫ ρ) Θ) ⋙ P.A).obj
      ((CategoryOfElements.map (smallerTail _ (negativeTail (θ ≫ ρ) N))).obj x)) :
    ((negativeComposition θ ρ N).positiveTransport
      (positiveTransport θ (positiveTransport ρ α))).f.app x
        (k.app ((CategoryOfElements.map (smallerTail _ (negativeTail (θ ≫ ρ) N))).obj x) v) =
      k.app ((CategoryOfElements.map (largerTail _)).obj x)
        ((positiveTransport (θ ≫ ρ) α).f.app x v) := by
  let z := (CategoryOfElements.map (smallerTail _ (negativeTail (θ ≫ ρ) N))).obj x
  let z' := (CategoryOfElements.map (largerTail (native (θ ≫ ρ) A ⋙ Θ))).obj x
  let q := (elementsLift (CategoryOfElements.map (θ ≫ ρ)) (liftPair (θ ≫ ρ) Θ)).obj x
  have input := carrier_cast_heq k
    (congrArg (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
      (lift_composition θ ρ Θ)) carrier z v
  have left := composition_transport_heq θ ρ α x (k.app z v) v input
  have right : k.app z' ((positiveTransport (θ ≫ ρ) α).f.app x v) ≍
      α.f.app q v :=
    carrier_cast_heq k
      (congrArg (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
        (lift_composition θ ρ Θ)) carrier z' ((positiveTransport (θ ≫ ρ) α).f.app x v)
  exact eq_of_heq (left.trans right.symm)

noncomputable def positiveComposition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveMap (positiveFamily (θ ≫ ρ) F)
      ((negativeComposition θ ρ N).positiveFamily (positiveFamily θ (positiveFamily ρ F))) :=
  positiveMapOfHom ((motiveComposition θ ρ Θ).hom.app P)
    (composition_preserves θ ρ F.transport ((motiveComposition θ ρ Θ).hom.app P).f
      (motiveComposition_hom θ ρ Θ P))

private theorem identity_body {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ)
    {P : Algebra (totalFunctor Θ).Elements} (b : Body P)
    (k : (motive (𝟙 D) Θ).obj P ⟶ (Algebra.reindex (totalNatTrans (tailIdentity Θ).hom)).obj P)
    (carrier : k.f = eqToHom (congrArg
      (fun f => elementsLift (CategoryOfElements.map (𝟙 D)) f ⋙ P.A) (lift_identity Θ))) :
    mapBody k (body (𝟙 D) b) = TailSubstitution.body (negativeIdentity N) b := by
  ext x t
  cases t
  change k.f.app ((CategoryOfElements.map (unitLift (native (𝟙 D) A ⋙ Θ))).obj x)
    ((body (𝟙 D) b).app x PUnit.unit) = _
  apply eq_of_heq
  exact (carrier_cast_heq k.f
    (congrArg (fun f => elementsLift (CategoryOfElements.map (𝟙 D)) f ⋙ P.A)
      (lift_identity Θ)) carrier _ _).trans
    ((body_value_heq (𝟙 D) b x).trans
      (section_value_heq b
        (congrArg (fun f => (elementsLift (CategoryOfElements.map (𝟙 D)) f).obj x)
          (singletonLift_identity Θ))))

theorem body_identity {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ)
    {P : Algebra (totalFunctor Θ).Elements} (b : Body P) :
    mapBody ((motiveIdentity Θ).hom.app P) (body (𝟙 D) b) =
      TailSubstitution.body (negativeIdentity N) b :=
  identity_body N b _ (motiveIdentity_hom Θ P)

private theorem composition_body (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) {P : Algebra (totalFunctor Θ).Elements} (b : Body P)
    (k : (motive (θ ≫ ρ) Θ).obj P ⟶
      ((motive ρ Θ ⋙ motive θ (native ρ A ⋙ Θ) ⋙
        Algebra.reindex (totalNatTrans (tailComposition θ ρ Θ).hom)).obj P))
    (carrier : k.f = eqToHom (congrArg
      (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
      (lift_composition θ ρ Θ))) :
    mapBody k (body (θ ≫ ρ) b) =
      TailSubstitution.body (negativeComposition θ ρ N) (body θ (body ρ b)) := by
  ext x t
  cases t
  change k.f.app ((CategoryOfElements.map (unitLift (native (θ ≫ ρ) A ⋙ Θ))).obj x)
    ((body (θ ≫ ρ) b).app x PUnit.unit) = _
  let x' := (CategoryOfElements.map
    (TailSubstitution.onSingleton (negativeComposition θ ρ N))).obj x
  let y := (elementsLift (CategoryOfElements.map θ) (singletonLift θ (native ρ A ⋙ Θ))).obj x'
  have iterated := (body_value_heq θ (body ρ b) x').trans (body_value_heq ρ b y)
  apply eq_of_heq
  exact (carrier_cast_heq k.f
    (congrArg (fun f => elementsLift (CategoryOfElements.map (θ ≫ ρ)) f ⋙ P.A)
      (lift_composition θ ρ Θ)) carrier _ _).trans
    ((body_value_heq (θ ≫ ρ) b x).trans
      ((section_value_heq b
        (congrArg (fun f => (elementsLift (CategoryOfElements.map (θ ≫ ρ)) f).obj x)
          (singletonLift_composition θ ρ Θ))).trans iterated.symm))

theorem body_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) {P : Algebra (totalFunctor Θ).Elements} (b : Body P) :
    mapBody ((motiveComposition θ ρ Θ).hom.app P) (body (θ ≫ ρ) b) =
      TailSubstitution.body (negativeComposition θ ρ N) (body θ (body ρ b)) :=
  composition_body θ ρ N b _ (motiveComposition_hom θ ρ Θ P)

theorem extend_identity {A : D.Elements ⥤ Type u}
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) (b : Body P) :
    extend (positiveFamily (𝟙 D) F) (body (𝟙 D) b) ≫ ((motiveIdentity Θ).hom.app P).f =
      (extend F b).precompose (CategoryOfElements.map (totalNatTrans (tailIdentity Θ).hom)) := by
  change extend (positiveFamily (𝟙 D) F) (body (𝟙 D) b) ≫ (positiveIdentity F).map.f = _
  rw [DependentExtension.extend_map]
  change extend ((negativeIdentity N).positiveFamily F)
    (mapBody ((motiveIdentity Θ).hom.app P) (body (𝟙 D) b)) = _
  erw [body_identity, TailSubstitution.extend_pull]
  rfl

theorem extend_composition (θ : D ⟶ E) (ρ : E ⟶ G)
    {A : G.Elements ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (F : PositiveFamily N P) (b : Body P) :
    extend (positiveFamily (θ ≫ ρ) F) (body (θ ≫ ρ) b) ≫
        ((motiveComposition θ ρ Θ).hom.app P).f =
      (extend (positiveFamily θ (positiveFamily ρ F)) (body θ (body ρ b))).precompose
        (CategoryOfElements.map (totalNatTrans (tailComposition θ ρ Θ).hom)) := by
  change extend (positiveFamily (θ ≫ ρ) F) (body (θ ≫ ρ) b) ≫
    (positiveComposition θ ρ F).map.f = _
  rw [DependentExtension.extend_map]
  change extend ((negativeComposition θ ρ N).positiveFamily
    (positiveFamily θ (positiveFamily ρ F)))
    (mapBody ((motiveComposition θ ρ Θ).hom.app P) (body (θ ≫ ρ) b)) = _
  erw [body_composition, TailSubstitution.extend_pull]
  rfl

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveIdentity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.positiveComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.positiveComposition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.body_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.body_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.body_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.body_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.extend_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.extend_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.extend_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.extend_composition
