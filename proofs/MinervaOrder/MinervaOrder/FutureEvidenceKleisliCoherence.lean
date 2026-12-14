import MinervaOrder.FutureEvidenceDependentExtensionMaps
import MinervaOrder.FutureEvidenceNestedExtension
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# Identity and composition for Kleisli-direction pullbacks

A kernel sends values to complete future profiles. Its free extension is the
ordinary native map. Two kernels compose through that extension. The composite
kernel pulls back a signed dictionary in one step. The two kernels pull it back
in two steps. The two results agree modulo the canonical comparison of the
reindexing. Each statement carries that comparison. No statement identifies the
indices by fiat.
-/

namespace MinervaOrder.FutureEvidence.KleisliRefinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A B D : C ⥤ Type u}

/-- The composite kernel extends the second kernel and then applies the first. -/
noncomputable def composeKernel (g : A ⟶ FutureEvidence.diagram B)
    (h : B ⟶ FutureEvidence.diagram D) : A ⟶ FutureEvidence.diagram D :=
  g ≫ Safety.kleisli h

/-- The unit kernel extends to the identity native map. -/
theorem kleisli_unit (A : C ⥤ Type u) :
    Safety.kleisli (unit A) = 𝟙 (FutureEvidence.diagram A) := by
  have same : (Algebra.homEquiv A (monad.free.obj A)).symm (unit A) = 𝟙 (monad.free.obj A) := by
    apply (Algebra.homEquiv A (monad.free.obj A)).symm_apply_eq.mpr
    rfl
  exact congrArg (fun k => Monad.Algebra.Hom.f k) same

variable (g : A ⟶ FutureEvidence.diagram B) (h : B ⟶ FutureEvidence.diagram D)

/-- Free extension carries composite kernels to composite native maps. -/
theorem kleisli_composition :
    Safety.kleisli (composeKernel g h) = Safety.kleisli g ≫ Safety.kleisli h := by
  have same : (Algebra.homEquiv A (monad.free.obj D)).symm (composeKernel g h) =
      (Algebra.homEquiv A (monad.free.obj B)).symm g ≫
        (Algebra.homEquiv B (monad.free.obj D)).symm h := by
    apply (Algebra.homEquiv A (monad.free.obj D)).symm_apply_eq.mpr
    rw [Algebra.homEquiv_apply]
    change composeKernel g h = unit A ≫ Safety.kleisli g ≫ Safety.kleisli h
    rw [← Category.assoc, unit_kleisli]
    rfl
  exact congrArg (fun k => Monad.Algebra.Hom.f k) same

/-- The unit kernel keeps every refinement pair. -/
theorem pairs_unit (A : C ⥤ Type u) : pairs (unit A) = 𝟙 (Refinement.diagram A) := by
  ext c p
  apply Refinement.ext
  · exact congrArg (fun α => α.app c p.lower) (kleisli_unit A)
  · exact congrArg (fun α => α.app c p.upper) (kleisli_unit A)

/-- Refinement pairs of a composite kernel factor through both kernels. -/
theorem pairs_composition : pairs (composeKernel g h) = pairs g ≫ pairs h := by
  ext c p
  apply Refinement.ext
  · exact congrArg (fun α => α.app c p.lower) (kleisli_composition g h)
  · exact congrArg (fun α => α.app c p.upper) (kleisli_composition g h)

/-- The unit kernel keeps every refinement chain. -/
theorem triples_unit (A : C ⥤ Type u) : triples (unit A) = 𝟙 (chains A) := by
  ext c p
  apply Chain.ext
  · exact congrArg (fun α => α.app c p.first) (kleisli_unit A)
  · exact congrArg (fun α => α.app c p.middle) (kleisli_unit A)
  · exact congrArg (fun α => α.app c p.last) (kleisli_unit A)

/-- Refinement chains of a composite kernel factor through both kernels. -/
theorem triples_composition : triples (composeKernel g h) = triples g ≫ triples h := by
  ext c p
  apply Chain.ext
  · exact congrArg (fun α => α.app c p.first) (kleisli_composition g h)
  · exact congrArg (fun α => α.app c p.middle) (kleisli_composition g h)
  · exact congrArg (fun α => α.app c p.last) (kleisli_composition g h)

/-- The element functor of the unit pair map is the identity. -/
theorem pairs_map_unit (A : C ⥤ Type u) :
    CategoryOfElements.map (pairs (unit A)) = 𝟭 (Refinement.diagram A).Elements :=
  congrArg CategoryOfElements.map (pairs_unit A)

/-- The element functor of a composite pair map is the composite. -/
theorem pairs_map_composition :
    CategoryOfElements.map (pairs (composeKernel g h)) =
      CategoryOfElements.map (pairs g) ⋙ CategoryOfElements.map (pairs h) :=
  congrArg CategoryOfElements.map (pairs_composition g h)

/-- Comparison of the one-step pullback with the two-step pullback of a dictionary. -/
noncomputable def tailComposition (Θ : (FutureEvidence.diagram D).Elements ⥤ Type u) :
    reindex (Safety.kleisli (composeKernel g h)) Θ ≅
      reindex (Safety.kleisli g) (reindex (Safety.kleisli h) Θ) :=
  eqToIso (congrArg (fun f => reindex f Θ) (kleisli_composition g h))

/-- Comparison of the unit pullback of a dictionary with the dictionary. -/
noncomputable def tailIdentity (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    reindex (Safety.kleisli (unit A)) Θ ≅ Θ :=
  eqToIso (congrArg (fun f => reindex f Θ) (kleisli_unit A))

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem carrier_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (k : X ⟶ Y) (same : X = Y) (carrier : k = eqToHom same) (x : K) (v : X.obj x) :
    k.app x v ≍ v := by
  rw [carrier]
  exact family_cast_heq same x v

private theorem transformation_value_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (α : X ⟶ Y) {x y : K} (same : x = y) {v : X.obj x} {w : X.obj y}
    (value : v ≍ w) : α.app x v ≍ α.app y w := by
  subst same
  cases value
  rfl

private theorem section_value_heq {K : Type u} [Category.{u} K] {X : K ⥤ Type u}
    (s : Section X) {x y : K} (same : x = y) : s.app x PUnit.unit ≍ s.app y PUnit.unit := by
  subst same
  rfl

/-- The unit pullback of a negative tail is the tail itself, up to the comparison. -/
noncomputable def negativeIdentity {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) : NegativeMap (negativeTail (unit A) N) N where
  map := (tailIdentity Θ).hom
  preserves := by
    ext x δ
    apply eq_of_heq
    exact (transformation_value_heq N.restriction
      (congrArg (fun K => K.obj x) (pairs_map_unit A)).symm
      (family_cast_heq (congrArg (fun f => reindex f Θ) (kleisli_unit A)) _ δ)).trans
        (family_cast_heq (congrArg (fun f => reindex f Θ) (kleisli_unit A))
          ((CategoryOfElements.map (lowerProjection A)).obj x)
          (N.restriction.app ((CategoryOfElements.map (pairs (unit A))).obj x) δ)).symm

variable {Θ : (FutureEvidence.diagram D).Elements ⥤ Type u}

/-- The composite pullback of a negative tail is the iterated pullback, up to the comparison. -/
noncomputable def negativeComposition (N : NegativeTail Θ) :
    NegativeMap (negativeTail (composeKernel g h) N)
      (negativeTail g (negativeTail h N)) where
  map := (tailComposition g h Θ).hom
  preserves := by
    ext x δ
    apply eq_of_heq
    exact (transformation_value_heq N.restriction
      (congrArg (fun K => K.obj x) (pairs_map_composition g h)).symm
      (family_cast_heq (congrArg (fun f => reindex f Θ) (kleisli_composition g h)) _ δ)).trans
        (family_cast_heq (congrArg (fun f => reindex f Θ) (kleisli_composition g h))
          ((CategoryOfElements.map (lowerProjection A)).obj x)
          (N.restriction.app ((CategoryOfElements.map (pairs (composeKernel g h))).obj x) δ)).symm

/-- Unit comprehension lift is the total action of the dictionary comparison. -/
theorem lift_identity (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    lift (unit A) Θ = totalNatTrans (tailIdentity Θ).hom := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (congrArg (fun α => α.app c x.1) (kleisli_unit A)) ?_
  exact (family_cast_heq (congrArg (fun f => reindex f Θ) (kleisli_unit A)) ⟨c, x.1⟩ x.2).symm

/-- Composite comprehension lift factors through both kernel lifts. -/
theorem lift_composition (Θ : (FutureEvidence.diagram D).Elements ⥤ Type u) :
    lift (composeKernel g h) Θ = totalNatTrans (tailComposition g h Θ).hom ≫
      lift g (reindex (Safety.kleisli h) Θ) ≫ lift h Θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (congrArg (fun α => α.app c x.1) (kleisli_composition g h)) ?_
  exact (family_cast_heq
    (congrArg (fun f => reindex f Θ) (kleisli_composition g h)) ⟨c, x.1⟩ x.2).symm

/-- Unit comprehension lift on tails is the tail action of the dictionary comparison. -/
theorem liftPair_identity {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) : liftPair (unit A) Θ = (negativeIdentity N).onTail := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (congrArg (fun α => α.app c x.1) (pairs_unit A)) ?_
  exact (family_cast_heq
    (congrArg (fun f => reindex f Θ) (kleisli_unit A)) ⟨c, x.1.upper⟩ x.2).symm

/-- Composite comprehension lift on tails factors through both kernel lifts. -/
theorem liftPair_composition (N : NegativeTail Θ) :
    liftPair (composeKernel g h) Θ = (negativeComposition g h N).onTail ≫
      liftPair g (reindex (Safety.kleisli h) Θ) ≫ liftPair h Θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  refine Sigma.ext (congrArg (fun α => α.app c x.1) (pairs_composition g h)) ?_
  exact (family_cast_heq
    (congrArg (fun f => reindex f Θ) (kleisli_composition g h)) ⟨c, x.1.upper⟩ x.2).symm

private noncomputable def reindexTriple {Dd Ee Ff Gg : C ⥤ Type u} (tn : Gg ⟶ Dd) (θ : Dd ⟶ Ee)
    (ρ : Ee ⟶ Ff) {k : Gg ⟶ Ff} (same : k = tn ≫ θ ≫ ρ) :
    Algebra.reindex k ≅ Algebra.reindex ρ ⋙ Algebra.reindex θ ⋙ Algebra.reindex tn :=
  eqToIso (congrArg (fun f => Algebra.reindex f) same) ≪≫
    Algebra.reindexComposition tn (θ ≫ ρ) ≪≫
      Functor.isoWhiskerRight (Algebra.reindexComposition θ ρ) (Algebra.reindex tn)

private theorem reindexTriple_hom {Dd Ee Ff Gg : C ⥤ Type u} (tn : Gg ⟶ Dd) (θ : Dd ⟶ Ee)
    (ρ : Ee ⟶ Ff) {k : Gg ⟶ Ff} (same : k = tn ≫ θ ≫ ρ) (P : Algebra Ff.Elements) :
    ((reindexTriple tn θ ρ same).hom.app P).f =
      eqToHom (congrArg (fun f => reindex f P.A) same) := by
  subst same
  rfl

private theorem reindexCast_hom {Dd Ee : C ⥤ Type u} {θ ρ : Dd ⟶ Ee} (same : θ = ρ)
    (P : Algebra Ee.Elements) :
    ((eqToIso (congrArg (fun f => Algebra.reindex f) same)).hom.app P).f =
      eqToHom (congrArg (fun f => reindex f P.A) same) := by
  subst same
  rfl

/-- Comparison of motives for the unit kernel. -/
noncomputable def motiveIdentity (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    Algebra.reindex (lift (unit A) Θ) ≅
      Algebra.reindex (totalNatTrans (tailIdentity Θ).hom) :=
  eqToIso (congrArg (fun f => Algebra.reindex f) (lift_identity Θ))

/-- Comparison of motives for a composite kernel. -/
noncomputable def motiveComposition (Θ : (FutureEvidence.diagram D).Elements ⥤ Type u) :
    Algebra.reindex (lift (composeKernel g h) Θ) ≅
      Algebra.reindex (lift h Θ) ⋙ Algebra.reindex (lift g (reindex (Safety.kleisli h) Θ)) ⋙
        Algebra.reindex (totalNatTrans (tailComposition g h Θ).hom) :=
  reindexTriple (totalNatTrans (tailComposition g h Θ).hom)
    (lift g (reindex (Safety.kleisli h) Θ)) (lift h Θ) (lift_composition g h Θ)

/-- The unit motive comparison carries the comprehension cast. -/
theorem motiveIdentity_hom (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)
    (P : Algebra (totalFunctor Θ).Elements) :
    ((motiveIdentity Θ).hom.app P).f =
      eqToHom (congrArg (fun f => reindex f P.A) (lift_identity Θ)) :=
  reindexCast_hom (lift_identity Θ) P

/-- The composite motive comparison carries the comprehension cast. -/
theorem motiveComposition_hom (Θ : (FutureEvidence.diagram D).Elements ⥤ Type u)
    (P : Algebra (totalFunctor Θ).Elements) :
    ((motiveComposition g h Θ).hom.app P).f =
      eqToHom (congrArg (fun f => reindex f P.A) (lift_composition g h Θ)) :=
  reindexTriple_hom (totalNatTrans (tailComposition g h Θ).hom)
    (lift g (reindex (Safety.kleisli h) Θ)) (lift h Θ) (lift_composition g h Θ) P

private theorem tail_transport_heq {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω Ψ : (FutureEvidence.diagram T).Elements ⥤ Type u}
    {M : NegativeTail Ω} {L : NegativeTail Ψ} (k : NegativeMap M L)
    {P : Algebra (totalFunctor Ψ).Elements} (α : PositiveTransport Ψ L P)
    (x : (tailContext Ω).Elements) (y : (tailContext Ψ).Elements)
    (same : (CategoryOfElements.map k.onTail).obj x = y)
    (v : P.A.obj ((CategoryOfElements.map
      (smallerTail Ω M ≫ totalNatTrans k.map)).obj x))
    (w : P.A.obj ((CategoryOfElements.map (smallerTail Ψ L)).obj y)) (values : v ≍ w) :
    (k.positiveTransport α).f.app x v ≍ α.f.app y w := by
  rw [NegativeMap.positiveTransport_apply]
  exact transformation_value_heq α.f same ((family_cast_heq
    (congrArg (fun f => reindex f P.A) k.smaller_square.symm) x v).trans values)

private def positiveMapOfHom {K : Type u} [Category.{u} K] {T : K ⥤ Type u}
    {Ω : (FutureEvidence.diagram T).Elements ⥤ Type u} {M : NegativeTail Ω}
    {P Q : Algebra (totalFunctor Ω).Elements} {F : PositiveFamily M P} {G : PositiveFamily M Q}
    (k : P ⟶ Q)
    (preserves : ∀ (x : (tailContext Ω).Elements)
      (v : P.A.obj ((CategoryOfElements.map (smallerTail Ω M)).obj x)),
      G.transport.f.app x (k.f.app ((CategoryOfElements.map (smallerTail Ω M)).obj x) v) =
        k.f.app ((CategoryOfElements.map (largerTail Ω)).obj x) (F.transport.f.app x v)) :
    PositiveMap F G where
  map := k
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact preserves x v

private theorem identity_preserves {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (α : PositiveTransport Θ N P)
    (k : reindex (lift (unit A) Θ) P.A ⟶
      reindex (totalNatTrans (tailIdentity Θ).hom) P.A)
    (carrier : k = eqToHom (congrArg (fun f => reindex f P.A) (lift_identity Θ)))
    (x : (tailContext (reindex (Safety.kleisli (unit A)) Θ)).Elements)
    (v : (reindex (lift (unit A) Θ) P.A).obj
      ((CategoryOfElements.map (smallerTail _ (negativeTail (unit A) N))).obj x)) :
    ((negativeIdentity N).positiveTransport α).f.app x
        (k.app ((CategoryOfElements.map (smallerTail _ (negativeTail (unit A) N))).obj x) v) =
      k.app ((CategoryOfElements.map (largerTail _)).obj x)
        ((positiveTransport (unit A) α).f.app x v) := by
  let z := (CategoryOfElements.map (smallerTail _ (negativeTail (unit A) N))).obj x
  let z' := (CategoryOfElements.map (largerTail (reindex (Safety.kleisli (unit A)) Θ))).obj x
  let q := (CategoryOfElements.map (liftPair (unit A) Θ)).obj x
  have input := carrier_cast_heq k
    (congrArg (fun f => reindex f P.A) (lift_identity Θ)) carrier z v
  have left := tail_transport_heq (negativeIdentity N) α x q
    (congrArg (fun f => (CategoryOfElements.map f).obj x) (liftPair_identity N)).symm
    (k.app z v) v input
  have right : k.app z' ((positiveTransport (unit A) α).f.app x v) ≍ α.f.app q v :=
    carrier_cast_heq k (congrArg (fun f => reindex f P.A) (lift_identity Θ)) carrier z'
      ((positiveTransport (unit A) α).f.app x v)
  exact eq_of_heq (left.trans right.symm)

/-- The unit kernel keeps the positive family, up to the motive comparison. -/
noncomputable def positiveIdentity {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveMap (positiveFamily (unit A) F) ((negativeIdentity N).positiveFamily F) :=
  positiveMapOfHom ((motiveIdentity Θ).hom.app P)
    (identity_preserves F.transport ((motiveIdentity Θ).hom.app P).f (motiveIdentity_hom Θ P))

/- The free extension of a kernel is opaque from here on. Unfolding it makes the
remaining unification searches intractable. -/
attribute [local irreducible] Safety.kleisli composeKernel

set_option maxHeartbeats 1000000 in
private theorem iterated_transport_apply {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (α : PositiveTransport Θ N P)
    (x : (tailContext (reindex (Safety.kleisli g)
      (reindex (Safety.kleisli h) Θ))).Elements)
    (v : P.A.obj ((CategoryOfElements.map (liftPair g (reindex (Safety.kleisli h) Θ)) ⋙
      CategoryOfElements.map (liftPair h Θ) ⋙
      CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (positiveTransport g (positiveTransport h α)).f.app x v =
      α.f.app ((CategoryOfElements.map (liftPair h Θ)).obj
        ((CategoryOfElements.map (liftPair g (reindex (Safety.kleisli h) Θ))).obj x)) v := by
  rw [positiveTransport_apply, positiveTransport_apply]

set_option maxHeartbeats 1000000 in
private theorem composition_transport_heq {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (α : PositiveTransport Θ N P)
    (x : (tailContext (reindex (Safety.kleisli (composeKernel g h)) Θ)).Elements)
    (v : ((Algebra.reindex (lift g (reindex (Safety.kleisli h) Θ))).obj
      ((Algebra.reindex (lift h Θ)).obj P)).A.obj
      ((CategoryOfElements.map (smallerTail _ (negativeTail (composeKernel g h) N) ≫
        totalNatTrans (tailComposition g h Θ).hom)).obj x))
    (w : P.A.obj ((CategoryOfElements.map (liftPair (composeKernel g h) Θ) ⋙
      CategoryOfElements.map (smallerTail Θ N)).obj x)) (values : v ≍ w) :
    ((negativeComposition g h N).positiveTransport
        (positiveTransport g (positiveTransport h α))).f.app x v ≍
      α.f.app ((CategoryOfElements.map (liftPair (composeKernel g h) Θ)).obj x) w := by
  let p := (CategoryOfElements.map (negativeComposition g h N).onTail).obj x
  let q := (CategoryOfElements.map (liftPair (composeKernel g h) Θ)).obj x
  let p' := (CategoryOfElements.map (liftPair h Θ)).obj
    ((CategoryOfElements.map (liftPair g (reindex (Safety.kleisli h) Θ))).obj p)
  let v' := (eqToHom (congrArg
    (fun f => reindex f ((Algebra.reindex (lift g (reindex (Safety.kleisli h) Θ))).obj
      ((Algebra.reindex (lift h Θ)).obj P)).A)
    (negativeComposition g h N).smaller_square.symm)).app x v
  have cast_input : v' ≍ v := family_cast_heq
    (congrArg (fun f => reindex f ((Algebra.reindex (lift g (reindex (Safety.kleisli h) Θ))).obj
      ((Algebra.reindex (lift h Θ)).obj P)).A)
      (negativeComposition g h N).smaller_square.symm) x v
  have left := tail_transport_heq (negativeComposition g h N)
    (positiveTransport g (positiveTransport h α)) x p rfl v v' cast_input.symm
  have same : p' = q :=
    (congrArg (fun f => (CategoryOfElements.map f).obj x) (liftPair_composition g h N)).symm
  have moved : α.f.app p' v' ≍ α.f.app q w :=
    transformation_value_heq α.f same (cast_input.trans values)
  have iterated := heq_of_eq (iterated_transport_apply g h α p v')
  exact left.trans (iterated.trans moved)

set_option maxHeartbeats 1000000 in
private theorem composition_preserves {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (α : PositiveTransport Θ N P)
    (k : reindex (lift (composeKernel g h) Θ) P.A ⟶
      reindex (totalNatTrans (tailComposition g h Θ).hom)
        (reindex (lift g (reindex (Safety.kleisli h) Θ)) (reindex (lift h Θ) P.A)))
    (carrier : k = eqToHom (congrArg (fun f => reindex f P.A) (lift_composition g h Θ)))
    (x : (tailContext (reindex (Safety.kleisli (composeKernel g h)) Θ)).Elements)
    (v : (reindex (lift (composeKernel g h) Θ) P.A).obj
      ((CategoryOfElements.map
        (smallerTail _ (negativeTail (composeKernel g h) N))).obj x)) :
    ((negativeComposition g h N).positiveTransport
      (positiveTransport g (positiveTransport h α))).f.app x
        (k.app ((CategoryOfElements.map
          (smallerTail _ (negativeTail (composeKernel g h) N))).obj x) v) =
      k.app ((CategoryOfElements.map (largerTail _)).obj x)
        ((positiveTransport (composeKernel g h) α).f.app x v) := by
  let z := (CategoryOfElements.map (smallerTail _ (negativeTail (composeKernel g h) N))).obj x
  let z' := (CategoryOfElements.map
    (largerTail (reindex (Safety.kleisli (composeKernel g h)) Θ))).obj x
  let q := (CategoryOfElements.map (liftPair (composeKernel g h) Θ)).obj x
  have input := carrier_cast_heq k
    (congrArg (fun f => reindex f P.A) (lift_composition g h Θ)) carrier z v
  have left := composition_transport_heq g h α x (k.app z v) v input
  have right : k.app z' ((positiveTransport (composeKernel g h) α).f.app x v) ≍ α.f.app q v :=
    carrier_cast_heq k (congrArg (fun f => reindex f P.A) (lift_composition g h Θ)) carrier z'
      ((positiveTransport (composeKernel g h) α).f.app x v)
  exact eq_of_heq (left.trans right.symm)

set_option maxHeartbeats 1000000 in
/-- The composite kernel pulls back the positive family in one step or two. -/
noncomputable def positiveComposition {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveMap (positiveFamily (composeKernel g h) F)
      ((negativeComposition g h N).positiveFamily
        (positiveFamily g (positiveFamily h F))) :=
  positiveMapOfHom ((motiveComposition g h Θ).hom.app P)
    (composition_preserves g h F.transport ((motiveComposition g h Θ).hom.app P).f
      (motiveComposition_hom g h Θ P))

/-- The composite singleton context agrees with the iterated singleton context. -/
theorem singleton_square (N : NegativeTail Θ) :
    unitLift (reindex (Safety.kleisli (composeKernel g h)) Θ) ≫ lift (composeKernel g h) Θ =
      TailSubstitution.onSingleton (negativeComposition g h N) ≫
        unitLift (reindex (Safety.kleisli g) (reindex (Safety.kleisli h) Θ)) ≫
          lift g (reindex (Safety.kleisli h) Θ) ≫ lift h Θ := by
  rw [← Category.assoc (TailSubstitution.onSingleton (negativeComposition g h N)),
    TailSubstitution.singleton_lift, Category.assoc, lift_composition]
  rfl

/-- The unit singleton comparison is the singleton action of the tail comparison. -/
theorem singletonComparison_identity {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) :
    (singletonComparison (unit A) Θ).hom =
      TailSubstitution.onSingleton (negativeIdentity N) := by
  apply (Algebra.comprehension_isPullback (unit A) Θ).hom_ext
  · exact (singletonComparison_projection (unit A) Θ).trans
      (TailSubstitution.singleton_projection (negativeIdentity N)).symm
  · refine (singletonComparison_lift (unit A) Θ).trans ?_
    rw [lift_identity]
    exact (TailSubstitution.singleton_lift (negativeIdentity N)).symm

/-- The unit singleton square identifies both routes into the dictionary context. -/
theorem singleton_identity_square {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) :
    unitLift (reindex (Safety.kleisli (unit A)) Θ) ≫ lift (unit A) Θ =
      TailSubstitution.onSingleton (negativeIdentity N) ≫ unitLift Θ := by
  rw [TailSubstitution.singleton_lift, lift_identity]
  rfl

/-- Pure-kernel reduction: the unit body is the restricted section, modulo the comparison. -/
theorem body_identity {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements} (t : Section P.A) :
    mapBody ((motiveIdentity Θ).hom.app P) (NestedExtension.body (unit A) t) =
      TailSubstitution.body (negativeIdentity N)
        (t.precompose (CategoryOfElements.map (unitLift Θ))) := by
  ext x s
  cases s
  apply eq_of_heq
  refine (carrier_cast_heq ((motiveIdentity Θ).hom.app P).f
    (congrArg (fun f => reindex f P.A) (lift_identity Θ)) (motiveIdentity_hom Θ P) _ _).trans ?_
  exact section_value_heq t
    (congrArg (fun f => (CategoryOfElements.map f).obj x) (singleton_identity_square N))

set_option maxHeartbeats 1000000 in
/-- Unit extension law: the unit body extends to the pulled section. -/
theorem extend_identity {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (F : PositiveFamily N P) (t : Section P.A) :
    extend (positiveFamily (unit A) F) (NestedExtension.body (unit A) t) ≫
        ((motiveIdentity Θ).hom.app P).f =
      (extend F (t.precompose (CategoryOfElements.map (unitLift Θ)))).precompose
        (CategoryOfElements.map (totalNatTrans (tailIdentity Θ).hom)) := by
  change extend (positiveFamily (unit A) F) (NestedExtension.body (unit A) t) ≫
    (positiveIdentity F).map.f = _
  rw [DependentExtension.extend_map]
  change extend ((negativeIdentity N).positiveFamily F)
    (mapBody ((motiveIdentity Θ).hom.app P) (NestedExtension.body (unit A) t)) = _
  erw [body_identity, TailSubstitution.extend_pull]
  rfl

set_option maxHeartbeats 1000000 in
/-- Composable-kernel body substitution: the one-step body is the two-step body. -/
theorem body_composition {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (F : PositiveFamily N P) (b : Body P) :
    mapBody ((motiveComposition g h Θ).hom.app P)
        (NestedExtension.body (composeKernel g h) (extend F b)) =
      TailSubstitution.body (negativeComposition g h N)
        (NestedExtension.body g
          (extend (positiveFamily h F) (NestedExtension.body h (extend F b)))) := by
  rw [NestedExtension.composition h F b]
  ext x s
  cases s
  apply eq_of_heq
  refine (carrier_cast_heq ((motiveComposition g h Θ).hom.app P).f
    (congrArg (fun f => reindex f P.A) (lift_composition g h Θ))
      (motiveComposition_hom g h Θ P) _ _).trans ?_
  exact section_value_heq (extend F b)
    (congrArg (fun f => (CategoryOfElements.map f).obj x) (singleton_square g h N))

set_option maxHeartbeats 1000000 in
/-- Signed associativity: extension of the composite body is the iterated extension. -/
theorem extend_composition {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}
    (F : PositiveFamily N P) (b : Body P) :
    extend (positiveFamily (composeKernel g h) F)
        (NestedExtension.body (composeKernel g h) (extend F b)) ≫
        ((motiveComposition g h Θ).hom.app P).f =
      (extend (positiveFamily g (positiveFamily h F))
        (NestedExtension.body g (extend (positiveFamily h F)
          (NestedExtension.body h (extend F b))))).precompose
            (CategoryOfElements.map (totalNatTrans (tailComposition g h Θ).hom)) := by
  change extend (positiveFamily (composeKernel g h) F)
    (NestedExtension.body (composeKernel g h) (extend F b)) ≫
      (positiveComposition g h F).map.f = _
  rw [DependentExtension.extend_map]
  change extend ((negativeComposition g h N).positiveFamily
    (positiveFamily g (positiveFamily h F)))
    (mapBody ((motiveComposition g h Θ).hom.app P)
      (NestedExtension.body (composeKernel g h) (extend F b))) = _
  erw [body_composition, TailSubstitution.extend_pull]
  rfl

end MinervaOrder.FutureEvidence.KleisliRefinement

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.composeKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.composeKernel

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.kleisli_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.kleisli_unit

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.kleisli_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.kleisli_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_unit

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.triples_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.triples_unit

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.triples_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.triples_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_map_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_map_unit

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_map_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_map_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.tailComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.tailComposition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.tailIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.tailIdentity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.negativeIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.negativeIdentity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.negativeComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.negativeComposition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.lift_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.lift_identity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.lift_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.lift_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_identity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.motiveIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.motiveIdentity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.motiveComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.motiveComposition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.motiveIdentity_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.motiveIdentity_hom

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.motiveComposition_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.motiveComposition_hom

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveIdentity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.positiveComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.positiveComposition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.singleton_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.singleton_square

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison_identity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.singleton_identity_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.singleton_identity_square

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.body_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.body_identity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.body_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.body_composition

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.extend_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.extend_identity

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.extend_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.extend_composition
