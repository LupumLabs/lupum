import MinervaOrder.FutureEvidenceNegativeFamily
import MinervaOrder.FutureEvidenceBeckChevalley

/-!
# Positive dependent products over negative arguments

Transport restricts the actual argument before applying the result transport.
Only the upper comprehension square is inverted.
-/

namespace MinervaOrder.FutureEvidence.Refinement.NegativeFamily

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}
  (F : NegativeFamily N D)

theorem projection_isPullback {B : C ⥤ Type u} (f : B ⟶ FutureEvidence.diagram A) :
    IsPullback (totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map f) F.projection.map))
      (RestrictedEvidence.extensionMap f (negativeComprehension D))
      (RestrictedEvidence.extensionMap f Θ) (totalNatTrans F.projection.map) := by
  apply FunctorToTypesFuturePullback.of_pointwise
    (q := totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map f) F.projection.map))
    (τ := RestrictedEvidence.extensionMap f (negativeComprehension D))
    (θ := RestrictedEvidence.extensionMap f Θ) (p := totalNatTrans F.projection.map) rfl
  intro c
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨p, δ, v⟩ ⟨p', δ', v'⟩ ⟨h, k⟩
    change (⟨p, δ⟩ : (totalFunctor (RestrictedEvidence.reindex f Θ)).obj c) = ⟨p', δ'⟩ at h
    cases h
    have same : v = v' := eq_of_heq (Sigma.mk.inj (Sigma.mk.inj k).2.eq).2
    cases same
    rfl
  · rintro ⟨p, δ⟩ ⟨R, ε, v⟩ h
    change (⟨f.app c p, δ⟩ : (totalFunctor Θ).obj c) = ⟨R, ε⟩ at h
    cases h
    exact ⟨⟨p, δ, v⟩, rfl, rfl⟩

theorem upper_isPullback :
    IsPullback F.projection.onTail (largerTail (negativeComprehension D))
      (largerTail Θ) (totalNatTrans F.projection.map) :=
  F.projection_isPullback (upperProjection A)

theorem chainUpper_isPullback :
    IsPullback F.projection.onChain
      (lastTail (negativeComprehension D) ≫ largerTail (negativeComprehension D))
      (lastTail Θ ≫ largerTail Θ) (totalNatTrans F.projection.map) :=
  F.projection_isPullback (lastPair A ≫ upperProjection A)

variable {P : Algebra (totalFunctor (negativeComprehension D)).Elements}

noncomputable def productTransport (ρ : PositiveTransport (negativeComprehension D) F.tail P) :
    PositiveTransport Θ N ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P) :=
  (Algebra.beckChevalley (totalNatTrans F.projection.map) F.projection.onTail
    (smallerTail Θ N) (smallerTail (negativeComprehension D) F.tail)
    F.projection.smaller_square).app P ≫
      (Algebra.dependentProduct F.projection.onTail).map ρ ≫
        (Algebra.beckChevalleyIso F.upper_isPullback).inv.app P

theorem productTransport_family (ρ : PositiveTransport (negativeComprehension D) F.tail P)
    (x : (tailContext Θ).Elements)
    (b : ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P).A.obj
      ((CategoryOfElements.map (smallerTail Θ N)).obj x))
    {y : (tailContext (negativeComprehension D)).Elements}
    (f : x ⟶ (CategoryOfElements.map F.projection.onTail).obj y) :
    (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A
      ((CategoryOfElements.map (largerTail Θ)).obj x) ((F.productTransport ρ).f.app x b)).app
        (FunctorToTypesFuturePullback.mapArrow F.projection.larger_square f) =
      ρ.f.app y ((Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A
        ((CategoryOfElements.map (smallerTail Θ N)).obj x) b).app
          (FunctorToTypesFuturePullback.mapArrow F.projection.smaller_square f)) := by
  unfold productTransport
  change (Algebra.dependentFamilyEquiv _ _ _
    (((Algebra.beckChevalleyIso F.upper_isPullback).inv.app P).f.app x _)).app _ = _
  rw [Algebra.beckChevalleyIso_inv_family]
  change (Algebra.dependentFamilyEquiv F.projection.onTail _ x
    (((Algebra.valueDependentProduct F.projection.onTail).map ρ.f).app x _)).app f = _
  rw [Algebra.dependentFamilyEquiv_map]
  change ρ.f.app y ((Algebra.dependentFamilyEquiv F.projection.onTail _ x
    (((Algebra.beckChevalley _ _ _ _ F.projection.smaller_square).app P).f.app x b)).app f) = _
  rw [Algebra.beckChevalley_family]

theorem productTransport_evaluation (ρ : PositiveTransport (negativeComprehension D) F.tail P)
    (x : (tailContext (negativeComprehension D)).Elements)
    (b : ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P).A.obj
      ((CategoryOfElements.map (smallerTail Θ N)).obj
        ((CategoryOfElements.map F.projection.onTail).obj x))) :
    (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app
        ((CategoryOfElements.map (largerTail (negativeComprehension D))).obj x)
        ((F.productTransport ρ).f.app ((CategoryOfElements.map F.projection.onTail).obj x) b) =
      ρ.f.app x ((Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A _ b).app
        (FunctorToTypesFuturePullback.mapArrow F.projection.smaller_square (𝟙 _))) := by
  have law := F.productTransport_family ρ ((CategoryOfElements.map F.projection.onTail).obj x) b (𝟙 _)
  rw [Algebra.dependentFamilyEquiv_apply] at law
  change (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app _
    (((Algebra.valueDependentProduct (totalNatTrans F.projection.map)).obj P.A).map (𝟙 _) _) = _ at law
  simpa only [CategoryTheory.Functor.map_id, types_id_apply] using law

private theorem family_value_heq {X Y : (totalFunctor Θ).Elements}
    (source : X = Y) {x y : (totalFunctor (negativeComprehension D)).Elements}
    (target : x = y)
    {b : ((Algebra.valueDependentProduct (totalNatTrans F.projection.map)).obj P.A).obj X}
    {b' : ((Algebra.valueDependentProduct (totalNatTrans F.projection.map)).obj P.A).obj Y}
    (values : b ≍ b')
    (f : X ⟶ (CategoryOfElements.map (totalNatTrans F.projection.map)).obj x)
    (g : Y ⟶ (CategoryOfElements.map (totalNatTrans F.projection.map)).obj y)
    (arrows : f.val ≍ g.val) :
    (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A X b).app f ≍
      (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A Y b').app g := by
  subst Y
  subst y
  cases values
  have same : f = g := Subtype.ext (eq_of_heq arrows)
  subst g
  rfl

theorem productTransport_identity (G : PositiveFamily F.tail P)
    (x : (totalFunctor Θ).Elements)
    (v : ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P).A.obj
      ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x)) :
    (F.productTransport G.transport).f.app ((CategoryOfElements.map (diagonalTail Θ)).obj x) v ≍ v := by
  let product := (Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P
  have source : (CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x = x :=
    congrArg (fun k => (CategoryOfElements.map k).obj x) (diagonalTail_smaller Θ N)
  let v' : product.A.obj x := cast (congrArg product.A.obj source) v
  have values : v' ≍ v := cast_heq _ _
  have compared :
      (F.productTransport G.transport).f.app ((CategoryOfElements.map (diagonalTail Θ)).obj x) v = v' := by
    apply (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A x).injective
    apply FutureFamily.ext
    intro y f
    let y' := (CategoryOfElements.map (diagonalTail (negativeComprehension D))).obj y
    let g : (CategoryOfElements.map (diagonalTail Θ)).obj x ⟶
        (CategoryOfElements.map F.projection.onTail).obj y' :=
      (CategoryOfElements.map (diagonalTail Θ)).map f
    let a := (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A _ v).app
      (FunctorToTypesFuturePullback.mapArrow F.projection.smaller_square g)
    have selected := F.productTransport_family G.transport
      ((CategoryOfElements.map (diagonalTail Θ)).obj x) v g
    have unit := (PositiveTransport.identity_apply_iff G.transport).mp G.identity y a
    have target : (CategoryOfElements.map (smallerTail (negativeComprehension D) F.tail)).obj y' = y :=
      congrArg (fun k => (CategoryOfElements.map k).obj y)
        (diagonalTail_smaller (negativeComprehension D) F.tail)
    exact eq_of_heq ((heq_of_eq selected).trans (unit.trans
      (family_value_heq F source target values.symm _ f HEq.rfl)))
  exact (heq_of_eq compared).trans values

private theorem algebra_cast_heq {K : Type u} [Category.{u} K] {X Y : Algebra K}
    (same : X = Y) (x : K) (v : X.A.obj x) :
    (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst Y
  rfl

theorem productTransport_composition (G : PositiveFamily F.tail P)
    (x : (chainTailContext Θ).Elements)
    (v : ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P).A.obj
      ((CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x))
    (v' : ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P).A.obj
      ((CategoryOfElements.map (compositeTail Θ ≫ smallerTail Θ N)).obj x))
    (values : v ≍ v') :
    (F.productTransport G.transport).f.app ((CategoryOfElements.map (lastTail Θ)).obj x)
        ((F.productTransport G.transport).f.app ((CategoryOfElements.map (firstTail Θ N)).obj x) v) =
      (F.productTransport G.transport).f.app ((CategoryOfElements.map (compositeTail Θ)).obj x) v' := by
  apply Algebra.valuePullback_ext F.chainUpper_isPullback P.A x
  intro y f
  let first := FunctorToTypesFuturePullback.mapArrow F.projection.first_square f
  let last : (CategoryOfElements.map (lastTail Θ)).obj x ⟶
      (CategoryOfElements.map F.projection.onTail).obj
        ((CategoryOfElements.map (lastTail (negativeComprehension D))).obj y) :=
    (CategoryOfElements.map (lastTail Θ)).map f
  let composite : (CategoryOfElements.map (compositeTail Θ)).obj x ⟶
      (CategoryOfElements.map F.projection.onTail).obj
        ((CategoryOfElements.map (compositeTail (negativeComprehension D))).obj y) :=
    (CategoryOfElements.map (compositeTail Θ)).map f
  let a := (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A _ v).app
    (FunctorToTypesFuturePullback.mapArrow F.projection.smaller_square first)
  let a' := (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A _ v').app
    (FunctorToTypesFuturePullback.mapArrow F.projection.smaller_square composite)
  have inner := F.productTransport_family G.transport
    ((CategoryOfElements.map (firstTail Θ N)).obj x) v first
  have outer := F.productTransport_family G.transport
    ((CategoryOfElements.map (lastTail Θ)).obj x)
    ((F.productTransport G.transport).f.app ((CategoryOfElements.map (firstTail Θ N)).obj x) v) last
  have direct := F.productTransport_family G.transport
    ((CategoryOfElements.map (compositeTail Θ)).obj x) v' composite
  have law := (PositiveTransport.composition_apply_iff G.transport).mp G.composition y a
  have source : (CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x =
      (CategoryOfElements.map (compositeTail Θ ≫ smallerTail Θ N)).obj x :=
    congrArg (fun k => (CategoryOfElements.map k).obj x) (chainTail_lower Θ N)
  have target : (CategoryOfElements.map
      (firstTail (negativeComprehension D) F.tail ≫ smallerTail (negativeComprehension D) F.tail)).obj y =
      (CategoryOfElements.map
        (compositeTail (negativeComprehension D) ≫ smallerTail (negativeComprehension D) F.tail)).obj y :=
    congrArg (fun k => (CategoryOfElements.map k).obj y)
      (chainTail_lower (negativeComprehension D) F.tail)
  have moved : (eqToHom (congrArg (fun k => (Algebra.reindex k).obj P)
      (chainTail_lower (negativeComprehension D) F.tail))).f.app y a = a' := by
    apply eq_of_heq
    exact (algebra_cast_heq (congrArg (fun k => (Algebra.reindex k).obj P)
      (chainTail_lower (negativeComprehension D) F.tail)) y a).trans
        (family_value_heq F source target values _ _ HEq.rfl)
  exact outer.trans ((congrArg (G.transport.f.app
    ((CategoryOfElements.map (lastTail (negativeComprehension D))).obj y)) inner).trans
      (law.trans ((congrArg (G.transport.f.app
        ((CategoryOfElements.map (compositeTail (negativeComprehension D))).obj y)) moved).trans direct.symm)))

noncomputable def positiveProduct (G : PositiveFamily F.tail P) :
    PositiveFamily N ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P) where
  transport := F.productTransport G.transport
  identity := (PositiveTransport.identity_apply_iff _).mpr (F.productTransport_identity G)
  composition := by
    apply (PositiveTransport.composition_apply_iff _).mpr
    intro x v
    exact F.productTransport_composition G x v _
      (algebra_cast_heq (congrArg (fun k => (Algebra.reindex k).obj
        ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P))
        (chainTail_lower Θ N)) x v).symm

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst Y
  rfl

noncomputable def positiveEvaluation (G : PositiveFamily F.tail P) :
    PositiveMap (F.projection.positiveFamily (F.positiveProduct G)) G where
  map := (Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).counit.app P
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    let product := (Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P
    let moved := (eqToHom (congrArg (fun f => RestrictedEvidence.reindex f product.A)
      F.projection.smaller_square.symm)).app x v
    have values : moved ≍ v := family_cast_heq _ x v
    have source : (CategoryOfElements.map
        (F.projection.onTail ≫ smallerTail Θ N)).obj x =
        (CategoryOfElements.map
          (smallerTail (negativeComprehension D) F.tail ≫ totalNatTrans F.projection.map)).obj x :=
      congrArg (fun k => (CategoryOfElements.map k).obj x) F.projection.smaller_square
    have evaluated := family_value_heq F source rfl values
      (FunctorToTypesFuturePullback.mapArrow F.projection.smaller_square (𝟙 _)) (𝟙 _) HEq.rfl
    rw [Algebra.dependentFamilyEquiv_apply] at evaluated
    change _ ≍ (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app
      ((CategoryOfElements.map (smallerTail (negativeComprehension D) F.tail)).obj x)
      (((Algebra.valueDependentProduct (totalNatTrans F.projection.map)).obj P.A).map (𝟙 _) v) at evaluated
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at evaluated
    change G.transport.f.app x
        ((Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app _ v) =
      (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app _
        ((F.projection.positiveTransport (F.productTransport G.transport)).f.app x v)
    rw [NegativeMap.positiveTransport_apply, productTransport_evaluation]
    exact congrArg (G.transport.f.app x) (eq_of_heq evaluated).symm

noncomputable def positiveProductMap
    {Q : Algebra (totalFunctor (negativeComprehension D)).Elements}
    {G : PositiveFamily F.tail P} {H : PositiveFamily F.tail Q} (h : PositiveMap G H) :
    PositiveMap (F.positiveProduct G) (F.positiveProduct H) where
  map := (Algebra.dependentProduct (totalNatTrans F.projection.map)).map h.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    change (F.productTransport H.transport).f.app x
        (((Algebra.valueDependentProduct (totalNatTrans F.projection.map)).map h.map.f).app
          ((CategoryOfElements.map (smallerTail Θ N)).obj x) v) =
      ((Algebra.valueDependentProduct (totalNatTrans F.projection.map)).map h.map.f).app
        ((CategoryOfElements.map (largerTail Θ)).obj x) ((F.productTransport G.transport).f.app x v)
    apply Algebra.valuePullback_ext F.upper_isPullback Q.A x
    intro y f
    rw [productTransport_family, Algebra.dependentFamilyEquiv_map, Algebra.dependentFamilyEquiv_map]
    change H.transport.f.app y (h.map.f.app _
      ((Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A _ v).app _)) =
      h.map.f.app _ ((Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A _
        ((F.productTransport G.transport).f.app x v)).app _)
    rw [productTransport_family]
    exact h.preserves_apply y _

theorem positiveProductMap_id (G : PositiveFamily F.tail P) :
    F.positiveProductMap (PositiveMap.id G) = PositiveMap.id (F.positiveProduct G) := by
  unfold positiveProductMap PositiveMap.id
  congr 1
  exact (Algebra.dependentProduct (totalNatTrans F.projection.map)).map_id P

theorem positiveProductMap_comp
    {Q T : Algebra (totalFunctor (negativeComprehension D)).Elements}
    {G : PositiveFamily F.tail P} {H : PositiveFamily F.tail Q} {I : PositiveFamily F.tail T}
    (h : PositiveMap G H) (k : PositiveMap H I) :
    F.positiveProductMap (h.comp k) = (F.positiveProductMap h).comp (F.positiveProductMap k) := by
  unfold positiveProductMap PositiveMap.comp
  congr 1
  exact (Algebra.dependentProduct (totalNatTrans F.projection.map)).map_comp h.map k.map

end MinervaOrder.FutureEvidence.Refinement.NegativeFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.projection_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.projection_isPullback

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.upper_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.upper_isPullback

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.chainUpper_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.chainUpper_isPullback

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_family

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_identity

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.productTransport_composition

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProduct

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveEvaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveEvaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProductMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProductMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProductMap_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProductMap_id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProductMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveProductMap_comp
