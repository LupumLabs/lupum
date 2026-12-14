import MinervaOrder.FutureEvidencePositiveProduct

/-!
# Admitted dependent abstraction

The body preserves refinement in the extended negative context. Currying
retains its full algebra map and evaluates at every reachable actual argument.
-/

namespace MinervaOrder.FutureEvidence.Refinement.NegativeFamily

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}
  (F : NegativeFamily N D)
  {Y : Algebra (totalFunctor Θ).Elements}
  {P : Algebra (totalFunctor (negativeComprehension D)).Elements}

private theorem curry_evaluation
    (b : (Algebra.reindex (totalNatTrans F.projection.map)).obj Y ⟶ P)
    (x : (totalFunctor (negativeComprehension D)).Elements)
    (v : Y.A.obj ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x)) :
    (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app x
      (((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P b).f.app
        ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x) v) = b.f.app x v := by
  have beta := ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv
    Y P).symm_apply_apply b
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun k => k.f.app x v) beta

private theorem curry_family
    (b : (Algebra.reindex (totalNatTrans F.projection.map)).obj Y ⟶ P)
    (x : (totalFunctor Θ).Elements) (v : Y.A.obj x)
    {y : (totalFunctor (negativeComprehension D)).Elements}
    (f : x ⟶ (CategoryOfElements.map (totalNatTrans F.projection.map)).obj y) :
    (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A x
      (((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P b).f.app x v)).app f =
      b.f.app y (Y.A.map f v) := by
  rw [Algebra.dependentFamilyEquiv_apply]
  have natural :=
    ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P b).f.naturality_apply f v
  exact (congrArg ((Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app y)
    natural.symm).trans (curry_evaluation F b y _)

private theorem reindex_cast_map {E X : C ⥤ Type u} {f g : X ⟶ E}
    (same : f = g) (B : E.Elements ⥤ Type u) (x : X.Elements)
    {y : E.Elements} (a : y ⟶ (CategoryOfElements.map f).obj x)
    (b : y ⟶ (CategoryOfElements.map g).obj x) (arrows : a.val = b.val)
    (v : B.obj y) :
    (eqToHom (congrArg (fun k => RestrictedEvidence.reindex k B) same)).app x (B.map a v) =
      B.map b v := by
  subst g
  have equal : a = b := Subtype.ext arrows
  subst b
  rfl

noncomputable def positiveCurry {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (b : PositiveMap (F.projection.positiveFamily H) G) :
    PositiveMap H (F.positiveProduct G) where
  map := (Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P b.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    change (F.productTransport G.transport).f.app x
        (((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P b.map).f.app
          ((CategoryOfElements.map (smallerTail Θ N)).obj x) v) =
      ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P b.map).f.app
        ((CategoryOfElements.map (largerTail Θ)).obj x) (H.transport.f.app x v)
    apply Algebra.valuePullback_ext F.upper_isPullback P.A x
    intro y f
    rw [productTransport_family, curry_family, curry_family]
    rw [b.preserves_apply]
    dsimp only [NegativeMap.positiveFamily]
    erw [NegativeMap.positiveTransport_apply]
    erw [reindex_cast_map F.projection.smaller_square.symm Y.A y _
      ((CategoryOfElements.map (smallerTail Θ N)).map f) rfl]
    exact congrArg (b.map.f.app ((CategoryOfElements.map (largerTail (negativeComprehension D))).obj y))
      (H.transport.f.naturality_apply f v)

theorem positiveCurry_evaluation {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (b : PositiveMap (F.projection.positiveFamily H) G)
    (x : (totalFunctor (negativeComprehension D)).Elements)
    (v : Y.A.obj ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x)) :
    (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app x
      ((F.positiveCurry b).map.f.app ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x) v) =
      b.map.f.app x v :=
  curry_evaluation F b.map x v

theorem positiveCurry_family {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (b : PositiveMap (F.projection.positiveFamily H) G)
    (x : (totalFunctor Θ).Elements) (v : Y.A.obj x)
    {y : (totalFunctor (negativeComprehension D)).Elements}
    (f : x ⟶ (CategoryOfElements.map (totalNatTrans F.projection.map)).obj y) :
    (Algebra.dependentFamilyEquiv (totalNatTrans F.projection.map) P.A x
      ((F.positiveCurry b).map.f.app x v)).app f = b.map.f.app y (Y.A.map f v) :=
  curry_family F b.map x v f

noncomputable def positiveUncurry {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (f : PositiveMap H (F.positiveProduct G)) :
    PositiveMap (F.projection.positiveFamily H) G :=
  (F.projection.positiveMap f).comp (F.positiveEvaluation G)

theorem positiveUncurry_map {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (f : PositiveMap H (F.positiveProduct G)) :
    (F.positiveUncurry f).map =
      ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P).symm f.map :=
  ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv_counit Y P f.map).symm

theorem positiveUncurry_curry {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (b : PositiveMap (F.projection.positiveFamily H) G) :
    F.positiveUncurry (F.positiveCurry b) = b := by
  apply PositiveMap.ext
  rw [positiveUncurry_map]
  exact ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P).symm_apply_apply b.map

theorem positiveCurry_uncurry {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (f : PositiveMap H (F.positiveProduct G)) :
    F.positiveCurry (F.positiveUncurry f) = f := by
  apply PositiveMap.ext
  change (Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P
    (F.positiveUncurry f).map = f.map
  rw [positiveUncurry_map]
  exact ((Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv Y P).apply_symm_apply f.map

noncomputable def positiveCurryEquiv (H : PositiveFamily N Y) (G : PositiveFamily F.tail P) :
    PositiveMap (F.projection.positiveFamily H) G ≃ PositiveMap H (F.positiveProduct G) where
  toFun := F.positiveCurry
  invFun := F.positiveUncurry
  left_inv := F.positiveUncurry_curry
  right_inv := F.positiveCurry_uncurry

theorem positiveCurry_comp {Q : Algebra (totalFunctor (negativeComprehension D)).Elements}
    {H : PositiveFamily N Y} {G : PositiveFamily F.tail P} {I : PositiveFamily F.tail Q}
    (b : PositiveMap (F.projection.positiveFamily H) G) (k : PositiveMap G I) :
    F.positiveCurry (b.comp k) = (F.positiveCurry b).comp (F.positiveProductMap k) := by
  apply PositiveMap.ext
  exact (Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv_naturality_right b.map k.map

theorem positiveCurry_precomp {X : Algebra (totalFunctor Θ).Elements}
    {H : PositiveFamily N Y} {I : PositiveFamily N X} {G : PositiveFamily F.tail P}
    (j : PositiveMap I H) (b : PositiveMap (F.projection.positiveFamily H) G) :
    F.positiveCurry ((F.projection.positiveMap j).comp b) = j.comp (F.positiveCurry b) := by
  apply PositiveMap.ext
  exact (Algebra.dependentProductAdjunction (totalNatTrans F.projection.map)).homEquiv_naturality_left j.map b.map

end MinervaOrder.FutureEvidence.Refinement.NegativeFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_family

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveUncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveUncurry

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveUncurry_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveUncurry_map

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveUncurry_curry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveUncurry_curry

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_uncurry

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurryEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurryEquiv

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_precomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.positiveCurry_precomp
