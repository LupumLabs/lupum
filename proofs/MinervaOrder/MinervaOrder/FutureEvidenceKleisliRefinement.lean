import MinervaOrder.FutureEvidenceSafety
import MinervaOrder.FutureEvidenceNegativeTail

/-!
# Refinement and dependent tails along ordinary Kleisli maps

All-future inclusion is preserved by the actual free-algebra extension.
Its comprehension lifts retain the dependent payload and each refinement endpoint.
-/

namespace MinervaOrder.FutureEvidence.KleisliRefinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}
  (g : A ⟶ FutureEvidence.diagram B)

theorem unit_kleisli : unit A ≫ Safety.kleisli g = g :=
  (Algebra.homEquiv A (monad.free.obj B)).apply_symm_apply g

theorem included {c : C} {R S : Behavior A c} (h : R.Included S) :
    ((Safety.kleisli g).app c R).Included ((Safety.kleisli g).app c S) := by
  classical
  intro d f b member
  rw [Safety.kleisli_component] at member ⊢
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp member
  exact Finset.mem_biUnion.mpr ⟨a, h d f ha, hb⟩

private theorem restrict_natural (h : FutureEvidence.diagram A ⟶ FutureEvidence.diagram B)
    {c d : C} (f : c ⟶ d) (R : Behavior A c) :
    h.app d (R.restrict f) = (h.app c R).restrict f := h.naturality_apply f R

noncomputable def pairs : Refinement.diagram A ⟶ Refinement.diagram B where
  app c := ↾fun p => ⟨(Safety.kleisli g).app c p.lower,
    (Safety.kleisli g).app c p.upper, included g p.included⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Refinement.ext
    · change (Safety.kleisli g).app _ (p.lower.restrict f) =
        ((Safety.kleisli g).app _ p.lower).restrict f
      exact restrict_natural (Safety.kleisli g) f p.lower
    · change (Safety.kleisli g).app _ (p.upper.restrict f) =
        ((Safety.kleisli g).app _ p.upper).restrict f
      exact restrict_natural (Safety.kleisli g) f p.upper

theorem pairs_lower : pairs g ≫ lowerProjection B = lowerProjection A ≫ Safety.kleisli g := rfl

theorem pairs_upper : pairs g ≫ upperProjection B = upperProjection A ≫ Safety.kleisli g := rfl

theorem pairs_diagonal :
    Refinement.diagonal A ≫ pairs g = Safety.kleisli g ≫ Refinement.diagonal B := rfl

noncomputable def triples : chains A ⟶ chains B where
  app c := ↾fun p => ⟨(Safety.kleisli g).app c p.first,
    (Safety.kleisli g).app c p.middle, (Safety.kleisli g).app c p.last,
    included g p.firstIncluded, included g p.lastIncluded⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Chain.ext
    · change (Safety.kleisli g).app _ (p.first.restrict f) =
        ((Safety.kleisli g).app _ p.first).restrict f
      exact restrict_natural (Safety.kleisli g) f p.first
    · change (Safety.kleisli g).app _ (p.middle.restrict f) =
        ((Safety.kleisli g).app _ p.middle).restrict f
      exact restrict_natural (Safety.kleisli g) f p.middle
    · change (Safety.kleisli g).app _ (p.last.restrict f) =
        ((Safety.kleisli g).app _ p.last).restrict f
      exact restrict_natural (Safety.kleisli g) f p.last

theorem triples_first : triples g ≫ firstPair B = firstPair A ≫ pairs g := rfl

theorem triples_last : triples g ≫ lastPair B = lastPair A ≫ pairs g := rfl

theorem triples_composite : triples g ≫ compositePair B = compositePair A ≫ pairs g := rfl

variable {Θ Ψ : (FutureEvidence.diagram B).Elements ⥤ Type u}

noncomputable def negativeTail (N : NegativeTail Θ) :
    NegativeTail (reindex (Safety.kleisli g) Θ) where
  restriction := Functor.whiskerLeft (CategoryOfElements.map (pairs g)) N.restriction
  identity c R δ := N.identity c ((Safety.kleisli g).app c R) δ
  composition c p δ := N.composition c ((triples g).app c p) δ

noncomputable def negativeMap {N : NegativeTail Θ} {M : NegativeTail Ψ}
    (h : NegativeMap N M) : NegativeMap (negativeTail g N) (negativeTail g M) where
  map := Functor.whiskerLeft (CategoryOfElements.map (Safety.kleisli g)) h.map
  preserves := by
    ext x δ
    exact congrArg (fun α => α.app ((CategoryOfElements.map (pairs g)).obj x) δ) h.preserves

theorem negativeMap_id (N : NegativeTail Θ) :
    negativeMap g (NegativeMap.id N) = NegativeMap.id (negativeTail g N) := rfl

theorem negativeMap_comp {Ω : (FutureEvidence.diagram B).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ} {L : NegativeTail Ω}
    (h : NegativeMap N M) (k : NegativeMap M L) :
    negativeMap g (h.comp k) = (negativeMap g h).comp (negativeMap g k) := rfl

variable (Θ)

noncomputable def lift : totalFunctor (reindex (Safety.kleisli g) Θ) ⟶ totalFunctor Θ :=
  extensionMap (Safety.kleisli g) Θ

theorem lift_projection :
    lift g Θ ≫ totalProjection Θ =
      totalProjection (reindex (Safety.kleisli g) Θ) ≫ Safety.kleisli g := rfl

noncomputable def singletonComparison :
    totalFunctor (reindex (unit A) (reindex (Safety.kleisli g) Θ)) ≅
      totalFunctor (reindex g Θ) :=
  eqToIso (congrArg (fun f => totalFunctor (reindex f Θ)) (unit_kleisli g))

private theorem extensionMap_eq {D E : C ⥤ Type u} {θ ρ : D ⟶ E}
    (same : θ = ρ) (Ψ : E.Elements ⥤ Type u) :
    eqToHom (congrArg (fun f => totalFunctor (reindex f Ψ)) same) ≫ extensionMap ρ Ψ =
      extensionMap θ Ψ := by
  subst same
  exact Category.id_comp _

theorem singletonComparison_lift :
    (singletonComparison g Θ).hom ≫ extensionMap g Θ =
      extensionMap (unit A) (reindex (Safety.kleisli g) Θ) ≫ lift g Θ :=
  extensionMap_eq (unit_kleisli g) Θ

private theorem projection_eq {D E : C ⥤ Type u} {θ ρ : D ⟶ E}
    (same : θ = ρ) (Ψ : E.Elements ⥤ Type u) :
    eqToHom (congrArg (fun f => totalFunctor (reindex f Ψ)) same) ≫
        totalProjection (reindex ρ Ψ) = totalProjection (reindex θ Ψ) := by
  subst same
  exact Category.id_comp _

theorem singletonComparison_projection :
    (singletonComparison g Θ).hom ≫ totalProjection (reindex g Θ) =
      totalProjection (reindex (unit A) (reindex (Safety.kleisli g) Θ)) :=
  projection_eq (unit_kleisli g) Θ

noncomputable def liftPair : tailContext (reindex (Safety.kleisli g) Θ) ⟶ tailContext Θ :=
  extensionMap (pairs g) (reindex (upperProjection B) Θ)

theorem liftPair_larger :
    liftPair g Θ ≫ largerTail Θ = largerTail (reindex (Safety.kleisli g) Θ) ≫ lift g Θ := rfl

theorem liftPair_smaller (N : NegativeTail Θ) :
    liftPair g Θ ≫ smallerTail Θ N =
      smallerTail (reindex (Safety.kleisli g) Θ) (negativeTail g N) ≫ lift g Θ := rfl

theorem liftPair_diagonal :
    diagonalTail (reindex (Safety.kleisli g) Θ) ≫ liftPair g Θ =
      lift g Θ ≫ diagonalTail Θ := rfl

noncomputable def liftTriple :
    chainTailContext (reindex (Safety.kleisli g) Θ) ⟶ chainTailContext Θ :=
  extensionMap (triples g) (reindex (lastPair B ≫ upperProjection B) Θ)

theorem liftTriple_first (N : NegativeTail Θ) :
    liftTriple g Θ ≫ firstTail Θ N =
      firstTail (reindex (Safety.kleisli g) Θ) (negativeTail g N) ≫ liftPair g Θ := rfl

theorem liftTriple_last :
    liftTriple g Θ ≫ lastTail Θ =
      lastTail (reindex (Safety.kleisli g) Θ) ≫ liftPair g Θ := rfl

theorem liftTriple_composite :
    liftTriple g Θ ≫ compositeTail Θ =
      compositeTail (reindex (Safety.kleisli g) Θ) ≫ liftPair g Θ := rfl

end MinervaOrder.FutureEvidence.KleisliRefinement

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.unit_kleisli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.unit_kleisli

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.included

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_lower

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_upper

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.pairs_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.pairs_diagonal

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.triples

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.triples_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.triples_first

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.triples_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.triples_last

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.triples_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.triples_composite

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.negativeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.negativeTail

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.negativeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.negativeMap

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.negativeMap_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.negativeMap_id

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.negativeMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.negativeMap_comp

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.lift

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.lift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.lift_projection

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison_lift

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.singletonComparison_projection

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftPair

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_larger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_larger

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_smaller

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftPair_diagonal

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple_first

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple_last

/-- info: 'MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.KleisliRefinement.liftTriple_composite
