import MinervaOrder.FutureEvidenceRefinementSubstitution
import MinervaOrder.FutureEvidenceDependentExtension

/-!
# Signed telescope substitution along an ordinary context map

The native comparison is inverted before pulling dependent fibers.
Refinement pairs and chains retain every future endpoint.
-/

namespace MinervaOrder.FutureEvidence.BaseSubstitution

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  (A : E.Elements ⥤ Type u)

def values : (reindex θ A).Elements ⥤ A.Elements :=
  elementsLift (CategoryOfElements.map θ) (𝟙 (reindex θ A))

noncomputable def native : (FutureEvidence.diagram (reindex θ A)).Elements ⥤
    (FutureEvidence.diagram A).Elements :=
  elementsLift (CategoryOfElements.map θ) (FutureEvidence.contextIso θ A).inv

noncomputable def pairs : (Refinement.diagram (reindex θ A)).Elements ⥤
    (Refinement.diagram A).Elements :=
  elementsLift (CategoryOfElements.map θ) (Refinement.contextIso θ A).inv

noncomputable def triples : (chains (reindex θ A)).Elements ⥤ (chains A).Elements :=
  elementsLift (CategoryOfElements.map θ) (chainContextIso θ A).inv

theorem unit_square :
    unit (reindex θ A) ≫ (FutureEvidence.contextIso θ A).inv =
      Functor.whiskerLeft (CategoryOfElements.map θ) (unit A) := by
  ext c a
  exact Behavior.extendContext_pure θ c a

noncomputable def unitComparison :
    CategoryOfElements.map (unit (reindex θ A)) ⋙ native θ A ≅
      values θ A ⋙ CategoryOfElements.map (unit A) :=
  NatIso.ofComponents (fun x => CategoryOfElements.isoMk _ _ (Iso.refl _)
    (by
      change (FutureEvidence.diagram A).map (𝟙 _)
        ((Behavior.pure (B := reindex θ A) x.2).extendContext θ) =
          Behavior.pure (B := A) (c := (CategoryOfElements.map θ).obj x.1) x.2
      rw [Functor.map_id_apply]
      exact Behavior.extendContext_pure θ x.1 x.2)) (by
        intro x y f
        apply CategoryOfElements.ext
        change (CategoryOfElements.map θ).map f.val ≫ 𝟙 _ =
          𝟙 _ ≫ (CategoryOfElements.map θ).map f.val
        simp)

theorem pairs_lower : pairs θ A ⋙ CategoryOfElements.map (lowerProjection A) =
    CategoryOfElements.map (lowerProjection (reindex θ A)) ⋙ native θ A := rfl

theorem pairs_upper : pairs θ A ⋙ CategoryOfElements.map (upperProjection A) =
    CategoryOfElements.map (upperProjection (reindex θ A)) ⋙ native θ A := rfl

theorem triples_first : triples θ A ⋙ CategoryOfElements.map (firstPair A) =
    CategoryOfElements.map (firstPair (reindex θ A)) ⋙ pairs θ A := rfl

theorem triples_last : triples θ A ⋙ CategoryOfElements.map (lastPair A) =
    CategoryOfElements.map (lastPair (reindex θ A)) ⋙ pairs θ A := rfl

theorem triples_composite : triples θ A ⋙ CategoryOfElements.map (compositePair A) =
    CategoryOfElements.map (compositePair (reindex θ A)) ⋙ pairs θ A := rfl

theorem values_identity (B : D.Elements ⥤ Type u) : values (𝟙 D) B = 𝟭 B.Elements := rfl

theorem values_composition {G : C ⥤ Type u} (ρ : E ⟶ G) (B : G.Elements ⥤ Type u) :
    values (θ ≫ ρ) B = values θ (reindex ρ B) ⋙ values ρ B := rfl

theorem native_identity (B : D.Elements ⥤ Type u) :
    native (𝟙 D) B = 𝟭 (FutureEvidence.diagram B).Elements := by
  have same : (FutureEvidence.contextIso (𝟙 D) B).inv = 𝟙 (FutureEvidence.diagram B) := by
    ext c R
    exact Behavior.extendContext_identity B c R
  unfold native
  rw [same]
  rfl

theorem pairs_identity (B : D.Elements ⥤ Type u) :
    pairs (𝟙 D) B = 𝟭 (Refinement.diagram B).Elements := by
  have same : (Refinement.contextIso (𝟙 D) B).inv = 𝟙 (Refinement.diagram B) := by
    ext c p
    apply Refinement.ext
    · exact Behavior.extendContext_identity B c p.lower
    · exact Behavior.extendContext_identity B c p.upper
  unfold pairs
  rw [same]
  rfl

theorem triples_identity (B : D.Elements ⥤ Type u) :
    triples (𝟙 D) B = 𝟭 (chains B).Elements := by
  have same : (chainContextIso (𝟙 D) B).inv = 𝟙 (chains B) := by
    ext c p
    apply Chain.ext
    · exact Behavior.extendContext_identity B c p.first
    · exact Behavior.extendContext_identity B c p.middle
    · exact Behavior.extendContext_identity B c p.last
  unfold triples
  rw [same]
  rfl

theorem native_composition {G : C ⥤ Type u} (ρ : E ⟶ G) (B : G.Elements ⥤ Type u) :
    native (θ ≫ ρ) B = native θ (reindex ρ B) ⋙ native ρ B := by
  have same : (FutureEvidence.contextIso (θ ≫ ρ) B).inv =
      (FutureEvidence.contextIso θ (reindex ρ B)).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (FutureEvidence.contextIso ρ B).inv := by
    ext c R
    exact (Behavior.extendContext_composition θ ρ B c R).symm
  unfold native
  rw [same]
  rfl

theorem pairs_composition {G : C ⥤ Type u} (ρ : E ⟶ G) (B : G.Elements ⥤ Type u) :
    pairs (θ ≫ ρ) B = pairs θ (reindex ρ B) ⋙ pairs ρ B := by
  have same : (Refinement.contextIso (θ ≫ ρ) B).inv =
      (Refinement.contextIso θ (reindex ρ B)).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (Refinement.contextIso ρ B).inv := by
    ext c p
    apply Refinement.ext
    · exact (Behavior.extendContext_composition θ ρ B c p.lower).symm
    · exact (Behavior.extendContext_composition θ ρ B c p.upper).symm
  unfold pairs
  rw [same]
  rfl

theorem triples_composition {G : C ⥤ Type u} (ρ : E ⟶ G) (B : G.Elements ⥤ Type u) :
    triples (θ ≫ ρ) B = triples θ (reindex ρ B) ⋙ triples ρ B := by
  have same : (chainContextIso (θ ≫ ρ) B).inv =
      (chainContextIso θ (reindex ρ B)).inv ≫
        Functor.whiskerLeft (CategoryOfElements.map θ) (chainContextIso ρ B).inv := by
    ext c p
    apply Chain.ext
    · exact (Behavior.extendContext_composition θ ρ B c p.first).symm
    · exact (Behavior.extendContext_composition θ ρ B c p.middle).symm
    · exact (Behavior.extendContext_composition θ ρ B c p.last).symm
  unfold triples
  rw [same]
  rfl

variable {A} {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}

noncomputable def negativeTail (N : NegativeTail Θ) : NegativeTail (native θ A ⋙ Θ) where
  restriction := Functor.whiskerLeft (pairs θ A) N.restriction
  identity _ R δ := N.identity _ (R.extendContext θ) δ
  composition c p δ := N.composition _ ((chainContextIso θ A).inv.app c p) δ

noncomputable def negativeMap {N : NegativeTail Θ} {M : NegativeTail Ψ}
    (h : NegativeMap N M) : NegativeMap (negativeTail θ N) (negativeTail θ M) where
  map := Functor.whiskerLeft (native θ A) h.map
  preserves := by
    ext x δ
    exact congrArg (fun α => α.app ((pairs θ A).obj x) δ) h.preserves

theorem negativeMap_id (N : NegativeTail Θ) :
    negativeMap θ (NegativeMap.id N) = NegativeMap.id (negativeTail θ N) := rfl

theorem negativeMap_comp {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ} {L : NegativeTail Ω}
    (h : NegativeMap N M) (k : NegativeMap M L) :
    negativeMap θ (h.comp k) = (negativeMap θ h).comp (negativeMap θ k) := rfl

variable (Θ)

noncomputable def singletonLift : DependentExtension.singletonContext (native θ A ⋙ Θ) ⟶
    CategoryOfElements.map θ ⋙ DependentExtension.singletonContext Θ :=
  totalNatTrans (Functor.whiskerRight (unitComparison θ A).hom Θ) ≫
    totalLift (CategoryOfElements.map θ) (𝟙 (reindex θ A)) (reindex (unit A) Θ)

noncomputable def lift : totalFunctor (native θ A ⋙ Θ) ⟶
    CategoryOfElements.map θ ⋙ totalFunctor Θ :=
  totalLift (CategoryOfElements.map θ) (FutureEvidence.contextIso θ A).inv Θ

private theorem map_identity_heq {K : Type u} [Category.{u} K]
    {B : K ⥤ Type u} (F : B.Elements ⥤ Type u) {c : K} {a b : B.obj c}
    (f : B.elementsMk c a ⟶ B.elementsMk c b) (identity : f.val = 𝟙 c)
    (v : F.obj (B.elementsMk c a)) : HEq (F.map f v) v := by
  have same : a = b := by
    have h := f.property
    change B.map f.val a = b at h
    rw [identity, B.map_id_apply] at h
    exact h
  subst b
  have sameMap : f = 𝟙 _ := by
    apply CategoryOfElements.ext
    exact identity
  rw [sameMap]
  exact heq_of_eq (F.map_id_apply _ v)

theorem singletonLift_projection :
    singletonLift θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ)
        (totalProjection (reindex (unit A) Θ)) =
      totalProjection (reindex (unit (reindex θ A)) (native θ A ⋙ Θ)) := rfl

theorem singletonLift_unit :
    singletonLift θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ)
        (DependentExtension.unitLift Θ) =
      DependentExtension.unitLift (native θ A ⋙ Θ) ≫ lift θ Θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  change (⟨Behavior.pure x.1, Θ.map ((unitComparison θ A).hom.app ⟨c, x.1⟩) x.2⟩ :
      Σ R, Θ.obj ⟨(CategoryOfElements.map θ).obj c, R⟩) =
    ⟨(Behavior.pure (B := reindex θ A) x.1).extendContext θ, x.2⟩
  exact Sigma.ext (Behavior.extendContext_pure θ c x.1).symm
    (map_identity_heq Θ ((unitComparison θ A).hom.app ⟨c, x.1⟩) rfl x.2)

theorem lift_projection :
    lift θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (totalProjection Θ) =
      totalProjection (native θ A ⋙ Θ) ≫ (FutureEvidence.contextIso θ A).inv := rfl

noncomputable def liftPair : tailContext (native θ A ⋙ Θ) ⟶
    CategoryOfElements.map θ ⋙ tailContext Θ :=
  totalLift (CategoryOfElements.map θ) (Refinement.contextIso θ A).inv
    (reindex (upperProjection A) Θ)

theorem liftPair_larger :
    liftPair θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (largerTail Θ) =
      largerTail (native θ A ⋙ Θ) ≫ lift θ Θ := rfl

theorem liftPair_smaller (N : NegativeTail Θ) :
    liftPair θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (smallerTail Θ N) =
      smallerTail (native θ A ⋙ Θ) (negativeTail θ N) ≫ lift θ Θ := rfl

theorem liftPair_diagonal :
    diagonalTail (native θ A ⋙ Θ) ≫ liftPair θ Θ =
      lift θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (diagonalTail Θ) := rfl

noncomputable def liftTriple : chainTailContext (native θ A ⋙ Θ) ⟶
    CategoryOfElements.map θ ⋙ chainTailContext Θ :=
  totalLift (CategoryOfElements.map θ) (chainContextIso θ A).inv
    (reindex (lastPair A ≫ upperProjection A) Θ)

theorem liftTriple_first (N : NegativeTail Θ) :
    liftTriple θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (firstTail Θ N) =
      firstTail (native θ A ⋙ Θ) (negativeTail θ N) ≫ liftPair θ Θ := rfl

theorem liftTriple_last :
    liftTriple θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (lastTail Θ) =
      lastTail (native θ A ⋙ Θ) ≫ liftPair θ Θ := rfl

theorem liftTriple_composite :
    liftTriple θ Θ ≫ Functor.whiskerLeft (CategoryOfElements.map θ) (compositeTail Θ) =
      compositeTail (native θ A ⋙ Θ) ≫ liftPair θ Θ := rfl

end MinervaOrder.FutureEvidence.BaseSubstitution

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.values

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.native

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pairs

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.triples

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.unit_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.unit_square

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.unitComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.unitComparison

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pairs_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pairs_lower

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pairs_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pairs_upper

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.triples_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.triples_first

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.triples_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.triples_last

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.triples_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.triples_composite

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.values_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.values_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.values_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.values_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.native_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.native_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pairs_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pairs_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.triples_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.triples_identity

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.native_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.native_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.pairs_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.pairs_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.triples_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.triples_composition

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeTail

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeMap

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeMap_id

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.negativeMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.negativeMap_comp

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.lift

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_projection

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.singletonLift_unit

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.lift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.lift_projection

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_larger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_larger

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_smaller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_smaller

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftPair_diagonal

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple_first

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple_last

/-- info: 'MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BaseSubstitution.liftTriple_composite
