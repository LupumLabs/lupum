import MinervaOrder.FutureEvidencePositiveValue

/-!
# Free computation families from positive values

The free adjunction extends generator transport to every native behavior.
The reindexing comparisons retain the actual dependent fibers.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D E : (totalFunctor Θ).Elements ⥤ Type u}

noncomputable def PositiveValueTransport.free (ρ : PositiveValueTransport N D) :
    PositiveTransport Θ N (monad.free.obj D) :=
  (Algebra.freeReindex (smallerTail Θ N)).hom.app D ≫
    monad.free.map ρ ≫ (Algebra.freeReindex (largerTail Θ)).inv.app D

open scoped Classical in
theorem PositiveValueTransport.free_future (ρ : PositiveValueTransport N D)
    {x y : (tailContext Θ).Elements} (f : x ⟶ y)
    (R : Behavior D ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (ρ.free.f.app x R).app ((CategoryOfElements.map (largerTail Θ)).map f) =
      (R.app ((CategoryOfElements.map (smallerTail Θ N)).map f)).image (ρ.app y) :=
  congrArg (fun r => r.app f) (Behavior.precompose_extendContext (largerTail Θ)
    ((R.precompose (CategoryOfElements.map (smallerTail Θ N))).map ρ))

theorem PositiveValueTransport.free_pure (ρ : PositiveValueTransport N D)
    (x : (tailContext Θ).Elements)
    (a : D.obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    ρ.free.f.app x (Behavior.pure a) = Behavior.pure (B := D) (ρ.app x a) := by
  change ((Behavior.pure (B := reindex (smallerTail Θ N) D) a).map ρ).extendContext (largerTail Θ) = _
  have mapped := congrArg (fun α => α.app x a) (unit_natural ρ)
  change Behavior.pure (B := reindex (largerTail Θ) D) (ρ.app x a) =
    (Behavior.pure (B := reindex (smallerTail Θ N) D) a).map ρ at mapped
  rw [← mapped]
  exact Behavior.extendContext_pure (B := D) (largerTail Θ) x (ρ.app x a)

noncomputable def PositiveValueFamily.free (F : PositiveValueFamily N D) :
    PositiveFamily N (monad.free.obj D) where
  transport := F.transport.free
  identity := by
    apply Algebra.reindex_free_hom_ext _ D
    intro x a
    have moved := Algebra.reindex_free_eqToHom_pure
      ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm) D x a
    have law := congrArg (fun k => k.app x a) F.identity
    change F.transport.app ((CategoryOfElements.map (diagonalTail Θ)).obj x) a = _ at law
    change F.transport.free.f.app ((CategoryOfElements.map (diagonalTail Θ)).obj x)
      (Behavior.pure a) = _
    rw [PositiveValueTransport.free_pure, law]
    exact moved.symm
  composition := by
    apply Algebra.reindex_free_hom_ext _ D
    intro x a
    have first := F.transport.free_pure ((CategoryOfElements.map (firstTail Θ N)).obj x) a
    have last := F.transport.free_pure ((CategoryOfElements.map (lastTail Θ)).obj x)
      (F.transport.app ((CategoryOfElements.map (firstTail Θ N)).obj x) a)
    have moved := Algebra.reindex_free_eqToHom_pure (chainTail_lower Θ N) D x a
    have law := (PositiveValueTransport.composition_apply_iff F.transport).mp F.composition x a
    have direct := F.transport.free_pure ((CategoryOfElements.map (compositeTail Θ)).obj x)
      ((eqToHom (congrArg (fun f => reindex f D) (chainTail_lower Θ N))).app x a)
    exact ((congrArg (F.transport.free.f.app ((CategoryOfElements.map (lastTail Θ)).obj x)) first).trans
      (last.trans (congrArg (Behavior.pure (B := D)) law))).trans
        (((congrArg (F.transport.free.f.app ((CategoryOfElements.map (compositeTail Θ)).obj x))
          moved).trans direct).symm)

noncomputable def PositiveValueMap.free {F : PositiveValueFamily N D} {G : PositiveValueFamily N E}
    (h : PositiveValueMap F G) : PositiveMap F.free G.free where
  map := monad.free.map h.map
  preserves := by
    apply Algebra.reindex_free_hom_ext _ D
    intro x a
    change G.transport.free.f.app x ((Behavior.pure a).map h.map) =
      (F.transport.free.f.app x (Behavior.pure a)).map h.map
    have source := congrArg (fun k => k.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) a)
      (unit_natural h.map)
    have target := congrArg (fun k => k.app ((CategoryOfElements.map (largerTail Θ)).obj x)
      (F.transport.app x a)) (unit_natural h.map)
    change Behavior.pure (B := E) (h.map.app _ a) = (Behavior.pure (B := D) a).map h.map at source
    change Behavior.pure (B := E) (h.map.app _ (F.transport.app x a)) =
      (Behavior.pure (B := D) (F.transport.app x a)).map h.map at target
    rw [← source, PositiveValueTransport.free_pure, PositiveValueTransport.free_pure, ← target]
    exact congrArg (Behavior.pure (B := E)) (h.preserves_apply x a)

theorem PositiveValueMap.free_id (F : PositiveValueFamily N D) :
    (PositiveValueMap.id F).free = PositiveMap.id F.free := by
  apply PositiveMap.ext
  exact monad.free.map_id D

theorem PositiveValueMap.free_comp {T : (totalFunctor Θ).Elements ⥤ Type u}
    {F : PositiveValueFamily N D} {G : PositiveValueFamily N E} {H : PositiveValueFamily N T}
    (h : PositiveValueMap F G) (k : PositiveValueMap G H) :
    (h.comp k).free = h.free.comp k.free := by
  apply PositiveMap.ext
  exact monad.free.map_comp h.map k.map

noncomputable def PositiveValueFamily.freeUnit (F : PositiveValueFamily N D) :
    PositiveValueMap F F.free.toValue where
  map := unit D
  preserves := by
    ext x a
    exact F.transport.free_pure x a

private theorem free_hom_pure {P : Algebra (totalFunctor Θ).Elements}
    (h : D ⟶ P.A) (x : (totalFunctor Θ).Elements) (a : D.obj x) :
    ((Algebra.homEquiv D P).symm h).f.app x (Behavior.pure a) = h.app x a :=
  congrArg (fun k => k.app x a) ((Algebra.homEquiv D P).apply_symm_apply h)

noncomputable def PositiveValueMap.extend {P : Algebra (totalFunctor Θ).Elements}
    {F : PositiveValueFamily N D} {G : PositiveFamily N P}
    (h : PositiveValueMap F G.toValue) : PositiveMap F.free G where
  map := (Algebra.homEquiv D P).symm h.map
  preserves := by
    apply Algebra.reindex_free_hom_ext _ D
    intro x a
    change G.transport.f.app x (((Algebra.homEquiv D P).symm h.map).f.app
        ((CategoryOfElements.map (smallerTail Θ N)).obj x) (Behavior.pure a)) =
      ((Algebra.homEquiv D P).symm h.map).f.app
        ((CategoryOfElements.map (largerTail Θ)).obj x) (F.transport.free.f.app x (Behavior.pure a))
    rw [free_hom_pure, PositiveValueTransport.free_pure, free_hom_pure]
    exact h.preserves_apply x a

theorem PositiveValueMap.extend_pure {P : Algebra (totalFunctor Θ).Elements}
    {F : PositiveValueFamily N D} {G : PositiveFamily N P}
    (h : PositiveValueMap F G.toValue) (x : (totalFunctor Θ).Elements) (a : D.obj x) :
    h.extend.map.f.app x (Behavior.pure a) = h.map.app x a :=
  free_hom_pure h.map x a

noncomputable def PositiveMap.generators {P : Algebra (totalFunctor Θ).Elements}
    {F : PositiveValueFamily N D} {G : PositiveFamily N P}
    (h : PositiveMap F.free G) : PositiveValueMap F G.toValue :=
  F.freeUnit.comp h.toValue

theorem PositiveMap.extend_generators {P : Algebra (totalFunctor Θ).Elements}
    {F : PositiveValueFamily N D} {G : PositiveFamily N P}
    (h : PositiveMap F.free G) : h.generators.extend = h := by
  apply PositiveMap.ext
  exact (Algebra.homEquiv D P).symm_apply_apply h.map

theorem PositiveValueMap.generators_extend {P : Algebra (totalFunctor Θ).Elements}
    {F : PositiveValueFamily N D} {G : PositiveFamily N P}
    (h : PositiveValueMap F G.toValue) : h.extend.generators = h := by
  apply PositiveValueMap.ext
  exact (Algebra.homEquiv D P).apply_symm_apply h.map

noncomputable def PositiveValueFamily.freeHomEquiv {P : Algebra (totalFunctor Θ).Elements}
    (F : PositiveValueFamily N D) (G : PositiveFamily N P) :
    PositiveMap F.free G ≃ PositiveValueMap F G.toValue where
  toFun := PositiveMap.generators
  invFun := PositiveValueMap.extend
  left_inv := PositiveMap.extend_generators
  right_inv := PositiveValueMap.generators_extend

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.free

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.free_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.free_pure

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.free

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.free

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.free_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.free_id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.free_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.free_comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.freeUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.freeUnit

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.extend

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.extend_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.extend_pure

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.generators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.generators

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.extend_generators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.extend_generators

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.generators_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.generators_extend

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.freeHomEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.freeHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.free_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.free_future
