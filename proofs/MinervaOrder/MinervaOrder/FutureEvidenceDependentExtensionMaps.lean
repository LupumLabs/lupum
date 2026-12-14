import MinervaOrder.FutureEvidenceDependentExtension

/-!
# Dependent extension and compatible motive maps

The transport square identifies the selected endpoint evidence. Algebraicity
then commutes the motive map with the actual native action.
-/

namespace MinervaOrder.FutureEvidence.DependentExtension

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
  {P Q T : Algebra (totalFunctor Θ).Elements}
  {F : PositiveFamily N P} {G : PositiveFamily N Q}

def mapBody (h : P ⟶ Q) (b : Body P) : Body Q :=
  b ≫ Functor.whiskerLeft (CategoryOfElements.map (unitLift Θ)) h.f

theorem mapBody_id (b : Body P) : mapBody (𝟙 P) b = b := by
  ext x t
  rfl

theorem mapBody_comp (h : P ⟶ Q) (k : Q ⟶ T) (b : Body P) :
    mapBody k (mapBody h b) = mapBody (h ≫ k) b := by
  ext x t
  rfl

private theorem reindex_cast_natural {D : C ⥤ Type u} {θ ρ : D ⟶ totalFunctor Θ}
    (same : θ = ρ) (h : P ⟶ Q) (x : D.Elements) (v : (reindex θ P.A).obj x) :
    h.f.app ((CategoryOfElements.map ρ).obj x)
      ((eqToHom (congrArg (fun f => reindex f P.A) same)).app x v) =
    (eqToHom (congrArg (fun f => reindex f Q.A) same)).app x
      (h.f.app ((CategoryOfElements.map θ).obj x) v) := by
  subst same
  rfl

theorem chosenMap_map (h : PositiveMap F G) (b : Body P) :
    chosenMap F b ≫ h.map.f = chosenMap G (mapBody h.map b) := by
  ext x a
  let w : (witnesses Θ).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let y := (CategoryOfElements.map (bodyIndex Θ N)).obj w
  let v := b.app y PUnit.unit
  let moved := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N))).app w v
  have first := (h.preserves_apply ((CategoryOfElements.map (choose Θ)).obj w) moved).symm
  have second := reindex_cast_natural (bodyIndex_lift Θ N) h.map w v
  exact first.trans (congrArg (G.transport.f.app ((CategoryOfElements.map (choose Θ)).obj w))
    second)

theorem evidence_map (h : PositiveMap F G) (b : Body P) :
    (evidence F b).map h.map.f = evidence G (mapBody h.map b) := by
  classical
  unfold evidence
  rw [← chosenMap_map h b]
  apply Computation.ext
  intro x
  exact Finset.image_image

theorem extend_map (h : PositiveMap F G) (b : Body P) :
    extend F b ≫ h.map.f = extend G (mapBody h.map b) := by
  ext x t
  cases t
  change h.map.f.app x (P.a.app x ((classify (evidence F b)).app x PUnit.unit)) = _
  rw [Algebra.hom_action]
  exact congrArg (Q.a.app x)
    (congrArg (fun E => (classify E).app x PUnit.unit) (evidence_map h b))

end MinervaOrder.FutureEvidence.DependentExtension

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.mapBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.mapBody

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.mapBody_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.mapBody_id

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.mapBody_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.mapBody_comp

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.chosenMap_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.chosenMap_map

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_map

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend_map
