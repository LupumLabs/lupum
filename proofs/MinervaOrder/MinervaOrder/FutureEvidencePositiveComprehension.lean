import MinervaOrder.FutureEvidencePositiveValue
import MinervaOrder.FutureEvidenceBeckChevalley

/-!
# Positive dependent comparison contexts

The source argument moves forward to its target fiber. This graph is a
formation context, not a negative context extension for dependent sequencing.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}

def positiveContext (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) : C ⥤ Type u :=
  totalFunctor (reindex (smallerTail Θ N) D)

def positiveProjection (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) :
    positiveContext N D ⟶ tailContext Θ := totalProjection (reindex (smallerTail Θ N) D)

def positiveSource (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) :
    positiveContext N D ⟶ totalFunctor D := extensionMap (smallerTail Θ N) D

def PositiveValueFamily.target (F : PositiveValueFamily N D) :
    positiveContext N D ⟶ totalFunctor D :=
  totalNatTrans F.transport ≫ extensionMap (largerTail Θ) D

theorem positiveSource_projection :
    positiveSource N D ≫ totalProjection D = positiveProjection N D ≫ smallerTail Θ N := rfl

theorem PositiveValueFamily.target_projection (F : PositiveValueFamily N D) :
    F.target ≫ totalProjection D = positiveProjection N D ≫ largerTail Θ := rfl

theorem positiveSource_isPullback :
    IsPullback (positiveProjection N D) (positiveSource N D)
      (smallerTail Θ N) (totalProjection D) :=
  Algebra.comprehension_isPullback (smallerTail Θ N) D

def positiveDiagonal (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) :
    totalFunctor D ⟶ positiveContext N D :=
  totalNatTrans (eqToHom (congrArg (fun f => reindex f D) (diagonalTail_smaller Θ N).symm)) ≫
    extensionMap (diagonalTail Θ) (reindex (smallerTail Θ N) D)

private theorem extension_cast {B E : C ⥤ Type u} {f g : B ⟶ E} (same : f = g)
    (D : E.Elements ⥤ Type u) :
    totalNatTrans (eqToHom (congrArg (fun k => reindex k D) same)) ≫ extensionMap g D =
      extensionMap f D := by
  subst g
  rfl

theorem positiveDiagonal_projection :
    positiveDiagonal N D ≫ positiveProjection N D = totalProjection D ≫ diagonalTail Θ := rfl

theorem positiveDiagonal_source : positiveDiagonal N D ≫ positiveSource N D = 𝟙 (totalFunctor D) := by
  change totalNatTrans (eqToHom (congrArg (fun f => reindex f D) (diagonalTail_smaller Θ N).symm)) ≫
    extensionMap (diagonalTail Θ ≫ smallerTail Θ N) D = _
  rw [extension_cast (diagonalTail_smaller Θ N).symm]
  rfl

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst Y
  rfl

theorem PositiveValueFamily.diagonal_target (F : PositiveValueFamily N D) :
    positiveDiagonal N D ≫ F.target = 𝟙 (totalFunctor D) := by
  ext c x
  let v := (eqToHom (congrArg (fun f => reindex f D) (diagonalTail_smaller Θ N).symm)).app
    ⟨c, x.1⟩ x.2
  have unit := (PositiveValueTransport.identity_apply_iff F.transport).mp F.identity ⟨c, x.1⟩ v
  exact Sigma.ext rfl (unit.trans (family_cast_heq
    (congrArg (fun f => reindex f D) (diagonalTail_smaller Θ N).symm) ⟨c, x.1⟩ x.2))

def positiveChainContext (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) : C ⥤ Type u :=
  totalFunctor (reindex (firstTail Θ N ≫ smallerTail Θ N) D)

def positiveFirst (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) :
    positiveChainContext N D ⟶ positiveContext N D :=
  extensionMap (firstTail Θ N) (reindex (smallerTail Θ N) D)

def PositiveValueFamily.last (F : PositiveValueFamily N D) :
    positiveChainContext N D ⟶ positiveContext N D :=
  totalNatTrans (F.transport.pull (firstTail Θ N)) ≫
    extensionMap (lastTail Θ) (reindex (smallerTail Θ N) D)

def positiveComposite (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) :
    positiveChainContext N D ⟶ positiveContext N D :=
  totalNatTrans (eqToHom (congrArg (fun f => reindex f D) (chainTail_lower Θ N))) ≫
    extensionMap (compositeTail Θ) (reindex (smallerTail Θ N) D)

theorem PositiveValueFamily.chain_middle (F : PositiveValueFamily N D) :
    positiveFirst N D ≫ F.target = F.last ≫ positiveSource N D := rfl

theorem positiveChain_lower :
    positiveFirst N D ≫ positiveSource N D = positiveComposite N D ≫ positiveSource N D :=
  (extension_cast (chainTail_lower Θ N) D).symm

theorem PositiveValueFamily.chain_upper (F : PositiveValueFamily N D) :
    F.last ≫ F.target = positiveComposite N D ≫ F.target := by
  ext c x
  exact Sigma.ext rfl (heq_of_eq
    ((PositiveValueTransport.composition_apply_iff F.transport).mp F.composition ⟨c, x.1⟩ x.2))

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveContext

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveProjection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveSource

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.target

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveSource_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveSource_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.target_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.target_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveSource_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveSource_isPullback

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveDiagonal

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveDiagonal_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveDiagonal_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveDiagonal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveDiagonal_source

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.diagonal_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.diagonal_target

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveChainContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveChainContext

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveFirst

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.last

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveComposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveComposite

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.chain_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.chain_middle

/-- info: 'MinervaOrder.FutureEvidence.Refinement.positiveChain_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.positiveChain_lower

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.chain_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.chain_upper
