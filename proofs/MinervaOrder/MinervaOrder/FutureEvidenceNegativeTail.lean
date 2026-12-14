import MinervaOrder.FutureEvidenceRefinement
import MinervaOrder.FutureEvidenceAlgebra

/-!
# Negative tails and their ordinary comprehension maps

Naturality of the bundled restriction supplies the world square. Its laws
relate actual dependent fibers, without assuming dependent Kleisli extension.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

structure NegativeTail (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) where
  restriction : reindex (upperProjection A) Θ ⟶ reindex (lowerProjection A) Θ
  identity : ∀ (c : C) (R : Behavior A c) (δ : Θ.obj ⟨c, R⟩),
    restriction.app ⟨c, ⟨R, R, .refl R⟩⟩ δ = δ
  composition : ∀ (c : C) (p : Chain A c) (δ : Θ.obj ⟨c, p.last⟩),
    restriction.app ⟨c, ⟨p.first, p.middle, p.firstIncluded⟩⟩
        (restriction.app ⟨c, ⟨p.middle, p.last, p.lastIncluded⟩⟩ δ) =
      restriction.app ⟨c, ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩⟩ δ

/-- Ordinary base values carry canonical identity restriction. -/
def NegativeTail.constant (D : C ⥤ Type u) :
    NegativeTail (CategoryOfElements.π (FutureEvidence.diagram A) ⋙ D) where
  restriction := { app _ := 𝟙 _, naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

structure NegativeMap {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) (M : NegativeTail Ψ) where
  map : Θ ⟶ Ψ
  preserves : Functor.whiskerLeft (CategoryOfElements.map (upperProjection A)) map ≫
      M.restriction =
    N.restriction ≫ Functor.whiskerLeft (CategoryOfElements.map (lowerProjection A)) map

def NegativeMap.id {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) : NegativeMap N N where
  map := 𝟙 Θ
  preserves := by ext c δ; rfl

def NegativeMap.comp {Θ Ψ Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ} {L : NegativeTail Ω}
    (left : NegativeMap N M) (right : NegativeMap M L) : NegativeMap N L where
  map := left.map ≫ right.map
  preserves := by
    ext c δ
    have hl := congrArg (fun α => α.app c δ) left.preserves
    have hr := congrArg (fun α => α.app c (left.map.app _ δ)) right.preserves
    exact hr.trans (congrArg (right.map.app _) hl)

/-- A signed arrow first moves in the world, then restricts to any included bound. -/
def NegativeTail.move {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) {c d : C} (R : Behavior A c) (T : Behavior A d)
    (f : c ⟶ d) (included : T.Included (R.restrict f)) (δ : Θ.obj ⟨c, R⟩) :
    Θ.obj ⟨d, T⟩ :=
  N.restriction.app ⟨d, ⟨T, R.restrict f, included⟩⟩
    (Θ.map (CategoryOfElements.homMk _ _ f rfl) δ)

theorem NegativeMap.move_natural {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)
    {c d : C} (R : Behavior A c) (T : Behavior A d) (f : c ⟶ d)
    (included : T.Included (R.restrict f)) (δ : Θ.obj ⟨c, R⟩) :
    M.move R T f included (h.map.app ⟨c, R⟩ δ) =
      h.map.app ⟨d, T⟩ (N.move R T f included δ) := by
  let source : (FutureEvidence.diagram A).Elements := ⟨c, R⟩
  let target : (FutureEvidence.diagram A).Elements := ⟨d, R.restrict f⟩
  let k : source ⟶ target := CategoryOfElements.homMk _ _ f rfl
  let p : (diagram A).Elements := ⟨d, ⟨T, R.restrict f, included⟩⟩
  exact (congrArg (M.restriction.app p) (h.map.naturality_apply k δ).symm).trans
    (congrArg (fun α => α.app p (Θ.map k δ)) h.preserves)

variable (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

def tailContext : C ⥤ Type u := totalFunctor (reindex (upperProjection A) Θ)

def largerTail : tailContext Θ ⟶ totalFunctor Θ := extensionMap (upperProjection A) Θ

def smallerTail (N : NegativeTail Θ) : tailContext Θ ⟶ totalFunctor Θ :=
  totalNatTrans N.restriction ≫ extensionMap (lowerProjection A) Θ

theorem largerTail_projection :
    largerTail Θ ≫ totalProjection Θ =
      totalProjection (reindex (upperProjection A) Θ) ≫ upperProjection A := rfl

theorem smallerTail_projection (N : NegativeTail Θ) :
    smallerTail Θ N ≫ totalProjection Θ =
      totalProjection (reindex (upperProjection A) Θ) ≫ lowerProjection A := rfl

def diagonalTail : totalFunctor Θ ⟶ tailContext Θ where
  app _ := ↾fun x => ⟨⟨x.1, x.1, .refl x.1⟩, x.2⟩
  naturality _ _ _ := rfl

theorem diagonalTail_larger : diagonalTail Θ ≫ largerTail Θ = 𝟙 (totalFunctor Θ) := rfl

theorem diagonalTail_smaller (N : NegativeTail Θ) :
    diagonalTail Θ ≫ smallerTail Θ N = 𝟙 (totalFunctor Θ) := by
  ext c x
  exact Sigma.ext rfl (heq_of_eq (N.identity c x.1 x.2))

def chainTailContext : C ⥤ Type u :=
  totalFunctor (reindex (lastPair A ≫ upperProjection A) Θ)

def lastTail : chainTailContext Θ ⟶ tailContext Θ :=
  extensionMap (lastPair A) (reindex (upperProjection A) Θ)

def compositeTail : chainTailContext Θ ⟶ tailContext Θ :=
  extensionMap (compositePair A) (reindex (upperProjection A) Θ)

def firstTail (N : NegativeTail Θ) : chainTailContext Θ ⟶ tailContext Θ :=
  totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map (lastPair A)) N.restriction) ≫
    extensionMap (firstPair A) (reindex (upperProjection A) Θ)

theorem chainTail_lower (N : NegativeTail Θ) :
    firstTail Θ N ≫ smallerTail Θ N = compositeTail Θ ≫ smallerTail Θ N := by
  ext c x
  exact Sigma.ext rfl (heq_of_eq (N.composition c x.1 x.2))

theorem chainTail_middle (N : NegativeTail Θ) :
    firstTail Θ N ≫ largerTail Θ = lastTail Θ ≫ smallerTail Θ N := rfl

theorem chainTail_upper : lastTail Θ ≫ largerTail Θ = compositeTail Θ ≫ largerTail Θ := rfl

variable {Θ} {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ}

def NegativeMap.onTail (h : NegativeMap N M) : tailContext Θ ⟶ tailContext Ψ :=
  totalNatTrans (Functor.whiskerLeft (CategoryOfElements.map (upperProjection A)) h.map)

theorem NegativeMap.larger_square (h : NegativeMap N M) :
    h.onTail ≫ largerTail Ψ = largerTail Θ ≫ totalNatTrans h.map := rfl

theorem NegativeMap.smaller_square (h : NegativeMap N M) :
    h.onTail ≫ smallerTail Ψ M = smallerTail Θ N ≫ totalNatTrans h.map := by
  ext c x
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun α => α.app ⟨c, x.1⟩ x.2) h.preserves))

theorem NegativeMap.diagonal_square (h : NegativeMap N M) :
    totalNatTrans h.map ≫ diagonalTail Ψ = diagonalTail Θ ≫ h.onTail := rfl

variable (Θ)

/-- A positive transport must preserve the actual reindexed native actions. -/
abbrev PositiveTransport (N : NegativeTail Θ) (P : Algebra (totalFunctor Θ).Elements) :=
  (Algebra.reindex (smallerTail Θ N)).obj P ⟶ (Algebra.reindex (largerTail Θ)).obj P

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeTail.constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeTail.constant

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.tailContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.tailContext

/-- info: 'MinervaOrder.FutureEvidence.Refinement.largerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.largerTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.smallerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.smallerTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.largerTail_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.largerTail_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.smallerTail_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.smallerTail_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagonalTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagonalTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagonalTail_larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagonalTail_larger

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagonalTail_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagonalTail_smaller

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainTailContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainTailContext

/-- info: 'MinervaOrder.FutureEvidence.Refinement.lastTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.lastTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.compositeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.compositeTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.firstTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.firstTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainTail_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainTail_lower

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainTail_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainTail_middle

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainTail_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainTail_upper

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.onTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.onTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.larger_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.larger_square

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.smaller_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.smaller_square

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.diagonal_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.diagonal_square

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeTail.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeTail.move

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.move_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.move_natural
