import MinervaOrder.FutureEvidencePositiveValue
import MinervaOrder.FutureEvidenceTailPositive

/-! Value pullback keeps the actual parent image and its signed restriction square. -/

namespace Minerva.Affect.ValuePullback

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ}
  {D : (totalFunctor Ψ).Elements ⥤ Type u}

/-- Cast the restricted parent image before using the target value transport. -/
def pullTransport (h : NegativeMap N M) (ρ : PositiveValueTransport M D) :
    PositiveValueTransport N (reindex (totalNatTrans h.map) D) :=
  eqToHom (congrArg (fun f => reindex f D) h.smaller_square.symm) ≫
    ρ.pull h.onTail ≫
      eqToHom (congrArg (fun f => reindex f D) h.larger_square)

theorem pullTransport_apply (h : NegativeMap N M) (ρ : PositiveValueTransport M D)
    (x : (tailContext Θ).Elements)
    (v : D.obj ((CategoryOfElements.map
      (smallerTail Θ N ≫ totalNatTrans h.map)).obj x)) :
    (pullTransport h ρ).app x v =
      ρ.app ((CategoryOfElements.map h.onTail).obj x)
        ((eqToHom (congrArg (fun f => reindex f D) h.smaller_square.symm)).app x v) := rfl

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst Y
  rfl

private theorem transport_heq (ρ : PositiveValueTransport M D)
    {x y : (tailContext Ψ).Elements} (same : x = y)
    {v : D.obj ((CategoryOfElements.map (smallerTail Ψ M)).obj x)}
    {w : D.obj ((CategoryOfElements.map (smallerTail Ψ M)).obj y)} (values : v ≍ w) :
    ρ.app x v ≍ ρ.app y w := by
  subst y
  cases values
  rfl

private theorem pull_heq (h : NegativeMap N M) (ρ : PositiveValueTransport M D)
    (x : (tailContext Θ).Elements) (y : (tailContext Ψ).Elements)
    (same : (CategoryOfElements.map h.onTail).obj x = y)
    (v : D.obj ((CategoryOfElements.map
      (smallerTail Θ N ≫ totalNatTrans h.map)).obj x))
    (w : D.obj ((CategoryOfElements.map (smallerTail Ψ M)).obj y)) (values : v ≍ w) :
    (pullTransport h ρ).app x v ≍ ρ.app y w := by
  rw [pullTransport_apply]
  exact transport_heq ρ same ((family_cast_heq
    (congrArg (fun f => reindex f D) h.smaller_square.symm) x v).trans values)

/-- The existing signed family laws pull through the negative-map squares. -/
def pullFamily (h : NegativeMap N M) (F : PositiveValueFamily M D) :
    PositiveValueFamily N (reindex (totalNatTrans h.map) D) where
  transport := pullTransport h F.transport
  identity := by
    apply (PositiveValueTransport.identity_apply_iff _).mpr
    intro x v
    let y := (CategoryOfElements.map (diagonalTail Θ)).obj x
    let v' := (eqToHom (congrArg (fun f => reindex f D) h.smaller_square.symm)).app y v
    have law := (PositiveValueTransport.identity_apply_iff F.transport).mp F.identity
      ((CategoryOfElements.map (totalNatTrans h.map)).obj x) v'
    exact (heq_of_eq (pullTransport_apply h F.transport y v)).trans
      (law.trans (family_cast_heq
        (congrArg (fun f => reindex f D) h.smaller_square.symm) y v))
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x v
    let y := (CategoryOfElements.map h.onChain).obj x
    have source :
        (firstTail Θ N ≫ smallerTail Θ N) ≫ totalNatTrans h.map =
          (h.onChain ≫ firstTail Ψ M) ≫ smallerTail Ψ M := by
      rw [Category.assoc, ← h.smaller_square, ← Category.assoc, ← h.first_square]
    let v' := (eqToHom (congrArg (fun f => reindex f D) source)).app x v
    have values : v ≍ v' := (family_cast_heq
      (congrArg (fun f => reindex f D) source) x v).symm
    have first := pull_heq h F.transport
      ((CategoryOfElements.map (firstTail Θ N)).obj x)
      ((CategoryOfElements.map (firstTail Ψ M)).obj y)
      (congrArg (fun f => (CategoryOfElements.map f).obj x) h.first_square).symm
      v v' values
    have last := pull_heq h F.transport
      ((CategoryOfElements.map (lastTail Θ)).obj x)
      ((CategoryOfElements.map (lastTail Ψ)).obj y) rfl _ _ first
    have law := (PositiveValueTransport.composition_apply_iff F.transport).mp F.composition y v'
    have moved :=
      (family_cast_heq (congrArg (fun f => reindex f (reindex (totalNatTrans h.map) D))
        (chainTail_lower Θ N)) x v).trans
        (values.trans (family_cast_heq
          (congrArg (fun f => reindex f D) (chainTail_lower Ψ M)) y v').symm)
    have direct := pull_heq h F.transport
      ((CategoryOfElements.map (compositeTail Θ)).obj x)
      ((CategoryOfElements.map (compositeTail Ψ)).obj y) rfl _ _ moved
    exact eq_of_heq (last.trans ((heq_of_eq law).trans direct.symm))

private theorem map_cast {K E : C ⥤ Type u} {θ ρ : K ⟶ E} (same : θ = ρ)
    {B D : E.Elements ⥤ Type u} (k : B ⟶ D) (x : K.Elements)
    (v : B.obj ((CategoryOfElements.map θ).obj x)) :
    (eqToHom (congrArg (fun f => reindex f D) same)).app x
        (k.app ((CategoryOfElements.map θ).obj x) v) =
      k.app ((CategoryOfElements.map ρ).obj x)
        ((eqToHom (congrArg (fun f => reindex f B) same)).app x v) := by
  subst ρ
  rfl

/-- Pull the actual value map through the same restricted-parent cast. -/
def pullMap (h : NegativeMap N M) {E : (totalFunctor Ψ).Elements ⥤ Type u}
    {F : PositiveValueFamily M D} {G : PositiveValueFamily M E} (k : PositiveValueMap F G) :
    PositiveValueMap (pullFamily h F) (pullFamily h G) where
  map := Functor.whiskerLeft (CategoryOfElements.map (totalNatTrans h.map)) k.map
  preserves := by
    ext x v
    change (pullTransport h G.transport).app x
        (k.map.app ((CategoryOfElements.map
          (smallerTail Θ N ≫ totalNatTrans h.map)).obj x) v) =
      k.map.app ((CategoryOfElements.map (largerTail Θ ≫ totalNatTrans h.map)).obj x)
        ((pullTransport h F.transport).app x v)
    rw [pullTransport_apply, pullTransport_apply, map_cast h.smaller_square.symm]
    exact k.preserves_apply ((CategoryOfElements.map h.onTail).obj x) _

theorem pullMap_id (h : NegativeMap N M) (F : PositiveValueFamily M D) :
    pullMap h (PositiveValueMap.id F) = PositiveValueMap.id (pullFamily h F) := rfl

theorem pullMap_comp (h : NegativeMap N M) {E B : (totalFunctor Ψ).Elements ⥤ Type u}
    {F : PositiveValueFamily M D} {G : PositiveValueFamily M E} {H : PositiveValueFamily M B}
    (k : PositiveValueMap F G) (l : PositiveValueMap G H) :
    pullMap h (k.comp l) = (pullMap h k).comp (pullMap h l) := rfl

theorem reindex_id (M : NegativeTail Ψ) (D : (totalFunctor Ψ).Elements ⥤ Type u) :
    reindex (totalNatTrans (NegativeMap.id M).map) D = D := rfl

theorem reindex_comp {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (h : NegativeMap N M) (k : NegativeMap M L)
    (D : (totalFunctor Ω).Elements ⥤ Type u) :
    reindex (totalNatTrans h.map) (reindex (totalNatTrans k.map) D) =
      reindex (totalNatTrans (h.comp k).map) D := rfl

def identityComparison (F : PositiveValueFamily M D) :
    PositiveValueMap (pullFamily (NegativeMap.id M) F) F where
  map := eqToHom (reindex_id M D)
  preserves := by ext x v; rfl

def identityInverse (F : PositiveValueFamily M D) :
    PositiveValueMap F (pullFamily (NegativeMap.id M) F) where
  map := eqToHom (reindex_id M D).symm
  preserves := by ext x v; rfl

def compositionComparison {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (h : NegativeMap N M) (k : NegativeMap M L)
    {D : (totalFunctor Ω).Elements ⥤ Type u} (F : PositiveValueFamily L D) :
    PositiveValueMap (pullFamily h (pullFamily k F)) (pullFamily (h.comp k) F) where
  map := eqToHom (reindex_comp h k D)
  preserves := by
    ext x v
    change (pullTransport (h.comp k) F.transport).app x v =
      (pullTransport h (pullTransport k F.transport)).app x v
    rw [pullTransport_apply, pullTransport_apply, pullTransport_apply]
    apply congrArg (F.transport.app ((CategoryOfElements.map (h.comp k).onTail).obj x))
    apply eq_of_heq
    let v' := (eqToHom (congrArg
      (fun f => reindex f (reindex (totalNatTrans k.map) D)) h.smaller_square.symm)).app x v
    exact (family_cast_heq
      (congrArg (fun f => reindex f D) (h.comp k).smaller_square.symm) x v).trans
      (((family_cast_heq
        (congrArg (fun f => reindex f D) k.smaller_square.symm)
        ((CategoryOfElements.map h.onTail).obj x) v').trans
          (family_cast_heq
            (congrArg (fun f => reindex f (reindex (totalNatTrans k.map) D))
              h.smaller_square.symm) x v)).symm)

def compositionInverse {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (h : NegativeMap N M) (k : NegativeMap M L)
    {D : (totalFunctor Ω).Elements ⥤ Type u} (F : PositiveValueFamily L D) :
    PositiveValueMap (pullFamily (h.comp k) F) (pullFamily h (pullFamily k F)) where
  map := eqToHom (reindex_comp h k D).symm
  preserves := by
    ext x v
    exact (congrArg (fun f => f.app x v) (compositionComparison h k F).preserves).symm

theorem identity_left_inverse (F : PositiveValueFamily M D) :
    (identityComparison F).comp (identityInverse F) =
      PositiveValueMap.id (pullFamily (NegativeMap.id M) F) := by
  apply PositiveValueMap.ext
  rfl

theorem identity_right_inverse (F : PositiveValueFamily M D) :
    (identityInverse F).comp (identityComparison F) = PositiveValueMap.id F := by
  apply PositiveValueMap.ext
  rfl

theorem composition_left_inverse {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (h : NegativeMap N M) (k : NegativeMap M L)
    {D : (totalFunctor Ω).Elements ⥤ Type u} (F : PositiveValueFamily L D) :
    (compositionComparison h k F).comp (compositionInverse h k F) =
      PositiveValueMap.id (pullFamily h (pullFamily k F)) := by
  apply PositiveValueMap.ext
  rfl

theorem composition_right_inverse {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (h : NegativeMap N M) (k : NegativeMap M L)
    {D : (totalFunctor Ω).Elements ⥤ Type u} (F : PositiveValueFamily L D) :
    (compositionInverse h k F).comp (compositionComparison h k F) =
      PositiveValueMap.id (pullFamily (h.comp k) F) := by
  apply PositiveValueMap.ext
  rfl

end Minerva.Affect.ValuePullback

/-- info: 'Minerva.Affect.ValuePullback.pullTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.pullTransport

/-- info: 'Minerva.Affect.ValuePullback.pullTransport_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.pullTransport_apply

/-- info: 'Minerva.Affect.ValuePullback.pullFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.pullFamily

/-- info: 'Minerva.Affect.ValuePullback.reindex_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.reindex_id

/-- info: 'Minerva.Affect.ValuePullback.reindex_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.reindex_comp

/-- info: 'Minerva.Affect.ValuePullback.identityComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.identityComparison

/-- info: 'Minerva.Affect.ValuePullback.identityInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.identityInverse

/-- info: 'Minerva.Affect.ValuePullback.compositionComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.compositionComparison

/-- info: 'Minerva.Affect.ValuePullback.compositionInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.compositionInverse

/-- info: 'Minerva.Affect.ValuePullback.identity_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.identity_left_inverse

/-- info: 'Minerva.Affect.ValuePullback.identity_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.identity_right_inverse

/-- info: 'Minerva.Affect.ValuePullback.composition_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.composition_left_inverse

/-- info: 'Minerva.Affect.ValuePullback.composition_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.composition_right_inverse

/-- info: 'Minerva.Affect.ValuePullback.pullMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.pullMap
/-- info: 'Minerva.Affect.ValuePullback.pullMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.pullMap_id
/-- info: 'Minerva.Affect.ValuePullback.pullMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ValuePullback.pullMap_comp
