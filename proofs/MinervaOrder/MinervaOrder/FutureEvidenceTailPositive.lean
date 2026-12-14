import MinervaOrder.FutureEvidencePositiveFamily

/-!
# Induced positive families along admitted tail maps

The negative-map square supplies the source cast. The induced transport retains
the original native algebra morphism and its dependent composition law.
-/

namespace MinervaOrder.FutureEvidence.Refinement.NegativeMap

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)

def onChain : chainTailContext Θ ⟶ chainTailContext Ψ :=
  totalNatTrans (Functor.whiskerLeft
    (CategoryOfElements.map (lastPair A ≫ upperProjection A)) h.map)

theorem first_square : onChain h ≫ firstTail Ψ M = firstTail Θ N ≫ h.onTail := by
  ext c x
  exact Sigma.ext rfl
    (heq_of_eq (congrArg (fun f => f.app ⟨c, (lastPair A).app c x.1⟩ x.2) h.preserves))

theorem last_square : onChain h ≫ lastTail Ψ = lastTail Θ ≫ h.onTail := rfl

theorem composite_square : onChain h ≫ compositeTail Ψ = compositeTail Θ ≫ h.onTail := rfl

variable {P : Algebra (totalFunctor Ψ).Elements}

noncomputable def positiveTransport (ρ : PositiveTransport Ψ M P) :
    PositiveTransport Θ N ((Algebra.reindex (totalNatTrans h.map)).obj P) :=
  (Algebra.reindexComposition (smallerTail Θ N) (totalNatTrans h.map)).inv.app P ≫
    eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) h.smaller_square.symm) ≫
      ρ.pull h.onTail ≫
        eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) h.larger_square) ≫
          (Algebra.reindexComposition (largerTail Θ) (totalNatTrans h.map)).hom.app P

private theorem reindex_cast {D E : C ⥤ Type u} {θ ρ : D ⟶ E} (same : θ = ρ)
    (Q : Algebra E.Elements) :
    (eqToHom (congrArg (fun f => (Algebra.reindex f).obj Q) same)).f =
      eqToHom (congrArg (fun f => reindex f Q.A) same) := by
  subst same
  rfl

theorem positiveTransport_apply (ρ : PositiveTransport Ψ M P)
    (x : (tailContext Θ).Elements)
    (v : P.A.obj ((CategoryOfElements.map
      (smallerTail Θ N ≫ totalNatTrans h.map)).obj x)) :
    (positiveTransport h ρ).f.app x v =
      ρ.f.app ((CategoryOfElements.map h.onTail).obj x)
        ((eqToHom (congrArg (fun f => reindex f P.A) h.smaller_square.symm)).app x v) := by
  change ρ.f.app ((CategoryOfElements.map h.onTail).obj x)
    ((eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
      h.smaller_square.symm)).f.app x v) = _
  rw [reindex_cast h.smaller_square.symm P]
  rfl

private theorem family_cast_heq {D : Type u} [Category.{u} D] {X Y : D ⥤ Type u}
    (same : X = Y) (x : D) (v : X.obj x) :
    (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem algebra_cast_heq {D : Type u} [Category.{u} D] {X Y : Algebra D}
    (same : X = Y) (x : D) (v : X.A.obj x) :
    (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst same
  rfl

private theorem transport_heq (ρ : PositiveTransport Ψ M P)
    {x y : (tailContext Ψ).Elements} (same : x = y)
    {v : P.A.obj ((CategoryOfElements.map (smallerTail Ψ M)).obj x)}
    {w : P.A.obj ((CategoryOfElements.map (smallerTail Ψ M)).obj y)} (values : v ≍ w) :
    ρ.f.app x v ≍ ρ.f.app y w := by
  subst same
  cases values
  rfl

private theorem positiveTransport_heq (ρ : PositiveTransport Ψ M P)
    (x : (tailContext Θ).Elements) (y : (tailContext Ψ).Elements)
    (same : (CategoryOfElements.map h.onTail).obj x = y)
    (v : P.A.obj ((CategoryOfElements.map
      (smallerTail Θ N ≫ totalNatTrans h.map)).obj x))
    (w : P.A.obj ((CategoryOfElements.map (smallerTail Ψ M)).obj y)) (values : v ≍ w) :
    (positiveTransport h ρ).f.app x v ≍ ρ.f.app y w := by
  rw [positiveTransport_apply]
  exact transport_heq ρ same ((family_cast_heq
    (congrArg (fun f => reindex f P.A) h.smaller_square.symm) x v).trans values)

noncomputable def positiveFamily (F : PositiveFamily M P) :
    PositiveFamily N ((Algebra.reindex (totalNatTrans h.map)).obj P) where
  transport := positiveTransport h F.transport
  identity := by
    apply (PositiveTransport.identity_apply_iff (positiveTransport h F.transport)).mpr
    intro x v
    let y := (CategoryOfElements.map (diagonalTail Θ)).obj x
    let v' := (eqToHom (congrArg (fun f => reindex f P.A) h.smaller_square.symm)).app y v
    have law := (PositiveTransport.identity_apply_iff F.transport).mp F.identity
      ((CategoryOfElements.map (totalNatTrans h.map)).obj x) v'
    exact (heq_of_eq (positiveTransport_apply h F.transport y v)).trans
      (law.trans (family_cast_heq
        (congrArg (fun f => reindex f P.A) h.smaller_square.symm) y v))
  composition := by
    apply (PositiveTransport.composition_apply_iff (positiveTransport h F.transport)).mpr
    intro x v
    let y := (CategoryOfElements.map (onChain h)).obj x
    have source :
        (firstTail Θ N ≫ smallerTail Θ N) ≫ totalNatTrans h.map =
          (onChain h ≫ firstTail Ψ M) ≫ smallerTail Ψ M := by
      rw [Category.assoc, ← h.smaller_square, ← Category.assoc, ← first_square]
    let v' := (eqToHom (congrArg (fun f => reindex f P.A) source)).app x v
    have values : v ≍ v' := (family_cast_heq
      (congrArg (fun f => reindex f P.A) source) x v).symm
    have first := positiveTransport_heq h F.transport
      ((CategoryOfElements.map (firstTail Θ N)).obj x)
      ((CategoryOfElements.map (firstTail Ψ M)).obj y)
      (congrArg (fun f => (CategoryOfElements.map f).obj x) (first_square h)).symm
      v v' values
    have last := positiveTransport_heq h F.transport
      ((CategoryOfElements.map (lastTail Θ)).obj x)
      ((CategoryOfElements.map (lastTail Ψ)).obj y) rfl _ _ first
    have law := (PositiveTransport.composition_apply_iff F.transport).mp F.composition y v'
    have moved :=
      (algebra_cast_heq (congrArg (fun f => (Algebra.reindex f).obj
        ((Algebra.reindex (totalNatTrans h.map)).obj P)) (chainTail_lower Θ N)) x v).trans
        (values.trans (algebra_cast_heq
          (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_lower Ψ M)) y v').symm)
    have direct := positiveTransport_heq h F.transport
      ((CategoryOfElements.map (compositeTail Θ)).obj x)
      ((CategoryOfElements.map (compositeTail Ψ)).obj y) rfl _ _ moved
    exact eq_of_heq (last.trans ((heq_of_eq law).trans direct.symm))

private theorem map_cast {D E : C ⥤ Type u} {θ ρ : D ⟶ E} (same : θ = ρ)
    {Q T : Algebra E.Elements} (k : Q ⟶ T) (x : D.Elements)
    (v : Q.A.obj ((CategoryOfElements.map θ).obj x)) :
    (eqToHom (congrArg (fun f => reindex f T.A) same)).app x
        (k.f.app ((CategoryOfElements.map θ).obj x) v) =
      k.f.app ((CategoryOfElements.map ρ).obj x)
        ((eqToHom (congrArg (fun f => reindex f Q.A) same)).app x v) := by
  subst same
  rfl

noncomputable def positiveMap {Q : Algebra (totalFunctor Ψ).Elements}
    {F : PositiveFamily M P} {G : PositiveFamily M Q} (k : PositiveMap F G) :
    PositiveMap (positiveFamily h F) (positiveFamily h G) where
  map := (Algebra.reindex (totalNatTrans h.map)).map k.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro v
    change (positiveTransport h G.transport).f.app x
        (k.map.f.app ((CategoryOfElements.map
          (smallerTail Θ N ≫ totalNatTrans h.map)).obj x) v) =
      k.map.f.app ((CategoryOfElements.map (largerTail Θ ≫ totalNatTrans h.map)).obj x)
        ((positiveTransport h F.transport).f.app x v)
    rw [positiveTransport_apply, positiveTransport_apply, map_cast h.smaller_square.symm]
    exact k.preserves_apply ((CategoryOfElements.map h.onTail).obj x) _

theorem positiveMap_id (F : PositiveFamily M P) :
    positiveMap h (PositiveMap.id F) = PositiveMap.id (positiveFamily h F) := rfl

theorem positiveMap_comp {Q T : Algebra (totalFunctor Ψ).Elements}
    {F : PositiveFamily M P} {G : PositiveFamily M Q} {H : PositiveFamily M T}
    (k : PositiveMap F G) (l : PositiveMap G H) :
    positiveMap h (k.comp l) = (positiveMap h k).comp (positiveMap h l) := rfl

noncomputable def positiveIdentity (F : PositiveFamily M P) :
    PositiveMap ((NegativeMap.id M).positiveFamily F) F where
  map := Algebra.reindexIdentity.hom.app P
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    rfl

noncomputable def positiveComposition {Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {L : NegativeTail Ω} (k : NegativeMap M L)
    {Q : Algebra (totalFunctor Ω).Elements} (F : PositiveFamily L Q) :
    PositiveMap (h.positiveFamily (k.positiveFamily F)) ((h.comp k).positiveFamily F) where
  map := ((Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).inv.app Q)
  preserves := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro v
    change (positiveTransport (h.comp k) F.transport).f.app x v =
      (positiveTransport h (positiveTransport k F.transport)).f.app x v
    rw [positiveTransport_apply, positiveTransport_apply, positiveTransport_apply]
    apply congrArg (F.transport.f.app ((CategoryOfElements.map (h.comp k).onTail).obj x))
    apply eq_of_heq
    let v' := (eqToHom (congrArg
      (fun f => reindex f ((Algebra.reindex (totalNatTrans k.map)).obj Q).A)
      h.smaller_square.symm)).app x v
    exact (family_cast_heq
      (congrArg (fun f => reindex f Q.A) (h.comp k).smaller_square.symm) x v).trans
      (((family_cast_heq
        (congrArg (fun f => reindex f Q.A) k.smaller_square.symm)
        ((CategoryOfElements.map h.onTail).obj x) v').trans
          (family_cast_heq (congrArg
            (fun f => reindex f ((Algebra.reindex (totalNatTrans k.map)).obj Q).A)
            h.smaller_square.symm) x v)).symm)

end MinervaOrder.FutureEvidence.Refinement.NegativeMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.onChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.onChain
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.first_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.first_square
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.last_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.last_square
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.composite_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.composite_square
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveTransport
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveTransport_apply
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveFamily
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveMap
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveMap_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveMap_id
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveMap_comp
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveIdentity
/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveComposition
