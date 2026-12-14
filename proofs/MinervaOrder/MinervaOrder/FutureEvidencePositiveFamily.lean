import MinervaOrder.FutureEvidenceNegativeTail

/-!
# Positive families with native algebra transport

The equations use the checked algebra reindexing comparisons. In particular,
the composition source contains the twice-restricted dependent tail.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

noncomputable def PositiveTransport.pull (ρ : PositiveTransport Θ N P)
    {X : C ⥤ Type u} (f : X ⟶ tailContext Θ) :
    (Algebra.reindex (f ≫ smallerTail Θ N)).obj P ⟶
      (Algebra.reindex (f ≫ largerTail Θ)).obj P :=
  (Algebra.reindexComposition f (smallerTail Θ N)).hom.app P ≫
    (Algebra.reindex f).map ρ ≫
      (Algebra.reindexComposition f (largerTail Θ)).inv.app P

theorem PositiveTransport.pull_apply (ρ : PositiveTransport Θ N P)
    {X : C ⥤ Type u} (f : X ⟶ tailContext Θ) (x : X.Elements)
    (v : P.A.obj ((CategoryOfElements.map (f ≫ smallerTail Θ N)).obj x)) :
    (ρ.pull f).f.app x v = ρ.f.app ((CategoryOfElements.map f).obj x) v := rfl

private theorem eqToHom_heq {X Y : Algebra C} (h : X = Y) (x : C) (v : X.A.obj x) :
    (eqToHom h : X ⟶ Y).f.app x v ≍ v := by
  subst h
  rfl

theorem PositiveTransport.identity_apply_iff (ρ : PositiveTransport Θ N P) :
    (ρ.pull (diagonalTail Θ) =
      eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
        ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm))) ↔
    ∀ (x : (totalFunctor Θ).Elements)
      (v : P.A.obj ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x)),
      ρ.f.app ((CategoryOfElements.map (diagonalTail Θ)).obj x) v ≍ v := by
  let same := congrArg (fun f => (Algebra.reindex f).obj P)
    ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm)
  constructor
  · intro h x v
    have law := congrArg (fun f => f.f.app x v) h
    exact (heq_of_eq law).trans (eqToHom_heq same x v)
  · intro h
    apply Monad.Algebra.Hom.ext
    ext x v
    exact eq_of_heq ((h x v).trans (eqToHom_heq same x v).symm)

theorem PositiveTransport.composition_apply_iff (ρ : PositiveTransport Θ N P) :
    (ρ.pull (firstTail Θ N) ≫
        eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_middle Θ N)) ≫
          ρ.pull (lastTail Θ) =
      eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_lower Θ N)) ≫
        ρ.pull (compositeTail Θ) ≫
          eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_upper Θ).symm)) ↔
    ∀ (x : (chainTailContext Θ).Elements)
      (v : P.A.obj ((CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x)),
      ρ.f.app ((CategoryOfElements.map (lastTail Θ)).obj x)
          (ρ.f.app ((CategoryOfElements.map (firstTail Θ N)).obj x) v) =
        ρ.f.app ((CategoryOfElements.map (compositeTail Θ)).obj x)
          ((eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
            (chainTail_lower Θ N))).f.app x v) := by
  have middle (x : (chainTailContext Θ).Elements)
      (v : P.A.obj ((CategoryOfElements.map (firstTail Θ N ≫ largerTail Θ)).obj x)) :
      (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
        (chainTail_middle Θ N))).f.app x v = v :=
    eq_of_heq (eqToHom_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_middle Θ N)) x v)
  have upper (x : (chainTailContext Θ).Elements)
      (v : P.A.obj ((CategoryOfElements.map (compositeTail Θ ≫ largerTail Θ)).obj x)) :
      (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
        (chainTail_upper Θ).symm)).f.app x v = v :=
    eq_of_heq (eqToHom_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_upper Θ).symm) x v)
  constructor
  · intro h x v
    have law := congrArg (fun f => f.f.app x v) h
    simp only [Monad.Algebra.comp_f, NatTrans.comp_app, types_comp_apply] at law
    rw [middle, upper] at law
    exact law
  · intro h
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro v
    simp only [Monad.Algebra.comp_f, NatTrans.comp_app, types_comp_apply]
    rw [middle, upper]
    exact h x v

/-- Refinement laws concern full algebra maps, with canonical dependent index changes. -/
structure PositiveFamily (N : NegativeTail Θ) (P : Algebra (totalFunctor Θ).Elements) where
  transport : PositiveTransport Θ N P
  identity : transport.pull (diagonalTail Θ) =
    eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
      ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm))
  composition :
    transport.pull (firstTail Θ N) ≫
        eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_middle Θ N)) ≫
          transport.pull (lastTail Θ) =
      eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_lower Θ N)) ≫
        transport.pull (compositeTail Θ) ≫
          eqToHom (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_upper Θ).symm)

theorem PositiveFamily.action (F : PositiveFamily N P) (x : (tailContext Θ).Elements)
    (R : Behavior ((Algebra.reindex (smallerTail Θ N)).obj P).A x) :
    F.transport.f.app x (((Algebra.reindex (smallerTail Θ N)).obj P).a.app x R) =
      ((Algebra.reindex (largerTail Θ)).obj P).a.app x (R.map F.transport.f) :=
  Algebra.hom_action F.transport x R

/-- Algebraicity and preservation of the chosen positive transport are separate obligations. -/
structure PositiveMap {Q : Algebra (totalFunctor Θ).Elements}
    (F : PositiveFamily N P) (G : PositiveFamily N Q) where
  map : P ⟶ Q
  preserves : (Algebra.reindex (smallerTail Θ N)).map map ≫ G.transport =
    F.transport ≫ (Algebra.reindex (largerTail Θ)).map map

@[ext]
theorem PositiveMap.ext {Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q}
    {h k : PositiveMap F G} (same : h.map = k.map) : h = k := by
  cases h
  cases k
  cases same
  rfl

theorem PositiveMap.preserves_apply {Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} (h : PositiveMap F G)
    (x : (tailContext Θ).Elements)
    (v : P.A.obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    G.transport.f.app x (h.map.f.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) v) =
      h.map.f.app ((CategoryOfElements.map (largerTail Θ)).obj x) (F.transport.f.app x v) :=
  congrArg (fun f => f.f.app x v) h.preserves

noncomputable def PositiveMap.id (F : PositiveFamily N P) : PositiveMap F F where
  map := 𝟙 P
  preserves := by simp

noncomputable def PositiveMap.comp {Q T : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} {H : PositiveFamily N T}
    (h : PositiveMap F G) (k : PositiveMap G H) : PositiveMap F H where
  map := h.map ≫ k.map
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    exact (k.preserves_apply x
      (h.map.f.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) v)).trans
        (congrArg (k.map.f.app ((CategoryOfElements.map (largerTail Θ)).obj x))
          (h.preserves_apply x v))

def baseProjection (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) :
    totalFunctor Θ ⟶ (Functor.const C).obj PUnit where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

noncomputable def constantMotive (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)
    (Q : Algebra ((Functor.const C).obj PUnit).Elements) : Algebra (totalFunctor Θ).Elements :=
  (Algebra.reindex (baseProjection Θ)).obj Q

noncomputable def constantTransport (N : NegativeTail Θ)
    (Q : Algebra ((Functor.const C).obj PUnit).Elements) :
    PositiveTransport Θ N (constantMotive Θ Q) :=
  (Algebra.reindexComposition (smallerTail Θ N) (baseProjection Θ)).inv.app Q ≫
    (Algebra.reindexComposition (largerTail Θ) (baseProjection Θ)).hom.app Q

theorem constantTransport_apply (N : NegativeTail Θ)
    (Q : Algebra ((Functor.const C).obj PUnit).Elements) (x : (tailContext Θ).Elements)
    (v : Q.A.obj ⟨x.1, PUnit.unit⟩) : (constantTransport N Q).f.app x v = v := rfl

private theorem eqToHom_f {X Y : Algebra C} (h : X = Y) :
    (eqToHom h : X ⟶ Y).f = eqToHom (congrArg Monad.Algebra.A h) := by
  subst h
  rfl

/-- Constants preserve their base algebra and use identity positive transport. -/
noncomputable def PositiveFamily.constant (N : NegativeTail Θ)
    (Q : Algebra ((Functor.const C).obj PUnit).Elements) :
    PositiveFamily N (constantMotive Θ Q) where
  transport := constantTransport N Q
  identity := by
    apply Monad.Algebra.Hom.ext
    ext x v
    rw [eqToHom_f, eqToHom_app]
    rfl
  composition := by
    apply Monad.Algebra.Hom.ext
    ext x v
    simp only [Monad.Algebra.comp_f, NatTrans.comp_app,
      eqToHom_f, eqToHom_app]
    rfl

noncomputable def PositiveMap.constant (N : NegativeTail Θ)
    {Q T : Algebra ((Functor.const C).obj PUnit).Elements} (h : Q ⟶ T) :
    PositiveMap (PositiveFamily.constant N Q) (PositiveFamily.constant N T) where
  map := (Algebra.reindex (baseProjection Θ)).map h
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    rfl

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pull

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pull_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pull_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveFamily.action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveFamily.action

/-- info: 'MinervaOrder.FutureEvidence.Refinement.baseProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.baseProjection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.constantMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.constantMotive

/-- info: 'MinervaOrder.FutureEvidence.Refinement.constantTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.constantTransport

/-- info: 'MinervaOrder.FutureEvidence.Refinement.constantTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.constantTransport_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveFamily.constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveFamily.constant

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.preserves_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.preserves_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.constant

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.identity_apply_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.identity_apply_iff

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.composition_apply_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.composition_apply_iff

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.ext
