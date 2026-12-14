import MinervaOrder.FutureEvidencePositiveFamily

/-!
# Positive value families over negative contexts

Value transport preserves the actual dependent index. It carries no algebra
action and does not make its positive extension a negative trailing context.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}

abbrev PositiveValueTransport (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) :=
  reindex (smallerTail Θ N) D ⟶ reindex (largerTail Θ) D

def PositiveValueTransport.pull (ρ : PositiveValueTransport N D)
    {X : C ⥤ Type u} (f : X ⟶ tailContext Θ) :
    reindex (f ≫ smallerTail Θ N) D ⟶ reindex (f ≫ largerTail Θ) D :=
  Functor.whiskerLeft (CategoryOfElements.map f) ρ

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst Y
  rfl

theorem PositiveValueTransport.identity_apply_iff (ρ : PositiveValueTransport N D) :
    (ρ.pull (diagonalTail Θ) = eqToHom (congrArg (fun f => reindex f D)
      ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm))) ↔
    ∀ (x : (totalFunctor Θ).Elements)
      (v : D.obj ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x)),
      ρ.app ((CategoryOfElements.map (diagonalTail Θ)).obj x) v ≍ v := by
  let same := congrArg (fun f => reindex f D)
    ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm)
  constructor
  · intro h x v
    exact (heq_of_eq (congrArg (fun k => k.app x v) h)).trans (family_cast_heq same x v)
  · intro h
    ext x v
    exact eq_of_heq ((h x v).trans (family_cast_heq same x v).symm)

theorem PositiveValueTransport.composition_apply_iff (ρ : PositiveValueTransport N D) :
    (ρ.pull (firstTail Θ N) ≫
        eqToHom (congrArg (fun f => reindex f D) (chainTail_middle Θ N)) ≫
          ρ.pull (lastTail Θ) =
      eqToHom (congrArg (fun f => reindex f D) (chainTail_lower Θ N)) ≫
        ρ.pull (compositeTail Θ) ≫
          eqToHom (congrArg (fun f => reindex f D) (chainTail_upper Θ).symm)) ↔
    ∀ (x : (chainTailContext Θ).Elements)
      (v : D.obj ((CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x)),
      ρ.app ((CategoryOfElements.map (lastTail Θ)).obj x)
          (ρ.app ((CategoryOfElements.map (firstTail Θ N)).obj x) v) =
        ρ.app ((CategoryOfElements.map (compositeTail Θ)).obj x)
          ((eqToHom (congrArg (fun f => reindex f D) (chainTail_lower Θ N))).app x v) := by
  have middle (x : (chainTailContext Θ).Elements)
      (v : D.obj ((CategoryOfElements.map (firstTail Θ N ≫ largerTail Θ)).obj x)) :
      (eqToHom (congrArg (fun f => reindex f D) (chainTail_middle Θ N))).app x v = v :=
    eq_of_heq (family_cast_heq
      (congrArg (fun f => reindex f D) (chainTail_middle Θ N)) x v)
  have upper (x : (chainTailContext Θ).Elements)
      (v : D.obj ((CategoryOfElements.map (compositeTail Θ ≫ largerTail Θ)).obj x)) :
      (eqToHom (congrArg (fun f => reindex f D) (chainTail_upper Θ).symm)).app x v = v :=
    eq_of_heq (family_cast_heq
      (congrArg (fun f => reindex f D) (chainTail_upper Θ).symm) x v)
  constructor
  · intro h x v
    have law := congrArg (fun k => k.app x v) h
    simp only [NatTrans.comp_app, types_comp_apply] at law
    rw [middle, upper] at law
    exact law
  · intro h
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro v
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [middle, upper]
    exact h x v

structure PositiveValueFamily (N : NegativeTail Θ) (D : (totalFunctor Θ).Elements ⥤ Type u) where
  transport : PositiveValueTransport N D
  identity : transport.pull (diagonalTail Θ) = eqToHom (congrArg (fun f => reindex f D)
    ((diagonalTail_smaller Θ N).trans (diagonalTail_larger Θ).symm))
  composition :
    transport.pull (firstTail Θ N) ≫
        eqToHom (congrArg (fun f => reindex f D) (chainTail_middle Θ N)) ≫
          transport.pull (lastTail Θ) =
      eqToHom (congrArg (fun f => reindex f D) (chainTail_lower Θ N)) ≫
        transport.pull (compositeTail Θ) ≫
          eqToHom (congrArg (fun f => reindex f D) (chainTail_upper Θ).symm)

private theorem reindex_cast {K E : C ⥤ Type u} {f g : K ⟶ E} (same : f = g)
    (P : Algebra E.Elements) :
    (eqToHom (congrArg (fun k => (Algebra.reindex k).obj P) same)).f =
      eqToHom (congrArg (fun k => reindex k P.A) same) := by
  subst g
  rfl

def PositiveFamily.toValue {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    PositiveValueFamily N P.A where
  transport := F.transport.f
  identity := (PositiveValueTransport.identity_apply_iff _).mpr
    ((PositiveTransport.identity_apply_iff _).mp F.identity)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x v
    have law := (PositiveTransport.composition_apply_iff _).mp F.composition x v
    rw [reindex_cast (chainTail_lower Θ N)] at law
    exact law

def PositiveValueFamily.constant (N : NegativeTail Θ) (B : C ⥤ Type u) :
    PositiveValueFamily N (CategoryOfElements.π (totalFunctor Θ) ⋙ B) where
  transport := { app _ := 𝟙 _, naturality _ _ _ := rfl }
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x v
    exact eq_of_heq (family_cast_heq
      (congrArg (fun f => reindex f (CategoryOfElements.π (totalFunctor Θ) ⋙ B))
        (chainTail_lower Θ N)) x v).symm

structure PositiveValueMap {E : (totalFunctor Θ).Elements ⥤ Type u}
    (F : PositiveValueFamily N D) (G : PositiveValueFamily N E) where
  map : D ⟶ E
  preserves : Functor.whiskerLeft (CategoryOfElements.map (smallerTail Θ N)) map ≫ G.transport =
    F.transport ≫ Functor.whiskerLeft (CategoryOfElements.map (largerTail Θ)) map

@[ext]
theorem PositiveValueMap.ext {E : (totalFunctor Θ).Elements ⥤ Type u}
    {F : PositiveValueFamily N D} {G : PositiveValueFamily N E}
    {h k : PositiveValueMap F G} (same : h.map = k.map) : h = k := by
  cases h
  cases k
  cases same
  rfl

theorem PositiveValueMap.preserves_apply {E : (totalFunctor Θ).Elements ⥤ Type u}
    {F : PositiveValueFamily N D} {G : PositiveValueFamily N E} (h : PositiveValueMap F G)
    (x : (tailContext Θ).Elements) (v : D.obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    G.transport.app x (h.map.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) v) =
      h.map.app ((CategoryOfElements.map (largerTail Θ)).obj x) (F.transport.app x v) :=
  congrArg (fun k => k.app x v) h.preserves

def PositiveValueMap.id (F : PositiveValueFamily N D) : PositiveValueMap F F where
  map := 𝟙 D
  preserves := by ext x v; rfl

def PositiveValueMap.comp {E B : (totalFunctor Θ).Elements ⥤ Type u}
    {F : PositiveValueFamily N D} {G : PositiveValueFamily N E} {H : PositiveValueFamily N B}
    (h : PositiveValueMap F G) (k : PositiveValueMap G H) : PositiveValueMap F H where
  map := h.map ≫ k.map
  preserves := by
    ext x v
    exact (k.preserves_apply x (h.map.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) v)).trans
      (congrArg (k.map.app ((CategoryOfElements.map (largerTail Θ)).obj x)) (h.preserves_apply x v))

def PositiveMap.toValue {P Q : Algebra (totalFunctor Θ).Elements}
    {F : PositiveFamily N P} {G : PositiveFamily N Q} (h : PositiveMap F G) :
    PositiveValueMap F.toValue G.toValue where
  map := h.map.f
  preserves := congrArg (fun k => k.f) h.preserves

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.pull

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.identity_apply_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.identity_apply_iff

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.composition_apply_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueTransport.composition_apply_iff

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveFamily.toValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveFamily.toValue

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueFamily.constant

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.preserves_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.preserves_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.toValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.toValue

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveValueMap.ext
