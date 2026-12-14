import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# Dependent negative comprehension

The extended context carries the negative laws. Its fixed comprehension
projection must preserve restriction, including the actual dependent index.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}

def negativeComprehension (D : (totalFunctor Θ).Elements ⥤ Type u) :
    (FutureEvidence.diagram A).Elements ⥤ Type u :=
  totalFunctor (flattenElements Θ ⋙ D)

/-- The projection is fixed by the dependent carrier, not chosen by the capability. -/
structure NegativeFamily (N : NegativeTail Θ)
    (D : (totalFunctor Θ).Elements ⥤ Type u) where
  tail : NegativeTail (negativeComprehension D)
  preserves :
    Functor.whiskerLeft (CategoryOfElements.map (upperProjection A))
        (totalProjection (flattenElements Θ ⋙ D)) ≫ N.restriction =
      tail.restriction ≫
        Functor.whiskerLeft (CategoryOfElements.map (lowerProjection A))
          (totalProjection (flattenElements Θ ⋙ D))

namespace NegativeFamily

variable {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}
  (F : NegativeFamily N D)

def projection : NegativeMap F.tail N where
  map := totalProjection (flattenElements Θ ⋙ D)
  preserves := F.preserves

theorem restriction_projection (x : (diagram A).Elements)
    (δ : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : D.obj ⟨x.1, ⟨x.2.upper, δ⟩⟩) :
    (F.tail.restriction.app x ⟨δ, v⟩).1 = N.restriction.app x δ :=
  (congrArg (fun f => f.app x ⟨δ, v⟩) F.preserves).symm

def restrictArgument (x : (diagram A).Elements)
    (δ : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : D.obj ⟨x.1, ⟨x.2.upper, δ⟩⟩) :
    D.obj ⟨x.1, ⟨x.2.lower, N.restriction.app x δ⟩⟩ :=
  cast (congrArg (fun d => D.obj ⟨x.1, ⟨x.2.lower, d⟩⟩)
    (F.restriction_projection x δ v)) (F.tail.restriction.app x ⟨δ, v⟩).2

theorem restrictArgument_heq (x : (diagram A).Elements)
    (δ : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : D.obj ⟨x.1, ⟨x.2.upper, δ⟩⟩) :
    F.restrictArgument x δ v ≍ (F.tail.restriction.app x ⟨δ, v⟩).2 :=
  cast_heq _ _

theorem restriction_pair (x : (diagram A).Elements)
    (δ : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : D.obj ⟨x.1, ⟨x.2.upper, δ⟩⟩) :
    F.tail.restriction.app x ⟨δ, v⟩ =
      ⟨N.restriction.app x δ, F.restrictArgument x δ v⟩ :=
  Sigma.ext (F.restriction_projection x δ v) (F.restrictArgument_heq x δ v).symm

theorem restrictArgument_identity (c : C) (R : Behavior A c)
    (δ : Θ.obj ⟨c, R⟩) (v : D.obj ⟨c, ⟨R, δ⟩⟩) :
    F.restrictArgument ⟨c, ⟨R, R, .refl R⟩⟩ δ v ≍ v := by
  exact (F.restrictArgument_heq ⟨c, ⟨R, R, .refl R⟩⟩ δ v).trans
    (Sigma.mk.inj (F.tail.identity c R ⟨δ, v⟩)).2

set_option backward.isDefEq.respectTransparency false in
theorem restrictArgument_composition (c : C) (p : Chain A c)
    (δ : Θ.obj ⟨c, p.last⟩) (v : D.obj ⟨c, ⟨p.last, δ⟩⟩) :
    F.restrictArgument ⟨c, ⟨p.first, p.middle, p.firstIncluded⟩⟩
        (N.restriction.app ⟨c, ⟨p.middle, p.last, p.lastIncluded⟩⟩ δ)
        (F.restrictArgument ⟨c, ⟨p.middle, p.last, p.lastIncluded⟩⟩ δ v) ≍
      F.restrictArgument ⟨c, ⟨p.first, p.last,
        p.firstIncluded.trans p.lastIncluded⟩⟩ δ v := by
  have law := F.tail.composition c p ⟨δ, v⟩
  rw [F.restriction_pair ⟨c, ⟨p.middle, p.last, p.lastIncluded⟩⟩ δ v,
    F.restriction_pair ⟨c, ⟨p.first, p.middle, p.firstIncluded⟩⟩,
    F.restriction_pair ⟨c, ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩⟩] at law
  exact (Sigma.mk.inj law).2

private theorem mappedArgument_heq {E : C ⥤ Type u} (B : E.Elements ⥤ Type u)
    {c d : C} {a : E.obj c} {b b' : E.obj d} (f : c ⟶ d)
    (h : E.map f a = b) (h' : E.map f a = b') (v : B.obj ⟨c, a⟩) :
    B.map (CategoryOfElements.homMk ⟨c, a⟩ ⟨d, b⟩ f h) v ≍
      B.map (CategoryOfElements.homMk ⟨c, a⟩ ⟨d, b'⟩ f h') v := by
  subst b
  subst b'
  rfl

set_option backward.isDefEq.respectTransparency false in
def restriction : reindex (largerTail Θ) D ⟶ reindex (smallerTail Θ N) D where
  app x := ↾fun v => F.restrictArgument ⟨x.1, x.2.1⟩ x.2.2 v
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro v
    rcases x with ⟨c, p, δ⟩
    rcases y with ⟨d, q, ε⟩
    rcases f with ⟨f, h⟩
    change c ⟶ d at f
    have hp := congrArg Sigma.fst h
    change (diagram A).map f p = q at hp
    subst q
    have hd := eq_of_heq (Sigma.mk.inj h).2
    change (reindex (upperProjection A) Θ).map
      (CategoryOfElements.homMk ⟨c, p⟩ ⟨d, (diagram A).map f p⟩ f rfl) δ = ε at hd
    subst ε
    have law := F.tail.restriction.naturality_apply
      (CategoryOfElements.homMk ⟨c, p⟩ ⟨d, (diagram A).map f p⟩ f rfl) ⟨δ, v⟩
    rw [F.restriction_pair ⟨c, p⟩ δ v] at law
    dsimp [negativeComprehension, reindex, totalFunctor] at law
    erw [F.restriction_pair] at law
    apply eq_of_heq
    have components := (Sigma.mk.inj law).2
    exact components.trans (mappedArgument_heq D f _ _ _)

theorem restriction_apply (x : (tailContext Θ).Elements)
    (v : D.obj ((CategoryOfElements.map (largerTail Θ)).obj x)) :
    F.restriction.app x v = F.restrictArgument ⟨x.1, x.2.1⟩ x.2.2 v := rfl

theorem restrictArgument_naturality {x y : (tailContext Θ).Elements} (f : x ⟶ y)
    (v : D.obj ((CategoryOfElements.map (largerTail Θ)).obj x)) :
    F.restrictArgument ⟨y.1, y.2.1⟩ y.2.2
        (D.map ((CategoryOfElements.map (largerTail Θ)).map f) v) =
      D.map ((CategoryOfElements.map (smallerTail Θ N)).map f)
        (F.restrictArgument ⟨x.1, x.2.1⟩ x.2.2 v) :=
  F.restriction.naturality_apply f v

set_option backward.isDefEq.respectTransparency false in
/-- A bound-dependent negative tail may be appended without depending on the preceding payload. -/
def ofTail {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) (M : NegativeTail Ψ) :
    NegativeFamily N (reindex (totalProjection Θ) Ψ) where
  tail := {
    restriction := {
      app x := ↾fun v => ⟨N.restriction.app x v.1, M.restriction.app x v.2⟩
      naturality x y f := by
        apply ConcreteCategory.hom_ext
        intro v
        change (Σ _ : Θ.obj ⟨x.1, x.2.upper⟩, Ψ.obj ⟨x.1, x.2.upper⟩) at v
        refine Sigma.ext ?_ ?_
        · exact N.restriction.naturality_apply f v.1
        · change M.restriction.app y ((reindex (upperProjection A) Ψ).map f v.2) ≍
            (reindex (lowerProjection A) Ψ).map f (M.restriction.app x v.2)
          exact heq_of_eq (M.restriction.naturality_apply f v.2) }
    identity c R v := Sigma.ext (N.identity c R v.1) (heq_of_eq (M.identity c R v.2))
    composition c p v :=
      Sigma.ext (N.composition c p v.1) (heq_of_eq (M.composition c p v.2)) }
  preserves := by ext x v; rfl

def secondProjection {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) (M : NegativeTail Ψ) : NegativeMap (ofTail N M).tail M where
  map := { app _ := ↾fun v => v.2, naturality _ _ _ := rfl }
  preserves := by ext x v; rfl

theorem ofTail_restrictArgument {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    (N : NegativeTail Θ) (M : NegativeTail Ψ) (x : (diagram A).Elements)
    (δ : Θ.obj ⟨x.1, x.2.upper⟩) (v : Ψ.obj ⟨x.1, x.2.upper⟩) :
    (ofTail N M).restrictArgument x δ v = M.restriction.app x v :=
  eq_of_heq ((ofTail N M).restrictArgument_heq x δ v)

def constant (N : NegativeTail Θ) (B : C ⥤ Type u) :
    NegativeFamily N (CategoryOfElements.π (totalFunctor Θ) ⋙ B) :=
  ofTail N (NegativeTail.constant B)

theorem constant_restrictArgument (N : NegativeTail Θ) (B : C ⥤ Type u)
    (x : (diagram A).Elements) (δ : Θ.obj ⟨x.1, x.2.upper⟩) (v : B.obj x.1) :
    (constant N B).restrictArgument x δ v = v :=
  ofTail_restrictArgument N (NegativeTail.constant B) x δ v

open DependentExtension

theorem singleton_projection :
    TailSubstitution.onSingleton F.projection ≫ unitLift Θ =
      unitLift (negativeComprehension D) ≫ totalNatTrans F.projection.map := rfl

theorem chosen_projection :
    bodyIndex (negativeComprehension D) F.tail ≫ TailSubstitution.onSingleton F.projection =
      TailSubstitution.onWitnesses F.projection ≫ bodyIndex Θ N :=
  TailSubstitution.bodyIndex_square F.projection

theorem extend_projection {P : Algebra (totalFunctor Θ).Elements}
    (G : PositiveFamily N P) (b : Body P) :
    extend (F.projection.positiveFamily G) (TailSubstitution.body F.projection b) =
      (extend G b).precompose (CategoryOfElements.map (totalNatTrans F.projection.map)) :=
  TailSubstitution.extend_pull F.projection G b

end NegativeFamily
end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.negativeComprehension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.negativeComprehension

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_heq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_heq

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction_pair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_identity

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_composition

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restriction_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.ofTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.ofTail

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.secondProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.secondProjection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.ofTail_restrictArgument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.ofTail_restrictArgument

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.constant

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.constant_restrictArgument' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.constant_restrictArgument

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.singleton_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.singleton_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.chosen_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.chosen_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.restrictArgument_naturality
