import MinervaOrder.FutureEvidenceProducts
import MinervaOrder.FutureEvidenceDependentExtensionMaps

/-!
# Positive families on a product of motives

The shipped product of native algebras carries no positive family. This module
supplies one. Over a fixed negative tail, a family of positive families on the
coordinate motives assembles into a positive family on their product, and the
projections and the pairing are positive maps.

The product transport applies each coordinate transport. Its identity and
composition laws hold coordinatewise, through the pointwise readings
`PositiveTransport.identity_apply_iff` and
`PositiveTransport.composition_apply_iff`. The index changes of the two laws are
casts along equal reindexings, so each law transfers to the product by one
dependent-function comparison.

Sequencing then commutes with positive pairing. The extension of a paired body is
the pairing of the coordinate extensions, and the proof is result transport along
each projection, which is `DependentExtension.extend_map` at the positive
projection map. The binary case is the two-element instance: `PositiveFamily.prod`
with `PositiveMap.fst`, `PositiveMap.snd`, and `PositiveMap.pair`.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
  {I : Type u} {X : I → Algebra (totalFunctor Θ).Elements}

private theorem product_heq {x y : (totalFunctor Θ).Elements} (same : x = y)
    {v : (Algebra.product X).A.obj x} {w : (Algebra.product X).A.obj y}
    (coordinates : ∀ i, v i ≍ w i) : v ≍ w := by
  subst same
  exact heq_of_eq (funext fun i => eq_of_heq (coordinates i))

private theorem product_apply_heq {x y : (totalFunctor Θ).Elements} (same : x = y)
    {v : (Algebra.product X).A.obj x} {w : (Algebra.product X).A.obj y}
    (values : v ≍ w) (i : I) : v i ≍ w i := by
  subst same
  cases values
  rfl

private theorem algebra_cast_heq {K : Type u} [Category.{u} K] {P Q : Algebra K}
    (same : P = Q) (x : K) (v : P.A.obj x) : (eqToHom same : P ⟶ Q).f.app x v ≍ v := by
  subst same
  rfl

/-- The product transport applies each coordinate transport. -/
noncomputable def PositiveTransport.pi (ρ : ∀ i, PositiveTransport Θ N (X i)) :
    PositiveTransport Θ N (Algebra.product X) :=
  (Algebra.productReindex (smallerTail Θ N) X).hom ≫
    Algebra.productLift (fun i => Algebra.productProjection _ i ≫ ρ i) ≫
      (Algebra.productReindex (largerTail Θ) X).inv

theorem PositiveTransport.pi_apply (ρ : ∀ i, PositiveTransport Θ N (X i))
    (x : (tailContext Θ).Elements)
    (v : (Algebra.product X).A.obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) (i : I) :
    (PositiveTransport.pi ρ).f.app x v i = (ρ i).f.app x (v i) := rfl

/-- The identity law holds coordinatewise. -/
theorem PositiveTransport.pi_identity (F : ∀ i, PositiveFamily N (X i))
    (x : (totalFunctor Θ).Elements)
    (v : (Algebra.product X).A.obj
      ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x)) :
    (PositiveTransport.pi (fun i => (F i).transport)).f.app
      ((CategoryOfElements.map (diagonalTail Θ)).obj x) v ≍ v := by
  refine product_heq (X := X) ?_ ?_
  · exact congrArg (fun k => (CategoryOfElements.map k).obj x)
      ((diagonalTail_larger Θ).trans (diagonalTail_smaller Θ N).symm)
  · intro i
    exact (PositiveTransport.identity_apply_iff (F i).transport).mp (F i).identity x (v i)

/-- The composition law holds coordinatewise. -/
theorem PositiveTransport.pi_composition (F : ∀ i, PositiveFamily N (X i))
    (x : (chainTailContext Θ).Elements)
    (v : (Algebra.product X).A.obj
      ((CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x)) :
    (PositiveTransport.pi (fun i => (F i).transport)).f.app
        ((CategoryOfElements.map (lastTail Θ)).obj x)
        ((PositiveTransport.pi (fun i => (F i).transport)).f.app
          ((CategoryOfElements.map (firstTail Θ N)).obj x) v) =
      (PositiveTransport.pi (fun i => (F i).transport)).f.app
        ((CategoryOfElements.map (compositeTail Θ)).obj x)
        ((eqToHom (congrArg (fun k => (Algebra.reindex k).obj (Algebra.product X))
          (chainTail_lower Θ N))).f.app x v) := by
  funext i
  have arrows : (CategoryOfElements.map (compositeTail Θ ≫ smallerTail Θ N)).obj x =
      (CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x :=
    congrArg (fun k => (CategoryOfElements.map k).obj x) (chainTail_lower Θ N).symm
  have whole := algebra_cast_heq
    (congrArg (fun k => (Algebra.reindex k).obj (Algebra.product X)) (chainTail_lower Θ N)) x v
  have part := product_apply_heq (X := X) arrows whole i
  have coordinate := algebra_cast_heq
    (congrArg (fun k => (Algebra.reindex k).obj (X i)) (chainTail_lower Θ N)) x (v i)
  have moved := eq_of_heq (part.trans coordinate.symm)
  refine ((PositiveTransport.composition_apply_iff (F i).transport).mp
    (F i).composition x (v i)).trans ?_
  exact congrArg ((F i).transport.f.app ((CategoryOfElements.map (compositeTail Θ)).obj x))
    moved.symm

/-- The product of positive families over one negative tail. -/
noncomputable def PositiveFamily.pi (F : ∀ i, PositiveFamily N (X i)) :
    PositiveFamily N (Algebra.product X) where
  transport := PositiveTransport.pi (fun i => (F i).transport)
  identity := (PositiveTransport.identity_apply_iff _).mpr (PositiveTransport.pi_identity F)
  composition := (PositiveTransport.composition_apply_iff _).mpr
    (PositiveTransport.pi_composition F)

/-- Each projection is a positive map out of the product family. -/
noncomputable def PositiveMap.projection (F : ∀ i, PositiveFamily N (X i)) (i : I) :
    PositiveMap (PositiveFamily.pi F) (F i) where
  map := Algebra.productProjection X i
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    rfl

/-- Coordinate positive maps pair into a positive map into the product family. -/
noncomputable def PositiveMap.lift {Q : Algebra (totalFunctor Θ).Elements}
    {G : PositiveFamily N Q} {F : ∀ i, PositiveFamily N (X i)}
    (h : ∀ i, PositiveMap G (F i)) : PositiveMap G (PositiveFamily.pi F) where
  map := Algebra.productLift (fun i => (h i).map)
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    funext i
    exact (h i).preserves_apply x v

theorem PositiveMap.lift_projection {Q : Algebra (totalFunctor Θ).Elements}
    {G : PositiveFamily N Q} {F : ∀ i, PositiveFamily N (X i)}
    (h : ∀ i, PositiveMap G (F i)) (i : I) :
    (PositiveMap.lift h).comp (PositiveMap.projection F i) = h i :=
  PositiveMap.ext (Algebra.productLift_projection (fun j => (h j).map) i)

/-- The coordinate bodies pair into a body of the product motive. -/
def piBody (b : ∀ i, Body (X i)) : Body (Algebra.product X) where
  app x := ↾fun u i => (b i).app x u
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro u
    funext i
    exact (b i).naturality_apply f u

theorem piBody_projection (b : ∀ i, Body (X i)) (i : I) :
    mapBody (Algebra.productProjection X i) (piBody b) = b i := rfl

/-- The coordinate sections pair into a section of the product carrier. -/
def piSection (s : ∀ i, Section (X i).A) : Section (Algebra.product X).A where
  app x := ↾fun u i => (s i).app x u
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro u
    funext i
    exact (s i).naturality_apply f u

theorem piSection_projection (s : ∀ i, Section (X i).A) (i : I) :
    piSection s ≫ (Algebra.productProjection X i).f = s i := rfl

/-- Sequencing commutes with positive pairing: the extension of a paired body is the pairing
of the coordinate extensions. -/
theorem extend_pi (F : ∀ i, PositiveFamily N (X i)) (b : ∀ i, Body (X i)) :
    extend (PositiveFamily.pi F) (piBody b) = piSection (fun i => extend (F i) (b i)) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro u
  funext i
  have step : ((extend (PositiveFamily.pi F) (piBody b)).app x u) i =
      (extend (F i) (b i)).app x u :=
    congrArg (fun s : Section (X i).A => s.app x u)
      (extend_map (PositiveMap.projection F i) (piBody b))
  exact step

section Binary

variable {P Q R : Algebra (totalFunctor Θ).Elements}

/-- The index of a binary product. -/
abbrev Pair := ULift.{u} Bool

/-- The binary product of two motives. -/
noncomputable def pairMotive (P Q : Algebra (totalFunctor Θ).Elements) :
    Algebra (totalFunctor Θ).Elements :=
  Algebra.product (fun i : Pair => cond i.down P Q)

/-- The two coordinates of a binary index. -/
noncomputable def pairFamily (F : PositiveFamily N P) (G : PositiveFamily N Q) :
    ∀ i : Pair, PositiveFamily N (cond i.down P Q) :=
  fun i => Bool.rec (motive := fun t => PositiveFamily N (cond t P Q)) G F i.down

/-- The binary product of two positive families. -/
noncomputable def PositiveFamily.prod (F : PositiveFamily N P) (G : PositiveFamily N Q) :
    PositiveFamily N (pairMotive P Q) :=
  PositiveFamily.pi (pairFamily F G)

/-- The first projection is a positive map. -/
noncomputable def PositiveMap.fst (F : PositiveFamily N P) (G : PositiveFamily N Q) :
    PositiveMap (PositiveFamily.prod F G) F :=
  PositiveMap.projection (pairFamily F G) ⟨true⟩

/-- The second projection is a positive map. -/
noncomputable def PositiveMap.snd (F : PositiveFamily N P) (G : PositiveFamily N Q) :
    PositiveMap (PositiveFamily.prod F G) G :=
  PositiveMap.projection (pairFamily F G) ⟨false⟩

/-- Two positive maps out of one family pair into the binary product. -/
noncomputable def PositiveMap.pair {F : PositiveFamily N P} {G : PositiveFamily N Q}
    {H : PositiveFamily N R} (h : PositiveMap H F) (k : PositiveMap H G) :
    PositiveMap H (PositiveFamily.prod F G) :=
  PositiveMap.lift
    (fun i => Bool.rec (motive := fun t => PositiveMap H (pairFamily F G ⟨t⟩)) k h i.down)

theorem PositiveMap.pair_fst {F : PositiveFamily N P} {G : PositiveFamily N Q}
    {H : PositiveFamily N R} (h : PositiveMap H F) (k : PositiveMap H G) :
    (PositiveMap.pair h k).comp (PositiveMap.fst F G) = h :=
  PositiveMap.ext rfl

theorem PositiveMap.pair_snd {F : PositiveFamily N P} {G : PositiveFamily N Q}
    {H : PositiveFamily N R} (h : PositiveMap H F) (k : PositiveMap H G) :
    (PositiveMap.pair h k).comp (PositiveMap.snd F G) = k :=
  PositiveMap.ext rfl

/-- Two bodies pair into a body of the binary product motive. -/
noncomputable def pairBody (b : Body P) (c : Body Q) : Body (pairMotive P Q) :=
  piBody (fun i => Bool.rec (motive := fun t => Body (cond t P Q)) c b i.down)

/-- Two sections pair into a section of the binary product carrier. -/
noncomputable def pairSection (s : Section P.A) (t : Section Q.A) :
    Section (pairMotive P Q).A :=
  piSection (fun i => Bool.rec (motive := fun r => Section (cond r P Q).A) t s i.down)

/-- The binary case of the sequencing law. -/
theorem extend_prod (F : PositiveFamily N P) (G : PositiveFamily N Q) (b : Body P) (c : Body Q) :
    extend (PositiveFamily.prod F G) (pairBody b c) = pairSection (extend F b) (extend G c) := by
  refine (extend_pi (pairFamily F G) _).trans (congrArg piSection ?_)
  funext i
  obtain ⟨t⟩ := i
  cases t <;> rfl

/-- The first coordinate of the paired extension is the first extension. -/
theorem extend_prod_fst (F : PositiveFamily N P) (G : PositiveFamily N Q)
    (b : Body P) (c : Body Q) :
    extend (PositiveFamily.prod F G) (pairBody b c) ≫ (PositiveMap.fst F G).map.f = extend F b :=
  extend_map (PositiveMap.fst F G) (pairBody b c)

/-- The second coordinate of the paired extension is the second extension. -/
theorem extend_prod_snd (F : PositiveFamily N P) (G : PositiveFamily N Q)
    (b : Body P) (c : Body Q) :
    extend (PositiveFamily.prod F G) (pairBody b c) ≫ (PositiveMap.snd F G).map.f = extend G c :=
  extend_map (PositiveMap.snd F G) (pairBody b c)

end Binary

end MinervaOrder.FutureEvidence.Refinement


/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi_identity

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveTransport.pi_composition

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveFamily.pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveFamily.pi

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.lift

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.lift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.lift_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.piBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.piBody

/-- info: 'MinervaOrder.FutureEvidence.Refinement.piBody_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.piBody_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.piSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.piSection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.piSection_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.piSection_projection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.extend_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.extend_pi

/-- info: 'MinervaOrder.FutureEvidence.Refinement.Pair' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.Pair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.pairMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.pairMotive

/-- info: 'MinervaOrder.FutureEvidence.Refinement.pairFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.pairFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveFamily.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveFamily.prod

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.fst

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.snd

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.pair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.pair_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.pair_fst

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.pair_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.pair_snd

/-- info: 'MinervaOrder.FutureEvidence.Refinement.pairBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.pairBody

/-- info: 'MinervaOrder.FutureEvidence.Refinement.pairSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.pairSection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.extend_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.extend_prod

/-- info: 'MinervaOrder.FutureEvidence.Refinement.extend_prod_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.extend_prod_fst

/-- info: 'MinervaOrder.FutureEvidence.Refinement.extend_prod_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.extend_prod_snd
