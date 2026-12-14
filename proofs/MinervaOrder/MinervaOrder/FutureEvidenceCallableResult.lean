import MinervaOrder.FutureEvidenceNegativeProduct
import MinervaOrder.FutureEvidencePositiveProduct
import MinervaOrder.FutureEvidencePositiveFree
import MinervaOrder.RestrictedEvidenceDependentSupport

/-!
# Correlated observations of native dependent callables

Each result retains the actual argument, a payload observed from that call,
and a dependent value indexed by that payload.
-/

namespace MinervaOrder.FutureEvidence.CallableResult

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  (D : (totalFunctor Θ).Elements ⥤ Type u)
  (B : ((Functor.const C).obj PUnit).Elements ⥤ Type u)

noncomputable def resultAlgebra : Algebra (totalFunctor D).Elements :=
  (Algebra.reindex (totalProjection D ≫ baseProjection Θ)).obj (monad.free.obj B)

noncomputable def functionAlgebra : Algebra (totalFunctor Θ).Elements :=
  (Algebra.dependentProduct (totalProjection D)).obj (resultAlgebra D B)

noncomputable abbrev context : C ⥤ Type u :=
  totalFunctor (negativeComprehension (functionAlgebra D B).A)

noncomputable def projection : context D B ⟶ totalFunctor Θ :=
  totalNatTrans (totalProjection (flattenElements Θ ⋙ (functionAlgebra D B).A))

noncomputable def arguments : (context D B).Elements ⥤ Type u :=
  CategoryOfElements.map (projection D B) ⋙ D

noncomputable def argumentIndex : totalFunctor (arguments D B) ⟶ totalFunctor D where
  app _ := ↾fun x => ⟨(projection D B).app _ x.1, x.2⟩
  naturality _ _ _ := rfl

def world : C ⥤ ((Functor.const C).obj PUnit).Elements where
  obj c := ⟨c, PUnit.unit⟩
  map f := CategoryOfElements.homMk _ _ f rfl
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def payloadBase :
    (totalFunctor (arguments D B)).Elements ⥤ ((Functor.const C).obj PUnit).Elements :=
  CategoryOfElements.π _ ⋙ world

noncomputable def evaluate (x : (totalFunctor (arguments D B)).Elements) :
    Behavior B ⟨x.1, PUnit.unit⟩ :=
  (Algebra.dependentProductEvaluation (totalProjection D) (resultAlgebra D B).A).app
    ((CategoryOfElements.map (argumentIndex D B)).obj x) x.2.1.2.2

theorem evaluate_map {x y : (totalFunctor (arguments D B)).Elements} (f : x ⟶ y) :
    evaluate D B y = (evaluate D B x).restrict ((world (C := C)).map f.val) := by
  rcases x with ⟨c, x⟩
  rcases y with ⟨d, y⟩
  rcases f with ⟨f, same⟩
  change c ⟶ d at f
  change (totalFunctor (arguments D B)).map f x = y at same
  change evaluate D B ⟨d, y⟩ = (evaluate D B ⟨c, x⟩).restrict (world.map f)
  subst y
  let k : (totalFunctor D).Elements :=
    ⟨c, (argumentIndex D B).app c x⟩
  let l : (totalFunctor D).Elements :=
    ⟨d, (totalFunctor D).map f ((argumentIndex D B).app c x)⟩
  exact (Algebra.dependentProductEvaluation (totalProjection D) (resultAlgebra D B).A).naturality_apply
    (CategoryOfElements.homMk k l f rfl) x.1.2.2

set_option backward.isDefEq.respectTransparency false in
noncomputable def observed : Computation (payloadBase D B ⋙ B) where
  app x := (evaluate D B x).app (𝟙 _)
  transport := by
    intro x y f p member
    change B.map ((world (C := C)).map f.val) p ∈ (evaluate D B y).app (𝟙 _)
    rw [evaluate_map D B f]
    change B.map (world.map f.val) p ∈ (evaluate D B x).app (world.map f.val ≫ 𝟙 _)
    rw [Category.comp_id]
    have moved := (evaluate D B x).transport (𝟙 _) ((world (C := C)).map f.val) member
    convert moved using 1 <;> simp only [Category.id_comp]
    rfl

variable (Z : B.Elements ⥤ Type u)

noncomputable def payloadResults : (totalFunctor (arguments D B)).Elements ⥤ Type u :=
  (observed D B).dependentSupport (payloadBase D B) Z

noncomputable def family : (context D B).Elements ⥤ Type u :=
  totalFunctor (flattenElements (arguments D B) ⋙ payloadResults D B Z)

noncomputable def pack {x : (context D B).Elements} (a : (arguments D B).obj x)
    (p : B.obj ⟨x.1, PUnit.unit⟩)
    (member : p ∈ (evaluate D B ⟨x.1, ⟨x.2, a⟩⟩).app (𝟙 _))
    (value : Z.obj ⟨⟨x.1, PUnit.unit⟩, p⟩) : (family D B Z).obj x :=
  ⟨a, ⟨⟨p, member⟩, value⟩⟩

variable {N : NegativeTail Θ} (F : PositiveValueFamily N D)

noncomputable def negative : NegativeFamily N (functionAlgebra D B).A :=
  F.negativeProduct (NegativeResultFamily.constant F (monad.free.obj B))

set_option backward.isDefEq.respectTransparency false in
theorem evaluate_refinement
    (x : (tailContext (negativeComprehension (functionAlgebra D B).A)).Elements)
    (a : (arguments D B).obj
      ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).obj x)) :
    evaluate D B ⟨x.1, ⟨(smallerTail _ (negative D B F).tail).app x.1 x.2, a⟩⟩ =
      evaluate D B ⟨x.1, ⟨(largerTail _).app x.1 x.2,
        F.transport.app ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩ a⟩⟩ := by
  let y : (positiveContext N D).Elements := ⟨x.1, ⟨⟨x.2.1, x.2.2.1⟩, a⟩⟩
  have law := F.negativeProductTransport_evaluation
    (NegativeResultFamily.constant F (monad.free.obj B)).transport y x.2.2.2
  rw [Algebra.dependentFamilyEquiv_apply] at law
  have arrow : FunctorToTypesFuturePullback.mapArrow F.target_projection.symm
      (𝟙 ((CategoryOfElements.map (positiveProjection N D)).obj y)) = 𝟙 _ :=
    Subtype.ext rfl
  rw [arrow] at law
  simp only [CategoryTheory.Functor.map_id] at law
  convert law using 1 <;> rfl

private theorem result_ext {x : (context D B).Elements} {r s : (family D B Z).obj x}
    (argument : r.1 = s.1) (payload : r.2.1.val = s.2.1.val) (value : r.2.2 ≍ s.2.2) :
    r = s := by
  rcases r with ⟨a, ⟨⟨p, hp⟩, z⟩⟩
  rcases s with ⟨a', ⟨⟨p', hp'⟩, z'⟩⟩
  dsimp at argument payload value
  subst a'
  subst p'
  cases value
  rfl

private theorem result_heq {x y : (context D B).Elements} (same : x = y)
    {r : (family D B Z).obj x} {s : (family D B Z).obj y}
    (argument : r.1 ≍ s.1) (payload : r.2.1.val ≍ s.2.1.val) (value : r.2.2 ≍ s.2.2) :
    r ≍ s := by
  subst y
  exact heq_of_eq (result_ext D B Z (eq_of_heq argument) (eq_of_heq payload) value)

set_option backward.isDefEq.respectTransparency false in
noncomputable def transport : PositiveValueTransport (negative D B F).tail (family D B Z) where
  app x := ↾fun r => pack D B Z
    (F.transport.app ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩ r.1) r.2.1.val
    (by
      change r.2.1.val ∈ (evaluate D B ⟨x.1, ⟨(largerTail _).app x.1 x.2,
        F.transport.app ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩ r.1⟩⟩).app (𝟙 _)
      erw [← evaluate_refinement D B F x r.1]
      exact r.2.1.property) r.2.2
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro r
    apply result_ext D B Z
    · have law := F.transport.naturality_apply
        ((CategoryOfElements.map (negative D B F).projection.onTail).map f) r.1
      convert law using 1 <;> rfl
    · rfl
    · rfl

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst Y
  rfl

private theorem cast_argument {X : C ⥤ Type u} {f g : X ⟶ context D B}
    (same : f = g) (x : X.Elements) (r : (reindex f (family D B Z)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (family D B Z)) same)).app x r).1 ≍ r.1 := by
  subst g
  rfl

private theorem cast_payload {X : C ⥤ Type u} {f g : X ⟶ context D B}
    (same : f = g) (x : X.Elements) (r : (reindex f (family D B Z)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (family D B Z)) same)).app x r).2.1.val = r.2.1.val := by
  subst g
  rfl

private theorem cast_value {X : C ⥤ Type u} {f g : X ⟶ context D B}
    (same : f = g) (x : X.Elements) (r : (reindex f (family D B Z)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (family D B Z)) same)).app x r).2.2 ≍ r.2.2 := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def positive : PositiveValueFamily (negative D B F).tail (family D B Z) where
  transport := transport D B Z F
  identity := by
    apply (PositiveValueTransport.identity_apply_iff _).mpr
    intro x r
    apply result_heq D B Z
      (congrArg (fun k => (CategoryOfElements.map k).obj x)
        (diagonalTail_smaller _ (negative D B F).tail)).symm
    · exact (PositiveValueTransport.identity_apply_iff _).mp F.identity
        ((CategoryOfElements.map (projection D B)).obj x) r.1
    · rfl
    · rfl
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x r
    apply result_ext D B Z
    · let y : (chainTailContext Θ).Elements := ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩
      have law := (PositiveValueTransport.composition_apply_iff _).mp F.composition y r.1
      refine law.trans ?_
      apply congrArg (F.transport.app _)
      apply eq_of_heq
      exact (family_cast_heq (congrArg (fun k => reindex k D) (chainTail_lower Θ N)) y r.1).trans
        (cast_argument D B Z (chainTail_lower _ (negative D B F).tail) x r).symm
    · exact (cast_payload D B Z (chainTail_lower _ (negative D B F).tail) x r).symm
    · exact (cast_value D B Z (chainTail_lower _ (negative D B F).tail) x r).symm

noncomputable def free : PositiveFamily (negative D B F).tail (monad.free.obj (family D B Z)) :=
  (positive D B Z F).free

noncomputable def motive : PositiveFamily N
    ((Algebra.dependentProduct (projection D B)).obj (monad.free.obj (family D B Z))) :=
  (negative D B F).positiveProduct (free D B Z F)

end MinervaOrder.FutureEvidence.CallableResult

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.resultAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.resultAlgebra

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.functionAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.functionAlgebra

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.context

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.projection

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.arguments

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.argumentIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.argumentIndex

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.world

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.payloadBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.payloadBase

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.evaluate

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.evaluate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.evaluate_map

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.observed

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.payloadResults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.payloadResults

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.family

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.pack

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.negative

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.evaluate_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.evaluate_refinement

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.transport

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.positive

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.free

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.motive
