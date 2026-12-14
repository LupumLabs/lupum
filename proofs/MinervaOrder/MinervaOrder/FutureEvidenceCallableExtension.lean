import MinervaOrder.FutureEvidenceCallableSelection
import MinervaOrder.FutureEvidenceProductExtension

/-!
# Correlated callable selection through the outer dependent bind

The outer bind retains every supported argument and all payloads of its actual
native call. Each payload carries its ordinary dependent value.
-/

namespace MinervaOrder.FutureEvidence.CallableResult

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  (D : (totalFunctor Θ).Elements ⥤ Type u)
  (B : ((Functor.const C).obj PUnit).Elements ⥤ Type u)
  {Z : B.Elements ⥤ Type u} (g : Section Z)

noncomputable def calls : arguments D B ⟶ diagram (family D B Z) where
  app x := ↾fun a => (call D B g).app ⟨x.1, ⟨x.2, a⟩⟩ PUnit.unit
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro a
    rcases x with ⟨c, x⟩
    rcases y with ⟨d, y⟩
    rcases f with ⟨f, same⟩
    change c ⟶ d at f
    change (context D B).map f x = y at same
    subst y
    exact (call D B g).naturality_apply
      (CategoryOfElements.homMk (⟨c, ⟨x, a⟩⟩ : (totalFunctor (arguments D B)).Elements)
        ⟨d, (totalFunctor (arguments D B)).map f ⟨x, a⟩⟩ f rfl) PUnit.unit

set_option maxHeartbeats 800000 in
open scoped Classical in
theorem calls_current (x : (context D B).Elements) (a : (arguments D B).obj x) :
    ((calls D B g).app x a).app (𝟙 x) =
      ((observed D B).app ⟨x.1, ⟨x.2, a⟩⟩).attach.image (fun p =>
        pack D B Z a p.val p.property (g.app ⟨⟨x.1, PUnit.unit⟩, p.val⟩ PUnit.unit)) := by
  let w : (totalFunctor (arguments D B)).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  have law := call_future D B g (𝟙 w)
  rw [(CategoryOfElements.map (totalProjection (arguments D B))).map_id] at law
  exact law

theorem mem_calls_current_iff (x : (context D B).Elements) (a : (arguments D B).obj x)
    (r : (family D B Z).obj x) :
    r ∈ ((calls D B g).app x a).app (𝟙 x) ↔
      r.1 = a ∧ r.2.2 = g.app ⟨⟨x.1, PUnit.unit⟩, r.2.1.val⟩ PUnit.unit := by
  classical
  rw [calls_current]
  constructor
  · intro member
    obtain ⟨p, _, same⟩ := Finset.mem_image.mp member
    subst r
    exact ⟨rfl, rfl⟩
  · rcases r with ⟨a', ⟨p, v⟩⟩
    rintro ⟨same, value⟩
    change a' = a at same
    subst a'
    refine Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq value.symm)))

theorem calls_future {x y : (context D B).Elements} (f : x ⟶ y)
    (a : (arguments D B).obj x) :
    ((calls D B g).app x a).app f =
      ((calls D B g).app y ((arguments D B).map f a)).app (𝟙 y) := by
  have law := congrArg (fun R => R.app (𝟙 y)) ((calls D B g).naturality_apply f a)
  change _ = (((calls D B g).app x a).restrict f).app (𝟙 y) at law
  simpa only [Behavior.restrict, Category.comp_id] using law.symm

variable {N : NegativeTail Θ} (F : PositiveValueFamily N D)

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem calls_refinement_current
    (x : (tailContext (negativeComprehension (functionAlgebra D B).A)).Elements)
    (a : (arguments D B).obj
      ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).obj x)) :
    ((((calls D B g).app
      ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).obj x) a).app (𝟙 _)).image
        ((transport D B Z F).app x)) =
      ((calls D B g).app ((CategoryOfElements.map (largerTail _)).obj x)
        (F.transport.app ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩ a)).app (𝟙 _) := by
  classical
  rw [calls_current, calls_current]
  erw [Finset.image_image]
  have compared := congrArg (fun R : Behavior B ⟨x.1, PUnit.unit⟩ => R.app (𝟙 _))
    (evaluate_refinement D B F x a)
  apply Finset.ext
  intro r
  constructor
  · intro member
    obtain ⟨p, _, same⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨⟨p.val, ?_⟩, Finset.mem_attach _ _, ?_⟩
    · exact (congrArg (fun s => p.val ∈ s) compared).mp p.property
    · exact same
  · intro member
    obtain ⟨p, _, same⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨⟨p.val, ?_⟩, Finset.mem_attach _ _, ?_⟩
    · exact (congrArg (fun s => p.val ∈ s) compared).mpr p.property
    · exact same

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem calls_refinement
    (x : (tailContext (negativeComprehension (functionAlgebra D B).A)).Elements)
    (a : (arguments D B).obj
      ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).obj x)) :
    (free D B Z F).transport.f.app x ((calls D B g).app
        ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).obj x) a) =
      (calls D B g).app ((CategoryOfElements.map (largerTail _)).obj x)
        (F.transport.app ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩ a) := by
  apply (contextEquiv (largerTail _) (B := family D B Z) x).injective
  apply Behavior.ext
  intro y f
  change ((transport D B Z F).free.f.app x ((calls D B g).app
      ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).obj x) a)).app
        ((CategoryOfElements.map (largerTail _)).map f) =
    ((calls D B g).app ((CategoryOfElements.map (largerTail _)).obj x)
      (F.transport.app ⟨x.1, ⟨x.2.1, x.2.2.1⟩⟩ a)).app
        ((CategoryOfElements.map (largerTail _)).map f)
  rw [PositiveValueTransport.free_future,
    calls_future D B g ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).map f),
    calls_future D B g ((CategoryOfElements.map (largerTail _)).map f)]
  have step := calls_refinement_current D B g F y
    ((arguments D B).map ((CategoryOfElements.map (smallerTail _ (negative D B F).tail)).map f) a)
  apply step.trans
  apply congrArg (fun v => ((calls D B g).app
    ((CategoryOfElements.map (largerTail _)).obj y) v).app (𝟙 _))
  exact F.transport.naturality_apply
    ((CategoryOfElements.map (negative D B F).projection.onTail).map f) a

variable (Θ) (N)

noncomputable def membershipCalls :
    PositiveValueMap
      (MembershipTransport.valueFamily
        (negativeComprehension (functionAlgebra (MembershipTransport.generators Θ) B).A)
        (negative (MembershipTransport.generators Θ) B (MembershipTransport.valueFamily Θ N)).tail)
      (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N)).toValue where
  map := calls (MembershipTransport.generators Θ) B g
  preserves := by
    ext x a
    exact calls_refinement (MembershipTransport.generators Θ) B g
      (MembershipTransport.valueFamily Θ N) x a

theorem membershipBody_map :
    mapBody (membershipCalls Θ B g N).extend.map
      (membershipBody (negativeComprehension
        (functionAlgebra (MembershipTransport.generators Θ) B).A)) = membershipCallBody Θ B g := by
  let Ξ := negativeComprehension (functionAlgebra (MembershipTransport.generators Θ) B).A
  have law := (Algebra.homEquiv (MembershipTransport.generators Ξ)
    (monad.free.obj (family (MembershipTransport.generators Θ) B Z))).apply_symm_apply
      (calls (MembershipTransport.generators Θ) B g)
  rw [Algebra.homEquiv_apply] at law
  ext x t
  cases t
  exact congrArg (fun k => k.app ((CategoryOfElements.map (unitLift Ξ)).obj x)
    (((singletonWitness Ξ).app x.1 x.2).2)) law

theorem extend_membershipCallBody :
    extend (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
      (membershipCallBody Θ B g) =
    classify (bound (Θ := negativeComprehension
      (functionAlgebra (MembershipTransport.generators Θ) B).A)).selected ≫
        (membershipCalls Θ B g N).extend.map.f := by
  let Ξ := negativeComprehension (functionAlgebra (MembershipTransport.generators Θ) B).A
  have law := extend_map (membershipCalls Θ B g N).extend (membershipBody Ξ)
  change extend (MembershipTransport.positiveFamily Ξ
      (negative (MembershipTransport.generators Θ) B (MembershipTransport.valueFamily Θ N)).tail)
        (membershipBody Ξ) ≫ (membershipCalls Θ B g N).extend.map.f =
      extend (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
        (mapBody (membershipCalls Θ B g N).extend.map (membershipBody Ξ)) at law
  rw [membership_extend, membershipBody_map] at law
  exact law.symm

open scoped Classical in
theorem extension_future {x y : (context (MembershipTransport.generators Θ) B).Elements}
    (f : x ⟶ y) :
    ((extend (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
      (membershipCallBody Θ B g)).app x PUnit.unit).app f =
    (y.2.1.app (𝟙 y.1)).attach.biUnion (fun a =>
      ((calls (MembershipTransport.generators Θ) B g).app y a).app (𝟙 y)) := by
  classical
  rw [extend_membershipCallBody]
  change ((((Algebra.homEquiv _
    (monad.free.obj (family (MembershipTransport.generators Θ) B Z))).symm
      (calls (MembershipTransport.generators Θ) B g)).f.app x)
    ((classify (bound (Θ := negativeComprehension
      (functionAlgebra (MembershipTransport.generators Θ) B).A)).selected).app x PUnit.unit)).app f = _
  rw [Algebra.homEquiv_symm_apply]
  change ((y.2.1.app (𝟙 y.1)).attach.image
    ((calls (MembershipTransport.generators Θ) B g).app y)).biUnion
      (fun R => R.app (𝟙 y)) = _
  exact Finset.image_biUnion

theorem mem_extension_iff {x y : (context (MembershipTransport.generators Θ) B).Elements}
    (f : x ⟶ y) (r : (family (MembershipTransport.generators Θ) B Z).obj y) :
    r ∈ ((extend (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
      (membershipCallBody Θ B g)).app x PUnit.unit).app f ↔
        r.2.2 = g.app ⟨⟨y.1, PUnit.unit⟩, r.2.1.val⟩ PUnit.unit := by
  classical
  rw [extension_future]
  constructor
  · intro member
    obtain ⟨a, _, selected⟩ := Finset.mem_biUnion.mp member
    exact ((mem_calls_current_iff (MembershipTransport.generators Θ) B g y a r).mp selected).2
  · intro value
    refine Finset.mem_biUnion.mpr ⟨r.1, Finset.mem_attach _ _, ?_⟩
    exact (mem_calls_current_iff (MembershipTransport.generators Θ) B g y r.1 r).mpr ⟨rfl, value⟩

noncomputable def programBody :
    Body ((Algebra.dependentProduct (projection (MembershipTransport.generators Θ) B)).obj
      (monad.free.obj (family (MembershipTransport.generators Θ) B Z))) :=
  (negative (MembershipTransport.generators Θ) B (MembershipTransport.valueFamily Θ N)).curryBody
    (membershipCallBody Θ B g)

noncomputable def program :
    Section ((Algebra.dependentProduct (projection (MembershipTransport.generators Θ) B)).obj
      (monad.free.obj (family (MembershipTransport.generators Θ) B Z))).A :=
  extend (motive (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
    (programBody Θ B g N)

theorem program_evaluation (x : (context (MembershipTransport.generators Θ) B).Elements) :
    (Algebra.dependentProductEvaluation (projection (MembershipTransport.generators Θ) B)
      (diagram (family (MembershipTransport.generators Θ) B Z))).app x
        ((program Θ B g N).app
          ((CategoryOfElements.map (projection (MembershipTransport.generators Θ) B)).obj x)
          PUnit.unit) =
    (extend (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
      (membershipCallBody Θ B g)).app x PUnit.unit :=
  NegativeFamily.extend_curryBody_evaluation_apply
    (negative (MembershipTransport.generators Θ) B (MembershipTransport.valueFamily Θ N))
      (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
      (membershipCallBody Θ B g) x

theorem program_future (c : (totalFunctor Θ).Elements)
    {x : (context (MembershipTransport.generators Θ) B).Elements}
    (k : c ⟶ (CategoryOfElements.map (projection (MembershipTransport.generators Θ) B)).obj x) :
    (Algebra.dependentFamilyEquiv (projection (MembershipTransport.generators Θ) B)
      (diagram (family (MembershipTransport.generators Θ) B Z)) c
        ((program Θ B g N).app c PUnit.unit)).app k =
    (extend (free (MembershipTransport.generators Θ) B Z (MembershipTransport.valueFamily Θ N))
      (membershipCallBody Θ B g)).app x PUnit.unit := by
  rw [Algebra.dependentFamilyEquiv_apply]
  have law := (program Θ B g N).naturality_apply k PUnit.unit
  change (program Θ B g N).app _ PUnit.unit = _ at law
  exact (congrArg ((Algebra.dependentProductEvaluation
    (projection (MembershipTransport.generators Θ) B)
      (diagram (family (MembershipTransport.generators Θ) B Z))).app x) law.symm).trans
        (program_evaluation Θ B g N x)

theorem mem_program_future_iff (c : (totalFunctor Θ).Elements)
    {x y : (context (MembershipTransport.generators Θ) B).Elements}
    (k : c ⟶ (CategoryOfElements.map (projection (MembershipTransport.generators Θ) B)).obj x)
    (f : x ⟶ y) (r : (family (MembershipTransport.generators Θ) B Z).obj y) :
    r ∈ ((Algebra.dependentFamilyEquiv (projection (MembershipTransport.generators Θ) B)
      (diagram (family (MembershipTransport.generators Θ) B Z)) c
        ((program Θ B g N).app c PUnit.unit)).app k).app f ↔
      r.2.2 = g.app ⟨⟨y.1, PUnit.unit⟩, r.2.1.val⟩ PUnit.unit := by
  rw [program_future]
  exact mem_extension_iff Θ B g N f r

end MinervaOrder.FutureEvidence.CallableResult

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.calls

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.calls_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.calls_current

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.mem_calls_current_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.mem_calls_current_iff

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.calls_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.calls_future

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.calls_refinement_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.calls_refinement_current

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.calls_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.calls_refinement

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.membershipCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.membershipCalls

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.membershipBody_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.membershipBody_map

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.extend_membershipCallBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.extend_membershipCallBody

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.extension_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.extension_future

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.mem_extension_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.mem_extension_iff

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.programBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.programBody

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.program

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.program_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.program_evaluation

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.program_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.program_future

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.mem_program_future_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.mem_program_future_iff
