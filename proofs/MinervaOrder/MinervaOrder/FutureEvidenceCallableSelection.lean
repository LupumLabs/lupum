import MinervaOrder.FutureEvidenceCallableResult
import MinervaOrder.FutureEvidenceDependentMembership

/-!
# Dependent selection from actual callable evidence

The inner K term uses the evaluated callable's complete behavior. Its selected
payload and dependent value are paired with the actual argument before return.
-/

namespace MinervaOrder.FutureEvidence.CallableResult

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  (D : (totalFunctor Θ).Elements ⥤ Type u)
  (B : ((Functor.const C).obj PUnit).Elements ⥤ Type u)
  {Z : B.Elements ⥤ Type u} (g : Section Z)

noncomputable def selection : Section (diagram (payloadResults D B Z)) :=
  DependentMembership.select (observed D B)
    (g.precompose (elementsLift (payloadBase D B) (𝟙 (payloadBase D B ⋙ B))))

open scoped Classical in
theorem selection_future {x y : (totalFunctor (arguments D B)).Elements} (f : x ⟶ y) :
    ((selection D B g).app x PUnit.unit).app f =
      ((observed D B).app y).attach.image
        (fun p => ⟨p, g.app ⟨⟨y.1, PUnit.unit⟩, p.val⟩ PUnit.unit⟩) := by
  exact DependentMembership.select_future (observed D B)
    (g.precompose (elementsLift (payloadBase D B) (𝟙 (payloadBase D B ⋙ B)))) f

noncomputable def attachArgument : payloadResults D B Z ⟶
    reindex (totalProjection (arguments D B)) (family D B Z) where
  app x := ↾fun r => pack D B Z x.2.2 r.1.val r.1.property r.2
  naturality x y f := by
    rcases x with ⟨c, x⟩
    rcases y with ⟨d, y⟩
    rcases f with ⟨f, same⟩
    change c ⟶ d at f
    change (totalFunctor (arguments D B)).map f x = y at same
    subst y
    rfl

noncomputable def call : Section
    (reindex (totalProjection (arguments D B)) (diagram (family D B Z))) :=
  selection D B g ≫ map (attachArgument D B (Z := Z)) ≫
    ((Algebra.freeReindex (totalProjection (arguments D B))).inv.app (family D B Z)).f

theorem call_precompose (x : (totalFunctor (arguments D B)).Elements) :
    ((call D B g).app x PUnit.unit).precompose
        (CategoryOfElements.map (totalProjection (arguments D B))) =
      ((selection D B g).app x PUnit.unit).map (attachArgument D B (Z := Z)) :=
  Behavior.precompose_extendContext (totalProjection (arguments D B)) _

open scoped Classical in
theorem call_future {x y : (totalFunctor (arguments D B)).Elements} (f : x ⟶ y) :
    ((call D B g).app x PUnit.unit).app
        ((CategoryOfElements.map (totalProjection (arguments D B))).map f) =
      ((observed D B).app y).attach.image (fun p =>
        pack D B Z y.2.2 p.val p.property (g.app ⟨⟨y.1, PUnit.unit⟩, p.val⟩ PUnit.unit)) := by
  classical
  have law := congrArg (fun R => R.app f) (call_precompose D B g x)
  change _ = (((selection D B g).app x PUnit.unit).app f).image
    ((attachArgument D B (Z := Z)).app y) at law
  rw [selection_future, Finset.image_image] at law
  convert law using 1 <;> rfl

variable (Θ)

noncomputable def membershipCallBody :
    Body (monad.free.obj (family (MembershipTransport.generators Θ) B Z)) :=
  (call (MembershipTransport.generators Θ) B g).precompose
    (CategoryOfElements.map (singletonWitness
      (negativeComprehension (functionAlgebra (MembershipTransport.generators Θ) B).A)))

set_option maxHeartbeats 800000 in
open scoped Classical in
theorem membershipCallBody_future
    {x y : (singletonContext
      (negativeComprehension (functionAlgebra (MembershipTransport.generators Θ) B).A)).Elements}
    (f : x ⟶ y) :
    ((membershipCallBody Θ B g).app x PUnit.unit).app
        ((CategoryOfElements.map (unitLift _)).map f) =
      ((observed (MembershipTransport.generators Θ) B).app
        ((CategoryOfElements.map (singletonWitness _)).obj y)).attach.image (fun p =>
          pack (MembershipTransport.generators Θ) B Z
            (((singletonWitness _).app y.1 y.2).2) p.val p.property
            (g.app ⟨⟨y.1, PUnit.unit⟩, p.val⟩ PUnit.unit)) := by
  have law := call_future (MembershipTransport.generators Θ) B g
    ((CategoryOfElements.map (singletonWitness _)).map f)
  exact law

end MinervaOrder.FutureEvidence.CallableResult

/-- info: 'MinervaOrder.FutureEvidence.CallableResult.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.selection
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.selection_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.selection_future
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.attachArgument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.attachArgument
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.call
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.call_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.call_precompose
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.call_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.call_future
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.membershipCallBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.membershipCallBody
/-- info: 'MinervaOrder.FutureEvidence.CallableResult.membershipCallBody_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CallableResult.membershipCallBody_future
