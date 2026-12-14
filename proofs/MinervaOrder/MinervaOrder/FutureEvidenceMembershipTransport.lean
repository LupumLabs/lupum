import MinervaOrder.FutureEvidencePositiveFree
import MinervaOrder.FutureEvidenceMembership

/-!
# Changing membership motives over negative tails

Generator inclusions give positive value transport and its free algebra map.
Both retain the actual negative tail and its dependent index changes.
-/

namespace MinervaOrder.FutureEvidence.MembershipTransport

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

def generators : (totalFunctor Θ).Elements ⥤ Type u :=
  reindex (totalProjection Θ) (Membership.family A)

def inclusion (N : NegativeTail Θ) :
    reindex (smallerTail Θ N) (generators Θ) ⟶
      reindex (largerTail Θ) (generators Θ) where
  app x := ↾fun a => ⟨a.val, x.2.1.included x.1 (𝟙 x.1) a.property⟩
  naturality _ _ _ := rfl

private theorem generator_cast_val {B : C ⥤ Type u} {f g : B ⟶ totalFunctor Θ}
    (same : f = g) (x : B.Elements) (a : (reindex f (generators Θ)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (generators Θ)) same)).app x a).val = a.val := by
  subst g
  rfl

def valueFamily (N : NegativeTail Θ) : PositiveValueFamily N (generators Θ) where
  transport := inclusion Θ N
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x a
    apply Subtype.ext
    exact (generator_cast_val Θ (chainTail_lower Θ N) x a).symm

noncomputable def transport (N : NegativeTail Θ) :
    PositiveTransport Θ N (monad.free.obj (generators Θ)) :=
  PositiveValueTransport.free (inclusion Θ N)

theorem transport_pure (N : NegativeTail Θ) (x : (tailContext Θ).Elements)
    (a : (generators Θ).obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (transport Θ N).f.app x (Behavior.pure a) =
      Behavior.pure (B := generators Θ) ((inclusion Θ N).app x a) :=
  PositiveValueTransport.free_pure (inclusion Θ N) x a

noncomputable def positiveFamily (N : NegativeTail Θ) :
    PositiveFamily N (monad.free.obj (generators Θ)) :=
  (valueFamily Θ N).free

end MinervaOrder.FutureEvidence.MembershipTransport

/-- info: 'MinervaOrder.FutureEvidence.MembershipTransport.generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MembershipTransport.generators

/-- info: 'MinervaOrder.FutureEvidence.MembershipTransport.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MembershipTransport.inclusion

/-- info: 'MinervaOrder.FutureEvidence.MembershipTransport.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MembershipTransport.transport

/-- info: 'MinervaOrder.FutureEvidence.MembershipTransport.transport_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MembershipTransport.transport_pure

/-- info: 'MinervaOrder.FutureEvidence.MembershipTransport.positiveFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MembershipTransport.positiveFamily

/-- info: 'MinervaOrder.FutureEvidence.MembershipTransport.valueFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MembershipTransport.valueFamily
