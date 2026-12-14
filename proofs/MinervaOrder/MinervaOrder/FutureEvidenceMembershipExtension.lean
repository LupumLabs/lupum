import MinervaOrder.FutureEvidenceDependentExtension

/-!
# Native dependent extension recovers changing membership

Returning the singleton argument recovers every witness of the original
bound, including witnesses born strictly after the root.
-/

namespace MinervaOrder.FutureEvidence.DependentExtension

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

def singletonGenerator : Section (reindex (unitLift Θ) (MembershipTransport.generators Θ)) where
  app x := ↾fun _ => ((singletonWitness Θ).app x.1 x.2).2
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact (congrArg Sigma.fst f.property).symm

noncomputable def membershipBody : Body (monad.free.obj (MembershipTransport.generators Θ)) :=
  singletonGenerator Θ ≫ Functor.whiskerLeft (CategoryOfElements.map (unitLift Θ))
    (unit (MembershipTransport.generators Θ))

private theorem generator_cast_value {D : C ⥤ Type u} {θ ρ : D ⟶ totalFunctor Θ}
    (same : θ = ρ) (x : D.Elements)
    (a : (reindex θ (MembershipTransport.generators Θ)).obj x) :
    ((eqToHom (congrArg (fun f => reindex f (MembershipTransport.generators Θ)) same)).app
      x a).val = a.val := by
  subst same
  rfl

private theorem generator_pure_cast {D : C ⥤ Type u} {θ ρ : D ⟶ totalFunctor Θ}
    (same : θ = ρ) (x : D.Elements)
    (a : (reindex θ (MembershipTransport.generators Θ)).obj x) :
    (eqToHom (congrArg (fun f => reindex f (diagram (MembershipTransport.generators Θ)))
      same)).app x (Behavior.pure a) =
    Behavior.pure (B := MembershipTransport.generators Θ)
      ((eqToHom (congrArg (fun f => reindex f (MembershipTransport.generators Θ)) same)).app
        x a) := by
  subst same
  rfl

theorem membership_chosen (N : NegativeTail Θ) (x : (totalFunctor Θ).Elements)
    (a : (MembershipTransport.generators Θ).obj x) :
    (chosenMap (MembershipTransport.positiveFamily Θ N) (membershipBody Θ)).app x a =
      Behavior.pure a := by
  let w : (witnesses Θ).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let y := (CategoryOfElements.map (bodyIndex Θ N)).obj w
  let g := (singletonGenerator Θ).app y PUnit.unit
  have moved := generator_pure_cast Θ (bodyIndex_lift Θ N) w g
  have step := MembershipTransport.transport_pure Θ N
    ((CategoryOfElements.map (choose Θ)).obj w)
    ((eqToHom (congrArg (fun f => reindex f (MembershipTransport.generators Θ))
      (bodyIndex_lift Θ N))).app w g)
  have combined := (congrArg
    ((MembershipTransport.transport Θ N).f.app ((CategoryOfElements.map (choose Θ)).obj w))
    moved).trans step
  apply combined.trans
  congr 1
  apply Subtype.ext
  change ((eqToHom (congrArg (fun f => reindex f (MembershipTransport.generators Θ))
    (bodyIndex_lift Θ N))).app w g).val = a.val
  rw [generator_cast_value Θ (bodyIndex_lift Θ N) w g]
  have index := congrArg (fun f => f.app x.1 ⟨x.2, a⟩) (bodyIndex_argument Θ N)
  exact index

theorem membership_chosenMap (N : NegativeTail Θ) :
    chosenMap (MembershipTransport.positiveFamily Θ N) (membershipBody Θ) =
      unit (MembershipTransport.generators Θ) := by
  ext x a
  exact membership_chosen Θ N x a

theorem membership_extend (N : NegativeTail Θ) :
    extend (MembershipTransport.positiveFamily Θ N) (membershipBody Θ) =
      classify (bound (Θ := Θ)).selected := by
  ext x t
  cases t
  change ((classify (evidence (MembershipTransport.positiveFamily Θ N)
    (membershipBody Θ))).app x PUnit.unit).join = _
  unfold evidence
  rw [membership_chosenMap]
  exact join_map_unit ((classify (bound (Θ := Θ)).selected).app x PUnit.unit)

theorem membership_observation (N : NegativeTail Θ) :
    extend (MembershipTransport.positiveFamily Θ N) (membershipBody Θ) ≫
      map (bound (Θ := Θ)).supportInclusion = classify (bound (Θ := Θ)) := by
  classical
  rw [membership_extend]
  ext x t
  apply Behavior.ext
  intro y f
  ext a
  change (a ∈ ((bound (Θ := Θ)).app y).attach.image Subtype.val) ↔
    a ∈ (bound (Θ := Θ)).app y
  simp

theorem membership_strict_bound (N : NegativeTail Θ) (x : (totalFunctor Θ).Elements)
    (a b : (MembershipTransport.generators Θ).obj x) (different : a.val ≠ b.val) :
    ((extend (MembershipTransport.positiveFamily Θ N) (membershipBody Θ) ≫
      map (bound (Θ := Θ)).supportInclusion).app x PUnit.unit) ≠
      Behavior.pure (B := reindex (totalProjection Θ) (CategoryOfElements.π (diagram A) ⋙ A))
        a.val := by
  intro same
  rw [membership_observation] at same
  have current := congrArg (fun R => R.app (𝟙 x)) same
  change (bound (Θ := Θ)).app x =
    {(reindex (totalProjection Θ) (CategoryOfElements.π (diagram A) ⋙ A)).map (𝟙 x) a.val}
    at current
  rw [Functor.map_id_apply] at current
  have present : b.val ∈ (bound (Θ := Θ)).app x := b.property
  rw [current] at present
  exact different (Finset.mem_singleton.mp present).symm

end MinervaOrder.FutureEvidence.DependentExtension

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.singletonGenerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.singletonGenerator

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.membershipBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.membershipBody

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.membership_chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.membership_chosen

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.membership_chosenMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.membership_chosenMap

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.membership_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.membership_extend

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.membership_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.membership_observation

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.membership_strict_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.membership_strict_bound
