import MinervaOrder.FutureEvidenceDependentExtension

/-!+# Selected body values commute with positive refinement

The two singleton contexts agree by negative composition. Positive composition
then identifies both paths from that singleton to the larger bound.
-/

namespace MinervaOrder.FutureEvidence.DependentExtension

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) (N : NegativeTail Θ)

private def refinementWitnesses : C ⥤ Type u :=
  totalFunctor (reindex (smallerTail Θ N) (MembershipTransport.generators Θ))

private def lowerWitness : refinementWitnesses Θ N ⟶ witnesses Θ :=
  extensionMap (smallerTail Θ N) (MembershipTransport.generators Θ)

private def upperWitness : refinementWitnesses Θ N ⟶ witnesses Θ :=
  totalNatTrans (MembershipTransport.inclusion Θ N) ≫
    extensionMap (largerTail Θ) (MembershipTransport.generators Θ)

private def witnessChain : refinementWitnesses Θ N ⟶ chainTailContext Θ where
  app _ := ↾fun x => ⟨⟨Behavior.pure x.2.val, x.1.1.lower, x.1.1.upper,
    singleton_included x.1.1.lower x.2.val x.2.property, x.1.1.included⟩, x.1.2⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Sigma.ext ?_ ?_
    · apply Chain.ext
      · exact (unit A).naturality_apply f x.2.val
      · rfl
      · rfl
    · rfl

private theorem witnessChain_first :
    witnessChain Θ N ≫ firstTail Θ N = lowerWitness Θ N ≫ choose Θ := rfl

private theorem witnessChain_composite :
    witnessChain Θ N ≫ compositeTail Θ = upperWitness Θ N ≫ choose Θ := rfl

private theorem witness_body :
    lowerWitness Θ N ≫ bodyIndex Θ N = upperWitness Θ N ≫ bodyIndex Θ N := by
  apply (Algebra.comprehension_isPullback (unit A) Θ).hom_ext
  · erw [Category.assoc, Category.assoc, bodyIndex_argument]
    rfl
  · change (lowerWitness Θ N ≫ bodyIndex Θ N) ≫ unitLift Θ =
      (upperWitness Θ N ≫ bodyIndex Θ N) ≫ unitLift Θ
    rw [Category.assoc, Category.assoc, bodyIndex_lift]
    rw [← Category.assoc, ← Category.assoc,
      ← witnessChain_first, ← witnessChain_composite,
      Category.assoc, Category.assoc, chainTail_lower]

private theorem algebra_cast_heq {D : Type u} [Category.{u} D] {X Y : Algebra D}
    (same : X = Y) (x : D) (v : X.A.obj x) :
    (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst same
  rfl

private theorem family_cast_heq {D : Type u} [Category.{u} D] {X Y : D ⥤ Type u}
    (same : X = Y) (x : D) (v : X.obj x) :
    (eqToHom same : X ⟶ Y).app x v ≍ v := by
  subst same
  rfl

private theorem section_value_heq {D : Type u} [Category.{u} D] {X : D ⥤ Type u}
    (s : Section X) {x y : D} (same : x = y) : s.app x PUnit.unit ≍ s.app y PUnit.unit := by
  subst same
  rfl

variable {Θ N} {P : Algebra (totalFunctor Θ).Elements}

theorem chosenMap_refinement (F : PositiveFamily N P) (b : Body P)
    (p : (tailContext Θ).Elements)
    (a : (MembershipTransport.generators Θ).obj
      ((CategoryOfElements.map (smallerTail Θ N)).obj p)) :
    F.transport.f.app p
        ((chosenMap F b).app ((CategoryOfElements.map (smallerTail Θ N)).obj p) a) =
      (chosenMap F b).app ((CategoryOfElements.map (largerTail Θ)).obj p)
        ((MembershipTransport.inclusion Θ N).app p a) := by
  let w : (refinementWitnesses Θ N).Elements := ⟨p.1, ⟨p.2, a⟩⟩
  let lo := (CategoryOfElements.map (lowerWitness Θ N)).obj w
  let hi := (CategoryOfElements.map (upperWitness Θ N)).obj w
  let t := (CategoryOfElements.map (witnessChain Θ N)).obj w
  let v := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N))).app lo
    (b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj lo) PUnit.unit)
  let v' := (eqToHom (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N))).app hi
    (b.app ((CategoryOfElements.map (bodyIndex Θ N)).obj hi) PUnit.unit)
  have moved :
      (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
        (chainTail_lower Θ N))).f.app t v = v' := by
    apply eq_of_heq
    exact (algebra_cast_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_lower Θ N)) t v).trans
      ((family_cast_heq
        (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N)) lo _).trans
        ((section_value_heq b
          (congrArg (fun f => (CategoryOfElements.map f).obj w) (witness_body Θ N))).trans
          (family_cast_heq
            (congrArg (fun f => reindex f P.A) (bodyIndex_lift Θ N)) hi _).symm))
  have middle (z : P.A.obj
      ((CategoryOfElements.map (firstTail Θ N ≫ largerTail Θ)).obj t)) :
      (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
        (chainTail_middle Θ N))).f.app t z = z :=
    eq_of_heq (algebra_cast_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_middle Θ N)) t z)
  have upper (z : P.A.obj
      ((CategoryOfElements.map (compositeTail Θ ≫ largerTail Θ)).obj t)) :
      (eqToHom (congrArg (fun f => (Algebra.reindex f).obj P)
        (chainTail_upper Θ).symm)).f.app t z = z :=
    eq_of_heq (algebra_cast_heq
      (congrArg (fun f => (Algebra.reindex f).obj P) (chainTail_upper Θ).symm) t z)
  have law := congrArg (fun f => f.f.app t v) F.composition
  simp only [Monad.Algebra.comp_f, NatTrans.comp_app, types_comp_apply] at law
  rw [middle, upper, moved] at law
  exact law

end MinervaOrder.FutureEvidence.DependentExtension

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.chosenMap_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.chosenMap_refinement
